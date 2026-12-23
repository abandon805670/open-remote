// SPDX-License-Identifier: GPL-3.0-only
// OpenRemote original portions only. Copyright (c) 2026 pepedd864.
// See LICENSE and NOTICE (GPLv3 section 7(b) attribution). No warranty.
// Third-party materials retain their own licenses. See THIRD_PARTY.md.

package org.openremote.native_plugin

import android.media.MediaCodec
import android.media.MediaCodecInfo
import android.media.MediaCodecList
import android.media.MediaFormat
import android.os.Build
import android.os.Handler
import android.os.HandlerThread
import android.os.Looper
import android.util.Log
import android.view.Choreographer
import android.view.Surface
import java.io.ByteArrayOutputStream
import java.nio.ByteBuffer

// The decoder owns a stable surface for its lifetime. Replay supplies an ImageReader.
internal interface VideoOutput {
    val surface: Surface
    fun setSize(w: Int, h: Int)
    fun release()
}

/** Hardware H.264, H.265 and AV1 decoding. Call [decode] serially. */
internal class RemoteVideoDecoder(
    private val producer: VideoOutput,
    private val mainHandler: Handler = Handler(Looper.getMainLooper()),
    private val onVideoSize: (Int, Int) -> Unit,
    private val onDecoderName: (String) -> Unit,
    private val onOutput: () -> Unit,
    @Volatile private var onFirstSurfaceFrame: (() -> Unit)? = null,
    private val onKeyframeNeeded: () -> Unit = {},
    private val onHDRPresented: (String, Long) -> Unit = { _, _ -> },
    private val onHDRUnavailable: (String) -> Unit = {},
    private val onFrameLatency: (FrameLatencyReading) -> Unit = {},
    private val onReceiveInterval: (Double) -> Unit = {},
    private val trueColorDecoders: List<String> = emptyList(),
    private val onTrueColorUnavailable: (String) -> Unit = {},
) {
    private var hdrRequest: String? = null
    private var hdrOutput: Surface? = null
    @Volatile private var trueColorRequest: String? = null
    private var trueColorOutput: Surface? = null
    @Volatile private var rejectedOutput: MediaCodec? = null
    val inputTimestamp: Long get() = synchronized(lock) { ptsUs }

    fun selectColor(mode: String?, request: String?) = synchronized(lock) {
        stopRecoveryLocked()
        resetLocked()
        hdrRequest = request.takeIf { mode == "h265-hdr" }
        trueColorRequest = request.takeIf { mode == AndroidTrueColor.codec }
        trueColorOutput = null
        hevc = false
        vps = null
        sps = null
        pps = null
        blacklistedAttempts.clear()
        minInputBufferSize = 0
    }

    fun setHDRSurface(surface: Surface?) = synchronized(lock) {
        if (hdrOutput === surface) return@synchronized
        hdrOutput = surface
        if (hdrRequest != null) {
            resetLocked()
            if (surface != null) waitForKeyframeLocked()
            else stopRecoveryLocked()
        }
    }
    fun setTrueColorSurface(request: String, surface: Surface) = synchronized(lock) {
        if (trueColorRequest == request) {
            trueColorOutput = surface
            waitForKeyframeLocked()
        }
    }

    private var hevc = false
    private var av1Config: ByteArray? = null
    private var vps: ByteArray? = null
    private var sps: ByteArray? = null
    private var pps: ByteArray? = null
    @Volatile private var codec: MediaCodec? = null
    private var expectKeyframe = true
    @Volatile private var announcedW = 0
    @Volatile private var announcedH = 0
    // A thread that hands each picture to the surface as soon as MediaCodec has
    // it. Collecting output only when the next access unit arrives made a decoded
    @Volatile private var outputCodec: MediaCodec? = null
    private var reportedName = ""
    @Volatile private var surfaceReady = true
    private var ptsUs = 0L
    private var minInputBufferSize = 0
    private var activeAttemptKey: String? = null
    private var decoderStartedAtNs = 0L
    private var framesQueuedSinceStart = 0
    private var inputTimeoutsSinceStart = 0
    @Volatile private var outputReceivedSinceStart = false
    private val blacklistedAttempts = LinkedHashSet<String>()
    private val frameTimings = LinkedHashMap<Long, FrameLatencyAnchor>()
    private val receiveTimings = LinkedHashMap<Long, Long>()
    @Volatile private var receivePending = false
    private var frameListenerCodec: MediaCodec? = null

    private val lock = Any()
    private var recovering = false
    private val retryKeyframe = object : Runnable {
        override fun run() {
            synchronized(lock) {
                if (!recovering) return
                mainHandler.postDelayed(this, 500L)
            }
            onKeyframeNeeded()
        }
    }

    private fun waitForKeyframeLocked() {
        expectKeyframe = true
        if (!recovering) {
            recovering = true
            mainHandler.post(retryKeyframe)
        }
    }

    private fun stopRecoveryLocked() {
        if (recovering) {
            recovering = false
            mainHandler.removeCallbacks(retryKeyframe)
        }
    }

    fun decode(accessUnit: ByteArray, timing: FrameLatencyAnchor? = null, receiveStartNs: Long? = null) {
        synchronized(lock) {
            val outputReady = when {
                hdrRequest != null -> hdrOutput?.isValid == true
                trueColorRequest != null -> trueColorOutput?.isValid == true
                else -> surfaceReady
            }
            if (!outputReady) return
            val nals = splitNalUnits(accessUnit)
            if (nals.isEmpty()) return
            if (av1Config != null) {
                av1Config = null
                resetLocked()
            }

            val hasVps = nals.any { it.size > 1 && it[0] == 0x40.toByte() && it[1] == 0x01.toByte() }
            val hasSps264 = nals.any { it.isNotEmpty() && (it[0].toInt() and 0x9f) == 0x07 }
            var changed = false
            if ((hasVps && !hevc) || (hasSps264 && hevc)) {
                hevc = !hevc
                vps = null
                sps = null
                pps = null
                changed = true
            }

            val slices = ArrayList<ByteArray>(nals.size)
            var isSync = false
            var isCra = false
            for (nal in nals) {
                if (nal.isEmpty()) continue
                val first = nal[0].toInt() and 0xff
                if (hevc) {
                    when ((first ushr 1) and 0x3f) {
                        32 -> if (vps == null || !vps!!.contentEquals(nal)) { vps = nal; changed = true }
                        33 -> if (sps == null || !sps!!.contentEquals(nal)) { sps = nal; changed = true }
                        34 -> if (pps == null || !pps!!.contentEquals(nal)) { pps = nal; changed = true }
                        in 16..21 -> {
                            isSync = true
                            isCra = ((first ushr 1) and 0x3f) == 21
                            slices.add(nal)
                        }
                        in 0..9 -> slices.add(nal)
                    }
                } else {
                    when (first and 0x1f) {
                        7 -> if (sps == null || !sps!!.contentEquals(nal)) { sps = nal; changed = true }
                        8 -> if (pps == null || !pps!!.contentEquals(nal)) { pps = nal; changed = true }
                        5 -> { isSync = true; slices.add(nal) }
                        in 1..4 -> slices.add(nal)
                    }
                }
            }

            if (changed) resetLocked()
            if (slices.isEmpty()) return
            if (recovering) {
                // IDR/BLA reset prediction in the bitstream. Keep queued, valid
                // output through those refreshes. CRA can lead an open GOP.
                codec?.let { active ->
                    try {
                        drainLocked(active, waitFirstFrame = false)
                        if (isCra) { active.flush(); receiveTimings.clear(); receivePending = false }
                    } catch (_: Exception) {
                        resetLocked()
                    }
                }
            }
            if (expectKeyframe && !isSync) return
            if (codec == null && !configureLocked()) return

            val decoder = codec ?: return
            try {
                var needed = 0
                if (isSync) {
                    if (vps != null && vps!!.isNotEmpty()) needed += vps!!.size + 4
                    if (sps != null && sps!!.isNotEmpty()) needed += sps!!.size + 4
                    if (pps != null && pps!!.isNotEmpty()) needed += pps!!.size + 4
                }
                for (slice in slices) {
                    if (slice.isNotEmpty()) needed += slice.size + 4
                }
                val inputIndex = decoder.dequeueInputBuffer(10_000)
                if (inputIndex < 0) {
                    inputTimeoutsSinceStart++
                    if (checkStalledDecoderLocked()) return
                    waitForKeyframeLocked()
                    drainLocked(decoder, waitFirstFrame = false)
                    return
                }
                val buf = checkNotNull(decoder.getInputBuffer(inputIndex))
                if (buf.capacity() < needed) {
                    Log.w("OpenRemote", "MediaCodec input buffer too small (${buf.capacity()} < $needed), reconfiguring")
                    minInputBufferSize = maxOf(minInputBufferSize, needed * 2)
                    resetLocked()
                    waitForKeyframeLocked()
                    return
                }
                buf.clear()
                var total = 0
                if (isSync) {
                    total += putAnnexB(buf, vps)
                    total += putAnnexB(buf, sps)
                    total += putAnnexB(buf, pps)
                }
                for (slice in slices) {
                    total += putAnnexB(buf, slice)
                }
                ptsUs += 16_667L
                if (receiveStartNs != null && receiveStartNs > 0) {
                    receiveTimings[ptsUs] = receiveStartNs
                    while (receiveTimings.size > 64) receiveTimings.remove(receiveTimings.keys.first())
                    receivePending = true
                }
                val flags = if (isSync) MediaCodec.BUFFER_FLAG_KEY_FRAME else 0
                if (timing != null) {
                    if (installFrameListener(decoder, hdrRequest)) {
                        frameTimings[ptsUs] = timing
                        while (frameTimings.size > 64) frameTimings.remove(frameTimings.keys.first())
                    }
                }
                decoder.queueInputBuffer(inputIndex, 0, total, ptsUs, flags)
                framesQueuedSinceStart++
                expectKeyframe = false
                if (isSync) stopRecoveryLocked()
                drainLocked(decoder, waitFirstFrame = isSync || announcedW == 0)
                checkStalledDecoderLocked()
            } catch (e: Throwable) {
                Log.w("OpenRemote", "MediaCodec decode error (${activeAttemptKey ?: "unknown"}): ${e.javaClass.simpleName}: ${e.message}")
                if (!outputReceivedSinceStart) {
                    activeAttemptKey?.let { blacklistedAttempts.add(it) }
                }
                // An acquired input index may be unusable or partially filled.
                resetLocked()
                waitForKeyframeLocked()
            }
        }
    }

    fun decodeAv1(frame: ByteArray, receiveStartNs: Long? = null) {
        synchronized(lock) {
            if (!surfaceReady || frame.size <= 8 || (frame[4].toInt() and 0xff) != 0x81 ||
                (frame[5].toInt() and 0xe0) != 0 || (frame[6].toInt() and 0x7c) != 0x0c
            ) return
            val width = ((frame[0].toInt() and 0xff) shl 8) or (frame[1].toInt() and 0xff)
            val height = ((frame[2].toInt() and 0xff) shl 8) or (frame[3].toInt() and 0xff)
            if (width !in 1..8192 || height !in 1..8192) return
            // MediaCodec's AV1 csd-0 uses an AV1CodecConfigurationRecord,
            // as supplied by Android's MP4 extractor. Samples contain OBUs.
            val sequence = av1SequenceHeader(frame)
            if (sequence != null) {
                val config = frame.copyOfRange(0, 8) + sequence
                if (av1Config?.contentEquals(config) != true) {
                    stopRecoveryLocked()
                    resetLocked()
                    av1Config = config
                }
            }
            val config = av1Config ?: return
            if ((expectKeyframe && sequence == null) || (0 until 8).any { config[it] != frame[it] }) return
            if (codec == null) {
                val format = MediaFormat.createVideoFormat(MediaFormat.MIMETYPE_VIDEO_AV1, width, height)
                format.setInteger(MediaFormat.KEY_PROFILE, MediaCodecInfo.CodecProfileLevel.AV1ProfileMain8)
                format.setByteBuffer("csd-0", ByteBuffer.wrap(config, 4, config.size - 4).slice())
                if (!openDecoder(format, MediaFormat.MIMETYPE_VIDEO_AV1, "AV1")) return
            }
            val decoder = codec ?: return
            try {
                val index = decoder.dequeueInputBuffer(10_000)
                if (index >= 0) {
                    val buffer = decoder.getInputBuffer(index)
                    if (buffer == null || buffer.capacity() < frame.size - 8) {
                        resetLocked()
                        return
                    }
                    buffer.clear()
                    buffer.put(frame, 8, frame.size - 8)
                    ptsUs += 16_667L
                    if (receiveStartNs != null && receiveStartNs > 0) {
                        receiveTimings[ptsUs] = receiveStartNs
                        while (receiveTimings.size > 64) receiveTimings.remove(receiveTimings.keys.first())
                        receivePending = true
                    }
                    val flags = if (sequence != null) MediaCodec.BUFFER_FLAG_KEY_FRAME else 0
                    decoder.queueInputBuffer(index, 0, frame.size - 8, ptsUs, flags)
                    expectKeyframe = false
                }
                drainLocked(decoder, waitFirstFrame = sequence != null || announcedW == 0)
            } catch (_: Throwable) {
                resetLocked()
            }
        }
    }

    private data class DecoderAttempt(
        val name: String?,
        val lowLatency: Boolean,
        val priority: Boolean,
        val includeCsd: Boolean,
    ) {
        val key: String get() = "${name ?: "default"}|ll=$lowLatency|p=$priority|csd=$includeCsd"
    }

    private fun checkStalledDecoderLocked(): Boolean {
        if (outputReceivedSinceStart || codec == null) return false
        val attemptKey = activeAttemptKey ?: return false
        val elapsedMs = (System.nanoTime() - decoderStartedAtNs) / 1_000_000L
        val stalled = (framesQueuedSinceStart >= 10 && elapsedMs >= 1_800L) ||
            (inputTimeoutsSinceStart >= 15 && elapsedMs >= 1_500L)
        if (!stalled) return false
        Log.w(
            "OpenRemote",
            "Video decoder produced 0 output frames after ${elapsedMs}ms " +
                "(queued=$framesQueuedSinceStart, timeouts=$inputTimeoutsSinceStart), " +
                "blacklisting $attemptKey",
        )
        blacklistedAttempts.add(attemptKey)
        resetLocked()
        waitForKeyframeLocked()
        return true
    }

    private fun configureLocked(): Boolean {
        val spsBytes = sps ?: return false
        val ppsBytes = pps ?: return false
        val vpsBytes = if (hevc) (vps ?: return false) else null
        val mime = if (hevc) MediaFormat.MIMETYPE_VIDEO_HEVC else MediaFormat.MIMETYPE_VIDEO_AVC
        val buildFormat: (Boolean) -> MediaFormat = { includeCsd ->
            MediaFormat.createVideoFormat(mime, 1920, 1080).also { format ->
                if (includeCsd) {
                    if (hevc) {
                        val csd0 = ByteArrayOutputStream()
                        writeStartCode(csd0, vpsBytes!!)
                        writeStartCode(csd0, spsBytes)
                        writeStartCode(csd0, ppsBytes)
                        format.setByteBuffer("csd-0", ByteBuffer.wrap(csd0.toByteArray()))
                    } else {
                        val csd0 = ByteArrayOutputStream()
                        writeStartCode(csd0, spsBytes)
                        val csd1 = ByteArrayOutputStream()
                        writeStartCode(csd1, ppsBytes)
                        format.setByteBuffer("csd-0", ByteBuffer.wrap(csd0.toByteArray()))
                        format.setByteBuffer("csd-1", ByteBuffer.wrap(csd1.toByteArray()))
                    }
                }
                if (minInputBufferSize > 0) {
                    format.setInteger(MediaFormat.KEY_MAX_INPUT_SIZE, minInputBufferSize)
                }
            }
        }
        return openStandardDecoder(buildFormat, mime, if (hevc) "H.265" else "H.264")
    }

    private fun openStandardDecoder(
        buildFormat: (Boolean) -> MediaFormat,
        mime: String,
        videoName: String,
    ): Boolean {
        if (hdrRequest != null || trueColorRequest != null) {
            return openDecoder(buildFormat(true), mime, videoName)
        }
        val surface = try { producer.surface } catch (_: Throwable) { return false }
        if (!surface.isValid) return false

        val candidates = candidateDecoders(mime)
        val attempts = ArrayList<DecoderAttempt>(candidates.size * 3 + 2)
        for (info in candidates) {
            val supportsLowLatency = Build.VERSION.SDK_INT >= Build.VERSION_CODES.R && isHardware(info) &&
                runCatching {
                    info.getCapabilitiesForType(mime)
                        .isFeatureSupported(MediaCodecInfo.CodecCapabilities.FEATURE_LowLatency)
                }.getOrDefault(false)
            if (supportsLowLatency) {
                attempts.add(DecoderAttempt(info.name, lowLatency = true, priority = true, includeCsd = true))
            }
            attempts.add(DecoderAttempt(info.name, lowLatency = false, priority = false, includeCsd = true))
            attempts.add(DecoderAttempt(info.name, lowLatency = false, priority = false, includeCsd = false))
        }
        attempts.add(DecoderAttempt(null, lowLatency = false, priority = false, includeCsd = true))
        attempts.add(DecoderAttempt(null, lowLatency = false, priority = false, includeCsd = false))

        var viable = attempts.filterNot { blacklistedAttempts.contains(it.key) }
        if (viable.isEmpty()) {
            blacklistedAttempts.clear()
            viable = attempts
        }

        for (attempt in viable) {
            val created = try {
                if (attempt.name != null) MediaCodec.createByCodecName(attempt.name)
                else MediaCodec.createDecoderByType(mime)
            } catch (e: Throwable) {
                Log.w("OpenRemote", "Failed to create decoder ${attempt.key}: ${e.javaClass.simpleName}: ${e.message}")
                blacklistedAttempts.add(attempt.key)
                continue
            }
            val format = buildFormat(attempt.includeCsd)
            if (attempt.priority) {
                format.setInteger(MediaFormat.KEY_PRIORITY, 0)
            }
            if (attempt.lowLatency && Build.VERSION.SDK_INT >= Build.VERSION_CODES.R) {
                format.setInteger(MediaFormat.KEY_LOW_LATENCY, 1)
            }
            if (startDecoder(created, format, surface, videoName, attempt.key)) {
                Log.i("OpenRemote", "Started video decoder: ${attempt.key}")
                return true
            }
            blacklistedAttempts.add(attempt.key)
        }
        return false
    }

    private fun openDecoder(format: MediaFormat, mime: String, videoName: String): Boolean {
        val request = hdrRequest
        if (request != null) {
            val surface = hdrOutput?.takeIf { it.isValid } ?: return false
            if (mime != MediaFormat.MIMETYPE_VIDEO_HEVC) return false
            format.setInteger(MediaFormat.KEY_COLOR_STANDARD, MediaFormat.COLOR_STANDARD_BT2020)
            format.setInteger(MediaFormat.KEY_COLOR_TRANSFER, MediaFormat.COLOR_TRANSFER_ST2084)
            format.setInteger(MediaFormat.KEY_COLOR_RANGE, MediaFormat.COLOR_RANGE_LIMITED)
            format.setInteger(MediaFormat.KEY_PRIORITY, 0)
            for (name in hdrHardwareDecoders()) {
                val created = try { MediaCodec.createByCodecName(name) } catch (_: Exception) { continue }
                if (startDecoder(created, format, surface, "H.265 Main 10")) return true
            }
            onHDRUnavailable(request)
            return false
        }
        val trueColor = trueColorRequest
        if (trueColor != null) {
            val surface = trueColorOutput?.takeIf { it.isValid } ?: return false
            if (mime != MediaFormat.MIMETYPE_VIDEO_HEVC) return false
            for (name in trueColorDecoders) {
                val created = try { MediaCodec.createByCodecName(name) } catch (_: Exception) { continue }
                if (startDecoder(created, format, surface, "H.265 4:4:4")) return true
            }
            onTrueColorUnavailable(trueColor)
            return false
        }
        val surface = try { producer.surface } catch (_: Throwable) { return false }
        if (!surface.isValid) return false

        if (mime == MediaFormat.MIMETYPE_VIDEO_AV1) {
            for (name in av1HardwareDecoders()) {
                val created = try { MediaCodec.createByCodecName(name) } catch (_: Throwable) { continue }
                if (startDecoder(created, format, surface, videoName, "$name|av1")) return true
            }
            return false
        }

        val created = try {
            val name = findPreferredDecoder(mime)
            if (name != null) MediaCodec.createByCodecName(name) else MediaCodec.createDecoderByType(mime)
        } catch (_: Throwable) {
            try {
                MediaCodec.createDecoderByType(mime)
            } catch (_: Throwable) {
                return false
            }
        }
        return startDecoder(created, format, surface, videoName)
    }

    private fun startDecoder(
        created: MediaCodec,
        format: MediaFormat,
        surface: android.view.Surface,
        videoName: String,
        attemptKey: String? = null,
    ): Boolean {
        return try {
            val request = hdrRequest
            if (request != null || trueColorRequest != null) {
                check(Build.VERSION.SDK_INT >= 29 && created.codecInfo.isHardwareAccelerated)
            }
            created.configure(format, surface, null, 0)
            created.start()
            codec = created
            activeAttemptKey = attemptKey
            decoderStartedAtNs = System.nanoTime()
            framesQueuedSinceStart = 0
            inputTimeoutsSinceStart = 0
            outputReceivedSinceStart = false
            startOutputThread(created)
            if (request != null) check(installFrameListener(created, request))
            else if (onFirstSurfaceFrame != null) installFrameListener(created, null)
            val hw = if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                created.codecInfo.isHardwareAccelerated
            } else {
                !created.name.startsWith("OMX.google.", ignoreCase = true)
            }
            val label = buildString {
                append(videoName)
                append(" · MediaCodec")
                append(if (hw) " (GPU)" else " (CPU)")
            }
            if (label != reportedName) {
                reportedName = label
                if (trueColorRequest == null) onDecoderName(label)
            }
            true
        } catch (e: Throwable) {
            val tag = attemptKey ?: runCatching { created.name }.getOrDefault("codec")
            Log.w("OpenRemote", "MediaCodec start failed ($tag): ${e.javaClass.simpleName}: ${e.message}")
            try { created.release() } catch (_: Throwable) {}
            false
        }
    }

    // Register once for startup diagnostics, HDR or sampled access units.
    // Old peers therefore do not add per-frame callbacks on the UI thread.
    private fun installFrameListener(created: MediaCodec, request: String?): Boolean {
        if (frameListenerCodec === created) return true
        if (Build.VERSION.SDK_INT < Build.VERSION_CODES.M) return false
        return try {
            created.setOnFrameRenderedListener({ active, timestamp, renderedNs ->
                var timing: FrameLatencyAnchor? = null
                val current = synchronized(lock) {
                    if (codec === active) timing = frameTimings.remove(timestamp)
                    codec === active && hdrRequest == request
                }
                timing?.reading(renderedNs, System.nanoTime(), timestamp)?.let(onFrameLatency)
                if (current) {
                    // MediaCodec rendered to the surface. Flutter composition may be later.
                    onFirstSurfaceFrame?.let { report ->
                        onFirstSurfaceFrame = null
                        report()
                    }
                    if (request != null) onHDRPresented(request, timestamp)
                }
            }, mainHandler)
            frameListenerCodec = created
            true
        } catch (_: Throwable) { false }
    }

    private fun drainLocked(decoder: MediaCodec, waitFirstFrame: Boolean) {
        if (outputCodec === decoder) return  // the output thread collects pictures
        val info = MediaCodec.BufferInfo()
        var timeoutUs = if (waitFirstFrame) 15_000L else 0L
        while (true) {
            val outIndex = decoder.dequeueOutputBuffer(info, timeoutUs)
            timeoutUs = 0L
            when {
                outIndex == MediaCodec.INFO_OUTPUT_FORMAT_CHANGED -> formatChanged(decoder)
                outIndex >= 0 -> {
                    noteDecoded(decoder, info.presentationTimeUs)
                    val render = codec === decoder && rejectedOutput !== decoder
                    if (render && (announcedW == 0 || announcedH == 0)) {
                        try { formatChanged(decoder) } catch (_: Throwable) {}
                        if (announcedW == 0 || announcedH == 0) {
                            announcedW = 1920
                            announcedH = 1080
                        }
                    }
                    decoder.releaseOutputBuffer(outIndex, render)
                    if (render) renderedOutput()
                }
                else -> return
            }
        }
    }

    private fun noteDecoded(decoder: MediaCodec, pts: Long) {
        if (!receivePending) return
        val start = synchronized(lock) {
            val found = if (codec === decoder) receiveTimings.remove(pts) else null
            receivePending = receiveTimings.isNotEmpty()
            found
        } ?: return
        val now = System.nanoTime()
        if (now >= start && now - start < 10_000_000_000L) onReceiveInterval((now - start) / 1e6)
    }

    // 流畅优先 (smooth playback): Flutter's surface keeps only the newest
    // picture, so two pictures landing within one refresh showed one and dropped
    // the other. Smooth playback hands at most one picture to the surface per
    // display refresh, keeps the rest in MediaCodec (at most two waiting) and
    // releases the oldest at the next vsync. A backlog that lasts 30 refreshes
    // drops one picture to catch up. Requires the output thread.
    @Volatile private var smooth = false
    private val paceLock = Any()
    private val pending = ArrayDeque<Int>()
    private var pendingCodec: MediaCodec? = null
    private var releasedThisVsync = false
    private var backlog = 0
    private var vsyncPosted = false
    private var pacerThread: HandlerThread? = null
    private var pacer: Handler? = null
    private val onVsync = Choreographer.FrameCallback { vsync() }

    fun setSmooth(on: Boolean) {
        val enabled = on
        if (smooth == enabled) return
        smooth = enabled
        if (!enabled) synchronized(paceLock) {
            // Hand over what is waiting; the surface keeps the newest.
            val decoder = pendingCodec
            while (pending.isNotEmpty()) present(decoder, pending.removeFirst())
            pendingCodec = null
            backlog = 0
        }
    }

    private fun present(decoder: MediaCodec?, index: Int, render: Boolean = true) {
        if (decoder == null) return
        try {
            decoder.releaseOutputBuffer(index, render && codec === decoder)
            if (render && codec === decoder) renderedOutput()
        } catch (_: Throwable) {}
    }

    private fun pace(decoder: MediaCodec, index: Int) = synchronized(paceLock) {
        if (pendingCodec !== decoder) {
            pending.clear()
            pendingCodec = decoder
        }
        if (pending.isEmpty() && !releasedThisVsync) {
            releasedThisVsync = true
            present(decoder, index)
        } else {
            pending.addLast(index)
            while (pending.size > 2) present(decoder, pending.removeFirst(), render = false)
        }
        requestVsyncLocked()
    }

    private fun requestVsyncLocked() {
        if (vsyncPosted) return
        vsyncPosted = true
        val handler = pacer ?: HandlerThread("openremote-video-pacer").apply {
            priority = Thread.MAX_PRIORITY
            isDaemon = true
            start()
        }.let { thread ->
            pacerThread = thread
            Handler(thread.looper).also { pacer = it }
        }
        handler.post { Choreographer.getInstance().postFrameCallback(onVsync) }
    }

    private fun vsync() = synchronized(paceLock) {
        vsyncPosted = false
        val hadRelease = releasedThisVsync
        releasedThisVsync = false
        if (pending.isNotEmpty()) {
            present(pendingCodec, pending.removeFirst())
            releasedThisVsync = true
            backlog = if (pending.isEmpty()) 0 else backlog + 1
            if (backlog > 30) {
                present(pendingCodec, pending.removeFirst(), render = false)
                backlog = 0
            }
        }
        // Keep ticking while pictures wait or one just went out (so the next
        // arrival in this refresh queues behind it).
        if (releasedThisVsync || pending.isNotEmpty() || hadRelease) requestVsyncLocked()
    }

    private fun startOutputThread(decoder: MediaCodec) {
        outputCodec = decoder
        Thread({
            val info = MediaCodec.BufferInfo()
            while (outputCodec === decoder) {
                try {
                    val outIndex = decoder.dequeueOutputBuffer(info, 20_000L)
                    when {
                        outIndex == MediaCodec.INFO_OUTPUT_FORMAT_CHANGED -> formatChanged(decoder)
                        outIndex >= 0 -> {
                            noteDecoded(decoder, info.presentationTimeUs)
                            val render = codec === decoder && rejectedOutput !== decoder
                            if (render && (announcedW == 0 || announcedH == 0)) {
                                try { formatChanged(decoder) } catch (_: Throwable) {}
                                if (announcedW == 0 || announcedH == 0) {
                                    announcedW = 1920
                                    announcedH = 1080
                                }
                            }
                            if (render && smooth) pace(decoder, outIndex) else {
                                decoder.releaseOutputBuffer(outIndex, render)
                                if (render) renderedOutput()
                            }
                        }
                    }
                } catch (_: Throwable) {
                    // Stopped or released by resetLocked: done. Otherwise a
                    // Transient surface error.
                    // keep going.
                    if (outputCodec !== decoder) break
                    try { Thread.sleep(2) } catch (_: InterruptedException) { break }
                }
            }
            // If this thread ever stops while its codec runs, input drains again.
            synchronized(lock) { if (outputCodec === decoder) outputCodec = null }
        }, "openremote-video-output").apply {
            priority = Thread.MAX_PRIORITY
            isDaemon = true
        }.start()
    }

    private fun formatChanged(decoder: MediaCodec) {
        val f = decoder.outputFormat
        synchronized(lock) {
            if (codec !== decoder) return
            val trueColor = trueColorRequest
            if (trueColor != null && !AndroidTrueColor.acceptsOutput(f)) {
                if (rejectedOutput !== decoder) {
                    rejectedOutput = decoder
                    onTrueColorUnavailable(trueColor)
                }
                return
            }
        }
        val w = if (f.containsKey("crop-left") && f.containsKey("crop-right")) {
            f.getInteger("crop-right") - f.getInteger("crop-left") + 1
        } else {
            f.getInteger(MediaFormat.KEY_WIDTH)
        }
        val h = if (f.containsKey("crop-top") && f.containsKey("crop-bottom")) {
            f.getInteger("crop-bottom") - f.getInteger("crop-top") + 1
        } else {
            f.getInteger(MediaFormat.KEY_HEIGHT)
        }
        if (w > 0 && h > 0 && (w != announcedW || h != announcedH)) {
            announcedW = w
            announcedH = h
            mainHandler.post {
                if (surfaceReady && trueColorRequest == null) producer.setSize(w, h)
            }
        }
    }

    // A format change can precede the first buffer by several seconds.
    // Do not retire a retained picture until a buffer was actually submitted.
    private var deliveredW = 0
    private var deliveredH = 0
    private fun renderedOutput() {
        outputReceivedSinceStart = true
        val w = announcedW
        val h = announcedH
        if (w > 0 && h > 0 && (deliveredW != w || deliveredH != h)) {
            deliveredW = w
            deliveredH = h
            mainHandler.post { onVideoSize(w, h) }
        }
        onOutput()
    }

    private fun resetLocked() {
        synchronized(paceLock) { pending.clear(); pendingCodec = null }
        frameTimings.clear()
        receiveTimings.clear()
        receivePending = false
        frameListenerCodec = null
        activeAttemptKey = null
        decoderStartedAtNs = 0L
        framesQueuedSinceStart = 0
        inputTimeoutsSinceStart = 0
        outputReceivedSinceStart = false
        reportedName = ""
        val old = codec
        codec = null
        outputCodec = null
        rejectedOutput = null
        expectKeyframe = true
        if (old != null) {
            try { old.stop() } catch (_: Throwable) {}
            try { old.release() } catch (_: Throwable) {}
        }
    }

    fun release() {
        val threadToQuit: HandlerThread?
        val handlerToClear: Handler?
        synchronized(paceLock) {
            vsyncPosted = false
            handlerToClear = pacer
            pacer = null
            threadToQuit = pacerThread
            pacerThread = null
        }
        handlerToClear?.post {
            try { Choreographer.getInstance().removeFrameCallback(onVsync) } catch (_: Throwable) {}
        }
        threadToQuit?.quitSafely()
        synchronized(lock) {
            surfaceReady = false
            stopRecoveryLocked()
            resetLocked()
        }
        // VideoOutput.release() unregisters the Flutter texture and must run on @UiThread.
        mainHandler.post {
            try { producer.release() } catch (_: Throwable) {}
        }
    }

    companion object {
        private val regularCodecInfos: Array<MediaCodecInfo> by lazy {
            try {
                MediaCodecList(MediaCodecList.REGULAR_CODECS).codecInfos
            } catch (_: Throwable) {
                emptyArray()
            }
        }

        private val hevcHardwareSupported: Boolean by lazy {
            regularCodecInfos.any { info ->
                !info.isEncoder &&
                    info.supportedTypes.any { it.equals(MediaFormat.MIMETYPE_VIDEO_HEVC, ignoreCase = true) } &&
                    isHardware(info)
            }
        }

        private val cachedHdrHardwareDecoders: List<String> by lazy {
            if (Build.VERSION.SDK_INT < 34) return@lazy emptyList()
            val mime = MediaFormat.MIMETYPE_VIDEO_HEVC
            try {
                regularCodecInfos.mapNotNull { info ->
                    if (info.isEncoder || !info.isHardwareAccelerated ||
                        info.supportedTypes.none { it.equals(mime, ignoreCase = true) }) return@mapNotNull null
                    val capabilities = info.getCapabilitiesForType(mime)
                    info.name.takeIf {
                        capabilities.profileLevels.any { profile ->
                            profile.profile == MediaCodecInfo.CodecProfileLevel.HEVCProfileMain10HDR10
                        } && capabilities.videoCapabilities.isSizeSupported(1920, 1080)
                    }
                }
            } catch (_: Exception) {
                emptyList()
            }
        }

        private val cachedAv1HardwareDecoders: List<String> by lazy {
            if (Build.VERSION.SDK_INT < Build.VERSION_CODES.Q) return@lazy emptyList()
            val mime = MediaFormat.MIMETYPE_VIDEO_AV1
            try {
                regularCodecInfos.mapNotNull { info ->
                    if (info.isEncoder || !info.isHardwareAccelerated ||
                        info.supportedTypes.none { it.equals(mime, ignoreCase = true) }
                    ) return@mapNotNull null
                    val capabilities = info.getCapabilitiesForType(mime)
                    val main8 = capabilities.profileLevels.any {
                        it.profile == MediaCodecInfo.CodecProfileLevel.AV1ProfileMain8
                    }
                    info.name.takeIf { main8 && capabilities.videoCapabilities.isSizeSupported(1280, 720) }
                }
            } catch (_: Throwable) {
                emptyList()
            }
        }

        private fun canDecodeHevcHardware(): Boolean = hevcHardwareSupported

        fun codecsArgument(): String = buildList {
            if (av1HardwareDecoders().isNotEmpty()) add("av1")
            if (canDecodeHevcHardware()) add("h265")
            add("h264")
        }.joinToString(",")

        fun hdrSupported(): Boolean = hdrHardwareDecoders().isNotEmpty()

        private fun hdrHardwareDecoders(): List<String> = cachedHdrHardwareDecoders

        private fun av1HardwareDecoders(): List<String> = cachedAv1HardwareDecoders

        private fun isHardware(info: android.media.MediaCodecInfo): Boolean {
            return if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q) {
                info.isHardwareAccelerated
            } else {
                !info.name.startsWith("OMX.google.", ignoreCase = true) &&
                    !info.name.startsWith("c2.android.", ignoreCase = true)
            }
        }

        private fun candidateDecoders(mime: String): List<MediaCodecInfo> {
            return try {
                val matching = regularCodecInfos.filter { info ->
                    !info.isEncoder &&
                        !(Build.VERSION.SDK_INT >= Build.VERSION_CODES.Q && info.isAlias) &&
                        !info.name.endsWith(".secure", ignoreCase = true) &&
                        info.supportedTypes.any { it.equals(mime, ignoreCase = true) }
                }
                val hardware = matching.filter { isHardware(it) }
                val software = matching.filterNot { isHardware(it) }
                hardware + software
            } catch (_: Throwable) {
                emptyList()
            }
        }

        private fun findPreferredDecoder(mime: String): String? {
            return candidateDecoders(mime).firstOrNull()?.name
        }

        private fun av1SequenceHeader(frame: ByteArray): ByteArray? {
            var offset = 8
            while (offset < frame.size) {
                val start = offset
                val header = frame[offset++].toInt() and 0xff
                if ((header and 0x83) != 2) return null
                if ((header and 4) != 0) offset++
                var length = 0
                var sized = false
                for (shift in 0 until 28 step 7) {
                    if (offset >= frame.size) return null
                    val part = frame[offset++].toInt() and 0xff
                    length = length or ((part and 0x7f) shl shift)
                    if ((part and 0x80) == 0) {
                        sized = true
                        break
                    }
                }
                if (!sized || length > frame.size - offset) return null
                offset += length
                if (((header ushr 3) and 15) == 1) return frame.copyOfRange(start, offset)
            }
            return null
        }

        private fun writeStartCode(out: ByteArrayOutputStream, nal: ByteArray) {
            out.write(0); out.write(0); out.write(0); out.write(1)
            out.write(nal)
        }

        private fun putAnnexB(buf: ByteBuffer, nal: ByteArray?): Int {
            if (nal == null || nal.isEmpty()) return 0
            buf.put(0); buf.put(0); buf.put(0); buf.put(1)
            buf.put(nal)
            return nal.size + 4
        }

        private fun splitNalUnits(data: ByteArray): List<ByteArray> {
            val result = ArrayList<ByteArray>()
            var begin = -1
            var i = 0
            while (i + 2 < data.size) {
                if (data[i].toInt() == 0 && data[i + 1].toInt() == 0) {
                    val startLen = when {
                        data[i + 2].toInt() == 1 -> 3
                        i + 3 < data.size && data[i + 2].toInt() == 0 && data[i + 3].toInt() == 1 -> 4
                        else -> 0
                    }
                    if (startLen != 0) {
                        if (begin >= 0 && i > begin) {
                            result.add(data.copyOfRange(begin, i))
                        }
                        begin = i + startLen
                        i += startLen
                        continue
                    }
                }
                i++
            }
            if (begin >= 0 && begin < data.size) {
                result.add(data.copyOfRange(begin, data.size))
            }
            return result
        }
    }
}
