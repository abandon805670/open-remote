// SPDX-License-Identifier: GPL-3.0-only
// OpenRemote original portions only. Copyright (c) 2026 pepedd864.
// See LICENSE and NOTICE (GPLv3 section 7(b) attribution). No warranty.
// Third-party materials retain their own licenses. See THIRD_PARTY.md.

import java.security.KeyStore
import java.security.MessageDigest
import java.util.HexFormat

plugins {
    id("com.android.application")
    // The Flutter Gradle Plugin must be applied after the Android and Kotlin Gradle plugins.
    id("dev.flutter.flutter-gradle-plugin")
}

// Use the key that signed the installed release across workstations and SDK workspaces.
fun signingEnvironment(name: String) =
    providers.environmentVariable("OPENREMOTE_ANDROID_$name")

val releaseKeystore = file(
    signingEnvironment("KEYSTORE")
        .orElse("${System.getProperty("user.home")}/.android/debug.keystore").get()
)
val releaseStorePassword = signingEnvironment("STORE_PASSWORD").orElse("android").get()
val releaseKeyAlias = signingEnvironment("KEY_ALIAS").orElse("androiddebugkey").get()
val releaseKeyPassword = signingEnvironment("KEY_PASSWORD").orElse("android").get()
val releaseCertificate = signingEnvironment("CERT_SHA256")
    .orElse("0eba4031619fc869d28bb9a9586705776a5f53a4efc2c317014020fd72e14400").get().lowercase()

val verifyReleaseSigningIdentity by tasks.registering {
    doLast {
        check(releaseKeystore.isFile) { "OpenRemote release keystore is missing: $releaseKeystore" }
        val keystore = KeyStore.getInstance(releaseKeystore, releaseStorePassword.toCharArray())
        check(keystore.isKeyEntry(releaseKeyAlias)) { "The OpenRemote release key alias is unavailable" }
        val digest = MessageDigest.getInstance("SHA-256").digest(keystore.getCertificate(releaseKeyAlias).encoded)
        check(HexFormat.of().formatHex(digest) == releaseCertificate) {
            "OpenRemote release signing certificate does not match the expected SHA-256"
        }
    }
}

tasks.matching { it.name == "preReleaseBuild" || it.name == "validateSigningRelease" }.configureEach {
    dependsOn(verifyReleaseSigningIdentity)
}

android {
    namespace = "org.openremote.app"
    compileSdk = flutter.compileSdkVersion
    ndkVersion = flutter.ndkVersion

    compileOptions {
        sourceCompatibility = JavaVersion.VERSION_17
        targetCompatibility = JavaVersion.VERSION_17
    }

    defaultConfig {
        applicationId = "org.openremote.app.hwfix"
        manifestPlaceholders["appLabel"] = "OpenRemote 修复版"
        // You can update the following values to match your application needs.
        // For more information, see: https://flutter.dev/to/review-gradle-config.
        minSdk = maxOf(flutter.minSdkVersion, 24)
        targetSdk = flutter.targetSdkVersion
        // Uses the version code from pubspec.yaml. When using split APKs, 1000 * ABI_VERSION
        // is added automatically by Flutter. (https://developer.android.com/studio/build/configure-apk-splits#configure-APK-versions)
        // You can force using the value of versionCode by specifying the `-P force-version-code-ignoring-abi=true`
        // flag during build.
        versionCode = flutter.versionCode
        versionName = flutter.versionName
    }

    val releaseSigning = signingConfigs.create("stableRelease") {
        storeFile = releaseKeystore
        storePassword = releaseStorePassword
        keyAlias = releaseKeyAlias
        keyPassword = releaseKeyPassword
    }
    buildTypes {
        release {
            signingConfig = releaseSigning
        }
    }
}

kotlin {
    compilerOptions {
        jvmTarget = org.jetbrains.kotlin.gradle.dsl.JvmTarget.JVM_17
    }
}

flutter {
    source = "../.."
}
