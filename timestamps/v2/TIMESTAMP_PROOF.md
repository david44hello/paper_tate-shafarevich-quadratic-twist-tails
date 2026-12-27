# Cryptographic Timestamp Proof — paper_tate-shafarevich-quadratic-twist-tails (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_tate-shafarevich-quadratic-twist-tails (v2)`
- **Proof Package Generated:** `2026-12-27 09:45:41 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `1b3f4a07aa24b56162c11e79528b618bfaa11fdc7fcc02feca9d717be8a0a970`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 09:45:35 UTC** (signed by DigiCert, serial `0xFACFE1C78B1F2E65AAC7646AB8E2221A`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 09:45 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `tate_shafarevich_quadratic_twist_tails_v2.pdf` | 460,888 | `d5a09307620fc46f3d6442c347a0dc7debac8a3d530e23f8b2bd2f0a8013cb3b` |
| `tate_shafarevich_quadratic_twist_tails_v2.tex` | 47,047 | `8247f120a07e1fe92232ee58446012bf70563d848891a9dbb51d62e533421220` |
| `tate_shafarevich_quadratic_twist_tails_v2_source.zip` | 17,794 | `291108b0fe6819777af19c9a7a5e1e2864f0eaff313d5e7b487f92740d45886b` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `1b3f4a07aa24b56162c11e79528b618bfaa11fdc7fcc02feca9d717be8a0a970`) at **`2026-12-27 09:45:35 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `tate_shafarevich_quadratic_twist_tails_v2.pdf.tsr` certifies `tate_shafarevich_quadratic_twist_tails_v2.pdf` (SHA-256 `d5a09307620fc46f3d6442c347a0dc7debac8a3d530e23f8b2bd2f0a8013cb3b`) at **`2026-12-27 09:45:35 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `1b3f4a07aa24b56162c11e79528b618bfaa11fdc7fcc02feca9d717be8a0a970`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `tate_shafarevich_quadratic_twist_tails_v2.pdf.ots` certifies `tate_shafarevich_quadratic_twist_tails_v2.pdf` (SHA-256 `d5a09307620fc46f3d6442c347a0dc7debac8a3d530e23f8b2bd2f0a8013cb3b`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:45 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25680626
- **GitHub:** https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25680626`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `tate_shafarevich_quadratic_twist_tails_v2.pdf` and `tate_shafarevich_quadratic_twist_tails_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
