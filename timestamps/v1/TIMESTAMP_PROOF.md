# Cryptographic Timestamp Proof — paper_tate-shafarevich-quadratic-twist-tails (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_tate-shafarevich-quadratic-twist-tails (v1)`
- **Proof Package Generated:** `2026-12-20 03:47:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `9b9c6017fc5a4ffcc77795e29c3fa94716b40483ee4b26969fe5f00c9c4b769f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 03:47:22 UTC** (signed by DigiCert, serial `0xC60C20B4DC44C76213A3364D9DA1A805`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Confirmed in Bitcoin block #980874 at 2026-12-20 04:17:55 UTC** (block hash `000000000000000000008ef525ed5dcb4fec74ef769dc7aa7147ebd476d12c86`; cryptographically verified merkle root)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `SHA256SUMS` | 391 | `de3d824b2f69a18f258b08a0e83255f1ddd85b910057b8f87eb8d4718b5e9b43` |
| `tate_shafarevich_quadratic_twist_tails_v1.pdf` | 452,101 | `b4194db3dcb17b3af516ff3a00ba62041dfea2786527be1bcd7fd77531ae985d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `9b9c6017fc5a4ffcc77795e29c3fa94716b40483ee4b26969fe5f00c9c4b769f`) at **`2026-12-20 03:47:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `tate_shafarevich_quadratic_twist_tails_v1.pdf.tsr` certifies `tate_shafarevich_quadratic_twist_tails_v1.pdf` (SHA-256 `b4194db3dcb17b3af516ff3a00ba62041dfea2786527be1bcd7fd77531ae985d`) at **`2026-12-20 03:47:22 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `9b9c6017fc5a4ffcc77795e29c3fa94716b40483ee4b26969fe5f00c9c4b769f`) — **Confirmed in Bitcoin block #980874 at `2026-12-20 04:17:55 UTC`** (block `000000000000000000008ef525ed5dcb4fec74ef769dc7aa7147ebd476d12c86`).
- **OpenTimestamps (`.ots`):** `tate_shafarevich_quadratic_twist_tails_v1.pdf.ots` certifies `tate_shafarevich_quadratic_twist_tails_v1.pdf` (SHA-256 `b4194db3dcb17b3af516ff3a00ba62041dfea2786527be1bcd7fd77531ae985d`) — **Confirmed in Bitcoin block #980874 at `2026-12-20 04:17:55 UTC`** (block `000000000000000000008ef525ed5dcb4fec74ef769dc7aa7147ebd476d12c86`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails/tree/v1
- **Wayback Machine** (`https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_tate-shafarevich-quadratic-twist-tails`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_tate-shafarevich-quadratic-twist-tails (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `tate_shafarevich_quadratic_twist_tails_v1.pdf` and `tate_shafarevich_quadratic_twist_tails_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
