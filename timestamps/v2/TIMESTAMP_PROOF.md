# Cryptographic Timestamp Proof — paper_albert-cyclic-generation-prime-seven (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_albert-cyclic-generation-prime-seven (v2)`
- **Proof Package Generated:** `2026-12-24 04:12:21 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3447ed6af16a93fccac8166792d5687b56adc28e8d3e057e1187ee73131f4b8a`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 04:12:15 UTC** (signed by DigiCert, serial `0x6214A736057CAAEA235A7A37D518B507`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 04:12 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `albert_cyclic_generation_prime_seven_v2.pdf` | 399,193 | `1e682c32c11fb87289d605c47230601722dd5f7cc6476f63fd21ebc882d55ffc` |
| `albert_cyclic_generation_prime_seven_v2.tex` | 26,037 | `727397105c2b38568debec03017efcd3d4cb187a576255a940023f840598d05b` |
| `albert_cyclic_generation_prime_seven_v2_source.zip` | 10,260 | `d2bc45f5e8d2384e4f7c4445b9bc63736d3b8f40e390f0ec6aadfb71d52bf80d` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3447ed6af16a93fccac8166792d5687b56adc28e8d3e057e1187ee73131f4b8a`) at **`2026-12-24 04:12:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `albert_cyclic_generation_prime_seven_v2.pdf.tsr` certifies `albert_cyclic_generation_prime_seven_v2.pdf` (SHA-256 `1e682c32c11fb87289d605c47230601722dd5f7cc6476f63fd21ebc882d55ffc`) at **`2026-12-24 04:12:15 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3447ed6af16a93fccac8166792d5687b56adc28e8d3e057e1187ee73131f4b8a`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `albert_cyclic_generation_prime_seven_v2.pdf.ots` certifies `albert_cyclic_generation_prime_seven_v2.pdf` (SHA-256 `1e682c32c11fb87289d605c47230601722dd5f7cc6476f63fd21ebc882d55ffc`) — **Pending Bitcoin confirmation — submitted 2026-12-24 04:12 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25587221
- **GitHub:** https://github.com/david44hello/paper_albert-cyclic-generation-prime-seven/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25587221`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_albert-cyclic-generation-prime-seven/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_albert-cyclic-generation-prime-seven`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_albert-cyclic-generation-prime-seven (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `albert_cyclic_generation_prime_seven_v2.pdf` and `albert_cyclic_generation_prime_seven_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
