# Cryptographic Timestamp Proof — paper_hibi-li-conjecture (v7)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_hibi-li-conjecture (v7)`
- **Proof Package Generated:** `2026-12-24 17:56:04 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `2294e93da166dcdfb0448f203ae2de8d834775bb7be13f84b47ea19e085b806f`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 17:55:58 UTC** (signed by DigiCert, serial `0xC7A2EFA01210750EB9A0F02A99BE81CF`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 17:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `Goel_Hibi_Li_2016_conjecture_fully_resolved_v7.pdf` | 499,757 | `edd52173cbc67da01f116be31731183bc78a5d232277af51052fcdb8a79a2947` |
| `Goel_Hibi_Li_2016_conjecture_fully_resolved_v7.tex` | 80,178 | `963220d1e926dfadde4ca21e20ed3fffa9162e0cea29ffc385e18fb310c014ce` |
| `Goel_Hibi_Li_2016_conjecture_fully_resolved_v7_source.zip` | 26,528 | `18d033c816ca14c98d3704d5b3bfc52e7f374345e31672a3e590e150729b2b33` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `2294e93da166dcdfb0448f203ae2de8d834775bb7be13f84b47ea19e085b806f`) at **`2026-12-24 17:55:58 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `Goel_Hibi_Li_2016_conjecture_fully_resolved_v7.pdf.tsr` certifies `Goel_Hibi_Li_2016_conjecture_fully_resolved_v7.pdf` (SHA-256 `edd52173cbc67da01f116be31731183bc78a5d232277af51052fcdb8a79a2947`) at **`2026-12-24 17:55:58 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `2294e93da166dcdfb0448f203ae2de8d834775bb7be13f84b47ea19e085b806f`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `Goel_Hibi_Li_2016_conjecture_fully_resolved_v7.pdf.ots` certifies `Goel_Hibi_Li_2016_conjecture_fully_resolved_v7.pdf` (SHA-256 `edd52173cbc67da01f116be31731183bc78a5d232277af51052fcdb8a79a2947`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25609238
- **GitHub:** https://github.com/david44hello/paper_hibi-li-conjecture/tree/v7
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25609238`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_hibi-li-conjecture/tree/v7`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_hibi-li-conjecture`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_hibi-li-conjecture (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `Goel_Hibi_Li_2016_conjecture_fully_resolved_v7.pdf` and `Goel_Hibi_Li_2016_conjecture_fully_resolved_v7.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
