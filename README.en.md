# aizelin-net

[Français](README.md) · **English**

Aizelin project 21: Ethernet II, ARP, IPv4 and UDP frame encoders and parsers proved in Rocq, CRC-32 included. Scoping and limits: [docs/cadrage.en.md](docs/cadrage.en.md). License: [Apache-2.0](LICENSE).

## Status (axiom-free)
- `spec/Bytes.v`: bytes, little-endian and big-endian integers, bits in wire order.
- `spec/Crc32.v`: CRC-32 defined as a polynomial remainder, bit-by-bit and table computations proved equal to that definition; every error burst of at most 32 bits is detected by the frame check sequence (FCS) check, in a frame of the same length.
- `spec/Checksum.v`: Internet checksum (RFC 1071); in a byte string accepted by the receiver check (`rfc_ok`), changing a single byte makes that check fail (`byte_error_detected`).
- `spec/Frames.v`: UDP, IPv4 without options, ARP, Ethernet II; round trip proved in both directions for each layer. IPv4 header: one wrong byte is refused. UDP: the emitted checksum passes the RFC 768 check, pseudo-header included; an incorrect non-zero field is refused, and so is a changed byte in a segment sent with a checksum, as long as the received field is not zero. A field set to zero means "no checksum" (allowed by RFC 768): modified data is then accepted if the FCS is recomputed.
- `spec/Stack.v`: whole frame, padding included (`dec_enc_frame`, `enc_dec_frame`, `burst_refused`).
- `spec/Test.v`: CRC-32("123456789") = 0xCBF43926, one UDP frame and one ARP frame parsed and re-emitted identically, faulty frames refused, limits shown (33-bit pattern, absent UDP checksum).

## Build
`bash scripts/build.sh` (Rocq 9.2 on the `PATH`, or in the directory given by `ROCQ_BIN`): fails on an admitted proof or an axiom. Documentation: `python3 scripts/check-docs.py`.

## Limits
There is no circuit and no executable code: the functions run only inside Rocq. No driver, no PHY, no fragmentation, no TCP. Full list in [docs/cadrage.en.md](docs/cadrage.en.md#not-covered).
