# aizelin-net

[Français](README.md) · **English**

Aizelin project 21: Ethernet II, ARP, IPv4 and UDP frame encoders and parsers proved in Rocq, CRC-32 included. Scoping and limits: [docs/cadrage.en.md](docs/cadrage.en.md). License: [Apache-2.0](LICENSE).

## Status (axiom-free)
- `spec/Bytes.v`: bytes, little-endian and big-endian integers, bits in wire order.
- `spec/Crc32.v`: CRC-32 defined as a polynomial remainder, bit-by-bit and table computations proved equal to that definition; every error burst of at most 32 bits is detected.
- `spec/Checksum.v`: Internet checksum (RFC 1071); one wrong byte is always detected.
- `spec/Frames.v`: UDP, IPv4 without options, ARP, Ethernet II; round trip proved in both directions for each layer.
- `spec/Stack.v`: whole frame, padding included (`dec_enc_frame`, `enc_dec_frame`, `burst_refused`).
- `spec/Test.v`: CRC-32("123456789") = 0xCBF43926, one UDP frame and one ARP frame built by the Linux stack, faulty frames refused.

## Build
`bash scripts/build.sh` (Rocq 9.2, opam switch `riscv-verified`): fails on an admitted proof or an axiom. Documentation: `python3 scripts/check-docs.py`.

## Limits
No driver, no PHY, no fragmentation, no TCP; no extracted code. Full list in [docs/cadrage.en.md](docs/cadrage.en.md#not-covered).
