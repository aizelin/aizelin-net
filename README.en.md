# aizelin-net

[Français](README.md) · **English**

Aizelin project 21: Ethernet II, ARP, IPv4 and UDP frame encoders and parsers proved in Rocq, CRC-32 included. Scoping and limits: [docs/cadrage.en.md](docs/cadrage.en.md). License: [Apache-2.0](LICENSE).

## Status (axiom-free, except the binary and its witnesses: see Build)
- `spec/Bytes.v`: bytes, little-endian and big-endian integers, bits in wire order.
- `spec/Crc32.v`: CRC-32 defined as a polynomial remainder, bit-by-bit and table computations proved equal to that definition; every error burst of at most 32 bits is detected by the frame check sequence (FCS) check, in a frame of the same length.
- `spec/Checksum.v`: Internet checksum (RFC 1071); in a byte string accepted by the receiver check (`rfc_ok`), changing a single byte makes that check fail (`byte_error_detected`).
- `spec/Frames.v`: UDP, IPv4 without options, ARP, Ethernet II; round trip proved in both directions for each layer. IPv4 header: one wrong byte is refused. UDP: the emitted checksum passes the RFC 768 check, pseudo-header included; an incorrect non-zero field is refused, and so is a changed byte in a segment sent with a checksum, as long as the received field is not zero. A field set to zero means "no checksum" (allowed by RFC 768): modified data is then accepted if the FCS is recomputed.
- `spec/Stack.v`: whole frame, padding included (`dec_enc_frame`, `enc_dec_frame`, `burst_refused`).
- `spec/Test.v`: CRC-32("123456789") = 0xCBF43926, one UDP frame and one ARP frame parsed and re-emitted identically, faulty frames refused, limits shown (33-bit pattern, absent UDP checksum).
- `src/ChecksumCode.v`, `proofs/`: bedrock2 code for the checksum (`inet_sum`) and the IPv4 header check (`ip_ok`), proved equal to `cksum` (buffer of at most 131074 bytes) and `rfc_ok`, then on the RV32IM binary produced by the verified compiler (`inet_sum_binary`, `ip_ok_binary`), memory unchanged outside the stack, final state allowing another call; `ip_ok` is only valid for `IHL` = 5.
- `src/Crc32Code.v`, `proofs/Crc32*.v`: bedrock2 code for CRC-32, bit by bit and without a table, proved equal to `crc32` for every length that fits in a word, then on its RV32IM binary (`crc32_binary`, `proofs/Crc32E2E.v`), with the buffer disjoint from code and stack, memory unchanged outside the stack.

## Build
`bash scripts/build.sh` (Rocq 9.2 on the `PATH`, or in the directory given by `ROCQ_BIN`): fails on an admitted proof or an axiom. Code and binary: `bash scripts/build-impl.sh` (built bedrock2, directory given by `DEPS`, required); the only accepted axioms, for the binary theorems and witnesses, are functional and propositional extensionality. `bash scripts/mutants.sh` (same variables) submits seven broken versions of the checksum code, all refused by the proofs. `bash scripts/mutants-crc.sh` does the same with thirteen broken versions of the CRC-32 code, all refused. Documentation: `python3 scripts/check-docs.py`.

## Limits
There is no circuit; only the checksum, its header check and CRC-32 exist as executable code, the other functions run only inside Rocq. No driver, no PHY, no fragmentation, no TCP. Full list in [docs/cadrage.en.md](docs/cadrage.en.md#not-covered).
