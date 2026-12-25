# Scoping: Ethernet, ARP, IPv4 and UDP frames (project 21)

[Français](cadrage.md) · **English**

## Scope
The part of a minimal network stack that needs neither board nor processor: pure Rocq functions on byte lists (`Byte.byte`), with their proofs. A frame starts at the destination address and ends with the frame check sequence (FCS); the preamble is not included.

## CRC-32 (`spec/Crc32.v`)
- Reference `crc_spec`: complement of the remainder, read in reverse, of `X^32 M(X) + X^n (X^31 + ... + 1)` modulo the IEEE 802.3 polynomial `G`, first transmitted bit as highest degree. The remainder is defined by the existence of a quotient over GF(2) and a degree below 32; it is unique (`crc_spec_unique`).
- `crc32_poly`: the bit-by-bit computation satisfies the reference; `crc32_tab_correct`: the computation with a 256-entry table is equal to it.
- `burst_detected`: in an accepted frame, any non-zero error contained in 32 consecutive bits, FCS included, is refused; `single_bit_detected` is the one-bit case. The bound is exact: a 33-bit pattern equal to `G` is not detected (example in `spec/Test.v`). The received frame must have the same length; wider errors are not addressed.

## Frames (`spec/Frames.v`, `spec/Stack.v`)
For each layer, `dec (enc x) = Some x` when `x` is well formed, and `dec b = Some x` gives `x` well formed and `enc x = b`. For the whole frame: `dec_enc_frame` and `enc_dec_frame`.
- **Padding**: a payload shorter than 46 bytes is padded. The added bytes are a field `fpad` of the parsed frame, which is what makes the second direction exact. `send` writes zeros; non-zero padding is accepted and made visible. Padding longer than needed is refused.
- **IPv4**: `IHL` = 5, no fragment and no reserved bit, consistent total length. The checksum field must be exactly the computed value. `ip_strict_vs_rfc`: the RFC 1071 check additionally accepts only 0xFFFF when the computed value is 0. `ip_wrong_field_refused`: any other checksum is refused; `ip_byte_error_refused`: one wrong byte anywhere in the header is refused.
- **UDP**: exact length, checksum with pseudo-header (RFC 768), a zero result being emitted as 0xFFFF. `udp_sum_verifies` and `udp_emitted_verifies`: the emitted checksum is non-zero and passes the receiver check, pseudo-header included; `udp_strict_vs_rfc`: for a non-zero field, that check accepts only the computed value. `udp_bad_sum_refused`: an incorrect non-zero field is refused; `udp_byte_error_refused`: a changed byte in a segment with a computed checksum is refused if the received field is not zero. An absent checksum (zero field) is accepted and reported as `ucs = false`: modified data is then accepted if the FCS is recomputed.
- **ARP**: Ethernet and IPv4 only, request or reply.
- **Ethernet II**: type at least 1536, payload of 46 to 1500 bytes.

## Executable code: checksum (`src/ChecksumCode.v`, `proofs/`)
- `inet_sum(p, n)` reads `n` bytes one by one (16-bit words in network order, no alignment required), accumulates on 32 bits, folds the carries twice and returns the `cksum` of the buffer, for every length `n` ≤ 131074, odd included (beyond that, the accumulator may overflow). `ip_ok(p)` returns 1 if `rfc_ok` holds for the 20 bytes at `p`, 0 otherwise: the checksum only, not version, `IHL` or total length.
- Limits of `ip_ok`: it is only valid for a header with `IHL` = 5 (with options, the checksum covers `IHL` × 4 bytes); it also accepts the field 0xFFFF when the computed value is 0, which `dec_ip` refuses (`ip_strict_vs_rfc`).
- `inet_sum` returns the numeric value of the field: the caller writes it most significant byte first (a direct `sh` on RV32, which is little-endian, swaps the two bytes).
- Source: `inet_sum_ok`, `ip_ok_ok` (`proofs/ChecksumC.v`). RV32IM binary, riscv-coq semantics: `inet_sum_binary`, `ip_ok_binary` (`proofs/ChecksumE2E.v`): return to the caller, result in `a0`, memory unchanged outside the stack, input/output log unchanged, only caller-saved registers modified. The final state is not described further: neither `nextPc`, nor executable addresses, nor all registers being defined, nor the trace being present; two calls in a row therefore do not follow.
- Assumptions: code loaded, executable, at an address that is a multiple of 4; `pc` at the function entry, `nextPc` = `pc` + 4; return address `ra` a multiple of 4; registers `x1` to `x31` defined; leakage trace (`getTrace`) present; stack of at least `req_stack_net` words, of a size that is a multiple of 4, `sp` at its top; buffer disjoint from code and stack; arguments in `a0` (and `a1`); buffer of `n` ≤ 131074 bytes for `inet_sum`, of 20 bytes for `ip_ok`.
- Witnesses (`proofs/ChecksumWitness.v`): IPv4 header of the UDP frame of `spec/Test.v` accepted, the same with one wrong byte refused, 25-byte UDP segment with pseudo-header; computed execution of the binary on these inputs and on three others, one of which produces a carry in the second fold.
- Trusted base: Rocq kernel, riscv-coq semantics, the statements above, functional and propositional extensionality. Nothing is measured or run on hardware.

## Executable code: CRC-32 (`src/Crc32Code.v`, `proofs/Crc32*.v`)
- `crc32(p, n)` reads `n` bytes one by one and performs eight steps per byte, with no table and no branch on the data; it returns `crc32` of the buffer (`spec/Crc32.v`), hence the IEEE 802.3 CRC (`crc32_poly`), for every length `n` < 2^32.
- Source: `crc32_ok`: termination, memory and input/output log unchanged, no axiom. Hypothesis: `n` readable bytes from `p`. Independence of timing from the data is stated neither for the source nor for the binary.
- RV32IM binary (`crc32_binary`, `proofs/Crc32E2E.v`), 224 bytes, separate from the checksum binary: return to the caller, `crc32` of the buffer in `a0`, which also satisfies `crc_spec`; memory unchanged outside the stack, input/output log unchanged, only caller-saved registers modified. Same machine assumptions and same trusted base as `inet_sum_binary`, with a stack of at least `req_stack_crc` = 13 words and no specific bound on `n`.
- The FCS is written least significant byte first (`add_fcs`); neither writing nor checking the FCS (`fcs_ok`) exists as code.
- Witnesses (`proofs/Crc32Witness.v`): computed execution of the source by the bedrock2 interpreter: "123456789" gives 0xCBF43926, empty buffer, buffer wrapping around the address space, wrong byte. Binary (`proofs/Crc32E2EWitness.v`): concrete initial states satisfying every hypothesis of `crc32_binary` ("123456789", the same with one wrong byte, empty buffer) and computed execution from these states.
- Mutation tests (`scripts/mutants-crc.sh`): thirteen broken versions of the source, each compiled and then refused by Rocq in `crc32_ok`: polynomial (two), initial value, final complement, number of bits per byte (two), tested bit, register overwritten by the byte, loop bound, fixed pointer, endless loop, memory write (two). They exercise the source proof, not the binary proof or the specification.

## Not covered
Board driver, PHY, hardware MAC, DMA rings, interrupts; preamble and timing; VLAN, 802.3 length-field frames, jumbo frames; IPv4 options and fragmentation, IPv6, ICMP, TCP; ARP table, routing, address filtering (a multicast source is accepted). Apart from the checksum and CRC-32, the functions are specifications executable inside Rocq: no extraction, no C or assembly code. No speed measurement. A CRC is no protection against an attacker.
