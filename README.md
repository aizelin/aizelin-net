> **This project has moved** to [aizelin-modules/net](https://github.com/aizelin/aizelin-modules/tree/main/net). This repository is archived.

<div align="center">

# aizelin-net

[Français](README.fr.md) · **English**

**Ethernet, ARP, IPv4 and UDP frame encoders and parsers, proved in Rocq, with proved RV32IM code for their checksums.**<br/>
Parsing undoes encoding, encoding undoes parsing, and the CRC-32 check refuses every error burst of at most 32 bits.

[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
![Rocq 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![Scope: specification and checksum code](https://img.shields.io/badge/scope-specification%20%2B%20checksum%20code-283272)

[At a glance](#at-a-glance) · [How it works](#how-it-works) · [Theorems](#what-is-proved) · [Hypotheses](#what-is-assumed) · [Limits](#what-is-not-proved) · [Build](#build)

</div>

---

> [!IMPORTANT]
> **This is not a network stack.** Only the CRC-32, the Internet checksum and the checksum test of an IPv4 header exist as machine code. The encoders and parsers are functions that run inside Rocq. There is no driver, and nothing here has been measured or run on hardware.

## At a glance

| | |
|---|---|
| **What it is** | A Rocq specification of whole Ethernet II frames carrying ARP, or UDP over IPv4, padding and frame check sequence (FCS) included. With it, bedrock2 code for three checksum functions, compiled to RV32IM |
| **What is proved** | Encoding and parsing are inverse of each other, layer by layer and for the whole frame. The CRC-32 is the IEEE 802.3 polynomial remainder. The three functions return the specified value, down to the RV32IM instructions |
| **What is assumed** | For the machine code: the code is loaded and executable, the areas are disjoint, the stack is large enough, and the machine follows the riscv-coq semantics |
| **Axioms** | None for the specification and for the proofs of the bedrock2 source. At most functional and propositional extensionality for the theorems on the RV32IM code and their witnesses |
| **What is missing** | Code for the encoders and parsers, a driver, and any link with a real processor |

## How it works

<p align="center">
  <img alt="How aizelin-net works: fields are encoded to a whole Ethernet II frame and parsed back, proved in both directions; error bursts, a wrong IPv4 header byte and a wrong non-zero UDP checksum are refused; crc32, inet_sum and ip_ok are proved down to RV32IM code, under stated assumptions" src="docs/img/how-it-works.en.svg" width="640">
</p>

A frame is a list of bytes, from the destination address to the FCS; the preamble is not included. The parser returns the padding bytes it received, so that no byte of the frame is lost.

## What is proved

### Frames

| Theorem | Statement |
|---|---|
| `dec_enc_frame` | parsing the encoding of a well-formed frame gives back that frame |
| `enc_dec_frame` | if the parser accepts some bytes, the frame it returns is well formed and its encoding is exactly those bytes |
| `dec_enc_eth`, `dec_enc_arp`, `dec_enc_ip`, `dec_enc_udp`, and the four `enc_dec_…` | the same two directions for each layer |
| `burst_refused` | in an accepted frame, a non-zero error contained in 32 consecutive bits, FCS included, makes the parser refuse the frame |
| `ip_byte_error_refused` | an IPv4 header with one wrong byte is refused |
| `ip_wrong_field_refused` | an IPv4 header whose checksum field is not the computed value is refused |
| `udp_emitted_verifies` | a UDP checksum emitted by the encoder passes the RFC 768 receiver check, pseudo-header included |
| `udp_bad_sum_refused` | a UDP segment with an incorrect non-zero checksum is refused |
| `udp_byte_error_refused` | in an accepted segment sent with a checksum, one changed byte is refused, as long as the received checksum field is not zero |

### CRC-32 and Internet checksum

| Theorem | Statement |
|---|---|
| `crc32_poly` | the bit-by-bit computation satisfies the definition by polynomial remainder (IEEE 802.3) |
| `crc_spec_unique` | that definition determines a single value |
| `crc32_tab_correct` | the computation with a 256-entry table gives the same result |
| `burst_detected`, `single_bit_detected` | the FCS check refuses every error burst of at most 32 bits, in a frame of the same length; one flipped bit is a special case |
| `byte_error_detected` | in bytes accepted by the RFC 1071 receiver check, changing a single byte makes that check fail |

The 32-bit bound is exact: `spec/Test.v` shows a 33-bit pattern that is not detected. The same file computes the check value CRC-32("123456789") = 0xCBF43926, parses and re-emits one UDP frame and one ARP frame, and checks that faulty frames are refused.

### Code in bedrock2 and RV32IM

The RV32IM theorems are about the binary produced by bedrock2's verified compiler, on the machine of riscv-coq.

| Function | What it returns | Source theorem | RV32IM theorem |
|---|---|---|---|
| `crc32(p, n)` | the CRC-32 of the `n` bytes at `p` | `crc32_ok` | `crc32_binary` |
| `inet_sum(p, n)` | the Internet checksum of the `n` bytes at `p`, for `n` ≤ 131074 | `inet_sum_ok` | `inet_sum_binary` |
| `ip_ok(p)` | 1 if the 20 bytes at `p` pass the RFC 1071 check, 0 otherwise | `ip_ok_ok` | `ip_ok_binary` |

- `crc32` is a separate binary: 224 bytes, 13 stack words. `inet_sum` and `ip_ok` share one: 332 bytes, 16 stack words.
- Each RV32IM theorem says that the call returns to its caller after finitely many steps, with the result in `a0`; memory outside the stack and the input/output log are unchanged; only caller-saved registers are modified. The final state allows another call (`recall_loaded`, `recall_net_loaded`).
- The hypotheses can be met: `proofs/Crc32E2EWitness.v` and `proofs/ChecksumWitness.v` build concrete initial states, apply the theorems to them and also run the binary by computation, two calls in a row included. With non-executable code, the first step fails.
- Broken versions of the source are refused by the source proofs: seven for the checksum (`scripts/mutants.sh`), thirteen for the CRC-32 (`scripts/mutants-crc.sh`).

Details, conventions and exact bounds: [docs/cadrage.en.md](docs/cadrage.en.md).

## What is assumed

The theorems on frames have only the premises they state: well-formed fields for encoding, a frame of the same length for error detection. The theorems on the RV32IM code also assume, without proving it:

- the code is in memory, executable, at an address that is a multiple of 4, with `pc` at the function entry and `nextPc` = `pc` + 4;
- the return address is a multiple of 4, registers `x1` to `x31` are defined and the leakage trace is present in the initial state;
- the stack has at least the size given above, a size that is a multiple of 4, and `sp` is at its top;
- the buffer, the code and the stack are disjoint.

What must be trusted: the Rocq kernel, the riscv-coq semantics (flat memory, no privilege levels or interrupts in these statements), the statements themselves, and the two extensionality axioms.

## What is not proved

- **No code for the encoders and parsers**: they run only inside Rocq. Writing and checking the FCS do not exist as code either.
- **No link with a processor or a kernel**: loading the code, the caller's instructions and the real hardware are not covered.
- **`ip_ok` checks the checksum only**, not the version, header length or total length. It is only valid for a header without options (`IHL` = 5). It also accepts the field 0xFFFF when the computed value is 0, which the specified parser refuses (`ip_strict_vs_rfc`).
- **A zero UDP checksum means "no checksum"** (allowed by RFC 768): modified data is then accepted if the FCS is recomputed. `spec/Test.v` shows such a frame.
- **A CRC or a checksum gives no protection against an attacker.** Errors wider than 32 bits, or that change the frame length, are not addressed.
- **Not handled**: VLAN, 802.3 length-field frames, jumbo frames, IPv4 options and fragments, IPv6, ICMP, TCP, ARP table, routing, address filtering, PHY, DMA, interrupts.
- **No timing claim**: neither speed nor constant time.

## Build

Specification, with Rocq 9.2, its standard library, `python3` and `bash`, on Linux or WSL:

```sh
git clone https://github.com/aizelin/aizelin-net.git
cd aizelin-net
bash scripts/build.sh
```

The script fails on an admitted proof, an axiom or a missing announced theorem.

Code and binary, with `rsync`, `flock` and a built [bedrock2](https://github.com/mit-plv/bedrock2), compiler included:

```sh
DEPS=<built bedrock2> bash scripts/build-impl.sh
DEPS=<built bedrock2> bash scripts/mutants.sh
DEPS=<built bedrock2> bash scripts/mutants-crc.sh
```

Tested revision: bedrock2 `f3d6551`, with the bedrock2 patches 0001 to 0009 and the riscv-coq patches of [aizelin](https://github.com/aizelin/aizelin/tree/main/patches). An unpatched bedrock2 has not been tried.

| Path | Content |
|---|---|
| `spec/Bytes.v`, `Crc32.v`, `Checksum.v` | bytes and bits, CRC-32, Internet checksum |
| `spec/Frames.v`, `Stack.v` | UDP, IPv4, ARP and Ethernet II layers, then the whole frame |
| `spec/Test.v` | computed examples, faulty frames, limits |
| `src/` | bedrock2 code: `ChecksumCode.v`, `Crc32Code.v` |
| `proofs/` | source proofs, RV32IM theorems, witnesses |
| `scripts/` | builds, source and axiom checks, broken versions |

## Contributing, citing

A forgotten hypothesis, or a sentence stronger than the proof? Open an [issue](https://github.com/aizelin/aizelin-net/issues/new/choose), in English or French. To cite this work, use [CITATION.cff](CITATION.cff).

## Related projects

Part of [Aizelin](https://github.com/aizelin/aizelin), a formally verified RISC-V computer. The code relies on [bedrock2](https://github.com/mit-plv/bedrock2) and [riscv-coq](https://github.com/mit-plv/riscv-coq).

## License

[Apache License 2.0](LICENSE): free use, commercial included; patent grant included. See [NOTICE](NOTICE).
