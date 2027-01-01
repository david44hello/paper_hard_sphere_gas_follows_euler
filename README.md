# The Boltzmann–Euler Limit in Hilbert's (1900) Sixth Problem Holds Until the First Shock for Planar Hard-Sphere Gases, However Far From Local Equilibrium They Start

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2027-01-01)  
**Permanent record:** https://mathpreprints.org/ZCDNX.RMSDN  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25783826  
**Hexagon Math:** https://hexagonmath.org/2701.00068

## Abstract

A gas with a small mean free path ε should obey the Euler equations until the first shock. To derive this from the Boltzmann equation is a part of Hilbert's sixth problem, and for smooth flows it was known for gases that start close to local equilibrium. We prove it for hard spheres whose state depends on one space variable, and for flows along this variable, of any amplitude and without vacuum. An initial state that does not depend on ε and is in equilibrium outside of a bounded interval may be far from local equilibrium inside, for example two streams that run through each other. After a time that tends to zero with ε the gas follows the flow with its initial density, velocity and temperature, uniformly in space if the whole distribution is smooth, and in relative entropy if only these three functions are smooth. If the initial state changes with ε, it is enough that its entropy relative to the flow is small, and we find the exact order of the error. We also treat Riemann problems without shocks or vacuum, and show that for large times a rarefaction wave absorbs every disturbance of finite relative entropy, however large. We assume no bound for the solution, only that the data are bounded and decay fast enough for large velocities.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/tree/main/lean (checked with Lean 4, lake comparator, and nanoda 0.4.32).

Theorem numbers as in version 3 of the paper. The Lean files were made for version 2, and their names keep the numbers of version 2.

The formalization is partial. Its 16 compared declarations in `GasFollowsEuler.Results` are proved with no external results assumed, no custom Lean axioms, and no paper-specific steps assumed. They prove Theorem 1.1 (`theorem_1_1`), Theorem 1.4 (`theorem_1_2`) and the sentence after it on the mean distance (`theorem_1_2_mean`), Theorem 3.3 (`theorem_1_10`) and the remark after it on the norm (`theorem_1_10_norm`), Theorem 9.1 (`theorem_1_11_waves` and `theorem_1_11_flow`), Corollary 9.2 (`corollary_11_2_waves` and `corollary_11_2_flow`), Theorem 9.3 (`theorem_1_3`), and Corollary 9.4 (`corollary_11_2_mirror`). The other five declarations (`theorem_1_4`, `proposition_5_5`, `corollary_1_5`, `corollary_1_6`, and `corollary_1_6_slow`) prove results of version 2 that version 3 no longer states separately.

Not formalized: Theorem 1.2, Theorem 1.3 (new in version 3; the declaration `theorem_1_3` is Theorem 9.3), Theorems 3.1 and 3.2, and Theorem 10.1. Version 3 proves some of the results above in a new way, and these new proofs are not in Lean. Some supporting statements have a narrower form in Lean, which is enough for the Lean proofs (see `lean/WHAT_TO_READ.md`). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the full map.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_sphere_gas_follows_euler/

## Contents

- `paper/hard_sphere_gas_follows_euler_v3.pdf`: the paper (v3, 85 pages).
- `paper/hard_sphere_gas_follows_euler_v3.tex`: its LaTeX source.
- `paper/fig_data.pdf, paper/fig_rate.pdf, paper/fig_waves.pdf, paper/fig_drop.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 09:26:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982286** (`2026-12-30 09:33:41 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 15:10:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982320** (`2026-12-30 15:19:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2027-01-01 20:20:09 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982663** (`2027-01-01 20:27:38 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (254 files: lean/) | RFC 3161 (DigiCert): `2026-12-30 18:40:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982340** (`2026-12-30 18:55:17 UTC`)
- **`lean_v2_2`** — [`timestamps/lean_v2_2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/lean_v2_2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2_2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/lean_v2_2/SHA256SUMS.txt) (254 files: lean/) | RFC 3161 (DigiCert): `2026-12-30 20:25:24 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982355** (`2026-12-30 20:50:17 UTC`)
- **`lean_v2_3`** — [`timestamps/lean_v2_3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/lean_v2_3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2_3/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/lean_v2_3/SHA256SUMS.txt) (318 files: lean/) | RFC 3161 (DigiCert): `2026-12-30 22:24:44 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982367** (`2026-12-30 22:29:46 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
