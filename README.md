# A Planar Hard-Sphere Boltzmann Gas Follows Euler's Equations Until the First Shock, However Far From Local Equilibrium It Starts

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/ZCDNX.RMSDN  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25790940  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25783826

## Abstract

If the mean free path ε of a gas is small, the equations of Euler should describe it until a shock appears. This is a part of Hilbert's sixth problem. For the Boltzmann equation and smooth flows it is known for data that are close to a local Maxwellian. How much must one know about the gas at the beginning? We consider hard spheres, with one space and three velocity variables, and flows of any size with velocities in the direction of the space variable that are smooth on [0, T], without vacuum and constant far away. We give two answers. First, the gas may start far from local equilibrium. Let the datum be smooth in space, but possibly far from every Maxwellian at each point of a bounded interval outside of which the gas is in equilibrium. Then after a time of the order ε|log ε| the gas follows the flow that starts with the density, velocity and temperature of the datum, uniformly in space and in a weighted supremum norm in the velocity. Nothing has to be small except ε. Second, for rough data small entropy is enough. The entropy of the gas relative to the flow is on [0, T] at most C(H₀ + ε²), where H₀ is its value at the time zero and C depends only on the flow. The method of relative entropy would give such a bound if one could control the heat flux. To our knowledge this needed until now an assumption on the solution or stronger ones on the data. Here the data may contain dense drops, holes and beams of fast particles. The order is exact: on [0, T] no solution stays closer than c(H₀ + ε²) to a nonconstant flow, if ε is small. With a weaker rate the flow may have contact discontinuities of any strength, and the limit holds for all Riemann problems with velocities in this direction and without shocks and vacuum, on bounded time intervals. A rarefaction wave of any strength without vacuum, even one that starts from a jump, absorbs every disturbance with finite norm and entropy, however large: for fixed ε the solution converges to the wave for large times, uniformly in space. All data are bounded with velocity decay of an order larger than six, and in the second answer this need not be uniform in ε. The proof uses an exact identity for the entropy relative to the flow, with the temperature of the flow as a weight and in the mass coordinate of the gas. For every velocity distribution, however dense, hot or cold, the entropy production and the frequency of the collisions control the flux of entropy. And dense gas has few collisions, because it flies apart.

## Contents

- `paper/hard_sphere_gas_follows_euler_v2.pdf`: the paper (v2, 87 pages).
- `paper/hard_sphere_gas_follows_euler_v2.tex`: its LaTeX source.
- `lean/`: placeholder folder (will hold the Lean proof of this paper when available).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 09:26:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982286** (`2026-12-30 09:33:41 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 15:10:10 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982320** (`2026-12-30 15:19:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
