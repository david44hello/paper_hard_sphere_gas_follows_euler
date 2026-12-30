# A Planar Hard-Sphere Boltzmann Gas Follows Euler's Equations Until the First Shock, However Far From Local Equilibrium It Starts

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-30)  
**Permanent record:** https://mathpreprints.org/ZCDNX.RMSDN  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25783827  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25783826

## Abstract

If the mean free path ε of a gas is small, the equations of Euler should describe it. For the Boltzmann equation and smooth flows this is known for data that are close to a local Maxwellian. What if the gas starts far from local equilibrium? We consider hard spheres, with one space and three velocity variables, and flows of any size, without vacuum and before their first shock. Let the datum be smooth in space, but possibly far from every Maxwellian at each point of a bounded interval outside of which the gas is in equilibrium. We prove that after a time of the order ε|log ε| the gas follows the flow that starts with the density, velocity and temperature of the datum, uniformly in space and in a weighted supremum norm in the velocity. Nothing has to be small except ε. Data that are rough in space are allowed too, if they are close to the flow in the following sense: if the entropy of the datum relative to the flow is at most hε, where h need not be small, for example if on a length ε there is no gas or a very dense one, then for small ε the solution stays bounded up to any given time before the first shock, and its relative entropy is at most Cε. For isentropic flows that expand, these two bounds hold for all times. And a rarefaction wave of any strength without vacuum survives every disturbance of a given size if the wave is old enough: the solution converges to the wave, uniformly in space. To our knowledge these are the first results of this kind for the Boltzmann equation and large disturbances. The data need velocity decay of an order larger than six. The proof uses an exact identity for the entropy relative to the flow, with the temperature of the flow as a weight and in the mass coordinate of the gas. For expanding flows its macroscopic part has a sign for all states of the gas. The first correction of Chapman and Enskog cancels the entropy that the flow itself produces. The distance to equilibrium is bounded by the entropy production without a pointwise lower bound.

## Contents

- `paper/hard_sphere_gas_follows_euler_v1.pdf`: the paper (v1, 39 pages).
- `paper/hard_sphere_gas_follows_euler_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-30 09:26:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982286** (`2026-12-30 09:33:41 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
