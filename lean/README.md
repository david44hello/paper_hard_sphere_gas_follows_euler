<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The files cover a part of version 2 of the paper, and all numbers on this page are those of version 2 unless the text says otherwise. The main results of Part I of version 2 are proved, Theorems 1.1 to 1.4 and Corollaries 1.5 and 1.6, and from Part II Theorems 1.10 and 1.11 and Corollary 11.2. Theorem 1.3 of version 3 is a new theorem and is not in Lean. Some supporting statements have a narrower form in Lean, which is enough for these proofs: Lemmas 2.2, 2.3, 2.4, 3.2, 4.1 and 10.1 (i) and Propositions 2.6, 4.3 (i) and 4.4. Lemma 5.9 (ii) is not in the library. The [guide](WHAT_TO_READ.md) gives the details. No result of others is assumed, and there are no custom Lean axioms. Theorems 1.7, 1.8, 1.9 and 12.1 are not in Lean.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The proof library builds and its terms pass Lean's kernel. | Passed |
| nanoda | An independent checker verified the exported proofs of the sixteen compared theorems. | Passed |
| Comparator | All sixteen compared theorems match the stated Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_sphere_gas_follows_euler/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

Version 3 renumbers several results, adds Theorem 1.3 and gives new proofs of some results. The Lean statements and proofs are unchanged. The declaration names retain the numbering of version 2. The [reading guide](WHAT_TO_READ.md) explains where the Lean proofs differ from the printed proofs of version 2.

| Lean declaration | Version 2 | Version 3 |
|---|---|---|
| `theorem_1_1` | Theorem 1.1 | Theorem 1.1 |
| `theorem_1_2` | Theorem 1.2 | Theorem 1.4 |
| `theorem_1_2_mean` | the sentence after Theorem 1.2 | the sentence after Theorem 1.4 |
| `theorem_1_3` | Theorem 1.3 | Theorem 9.3 |
| `theorem_1_4`, `proposition_5_5`, `corollary_1_5` | Theorem 1.4, Proposition 5.5, Corollary 1.5 | not stated separately |
| `corollary_1_6`, `corollary_1_6_slow` | Corollary 1.6 | not stated separately |
| `theorem_1_10` | Theorem 1.10 | Theorem 3.3 |
| `theorem_1_10_norm` | the remark after Theorem 1.10 | the remark after Theorem 3.3 |
| `theorem_1_11_waves`, `theorem_1_11_flow` | Theorem 1.11 | Theorem 9.1 |
| `corollary_11_2_mirror` | Corollary 11.2 (i) | Corollary 9.4 |
| `corollary_11_2_waves`, `corollary_11_2_flow` | Corollary 11.2 (ii) | Corollary 9.2 |

The formalization omits Theorems 1.2, 1.3, 3.1, 3.2 and 10.1 of version 3. The declaration `theorem_1_3` corresponds to Theorem 9.3 of version 3. The bound on mean distance in `proposition_5_5` requires a sufficiently old wave. It does not establish estimate (3.4) of version 3 for waves of every age.

# The Boltzmann–Euler Limit in Hilbert's (1900) Sixth Problem Holds Until the First Shock for Planar Hard-Sphere Gases, However Far From Local Equilibrium They Start

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler).

This proof uses the enclosed definitions and lemmas from our companion paper [*Hard-sphere Boltzmann gases varying in one direction relax exponentially fast, however far from equilibrium they start*](https://doi.org/10.5281/zenodo.25767900). The verification described here covers the results listed below.

## What is proved

The gas consists of hard spheres. Its state depends on one space variable x ∈ ℝ, on the time and on the velocity v ∈ ℝ³. The norm ‖g‖ₚ is the essential supremum of (1 + |v|²)^(p/2) |g|, always with p > 6, and H(f | g) is the relative entropy. A solution is nonnegative and measurable, bounded in this norm on bounded time intervals, and along almost every free path it is the integral of its derivative. Equality of solutions is equality almost everywhere. All data are measurable and nonnegative.

The sixteen declarations below have the prefix `GasFollowsEuler.Results`. The independent [statement file](RegistryChallenge.lean) has sixteen open proof bodies, and the seven short files in [RegistryChallenge](RegistryChallenge) repeat the definitions that it needs. None of them imports the proof library. The [solution](RegistrySolution.lean) imports their proofs.

| Printed result | Lean declaration | Conclusion |
|---|---|---|
| Theorem 1.1 | `theorem_1_1` | Let the datum F be smooth in x, possibly far from every Maxwellian at each point of a bounded interval, and an equilibrium on each side of it. Let a smooth flow on [0, T] start with the density, velocity and temperature of F. For small ε the equation has exactly one solution on [0, T]. Its distance to the initial layer plus the flow tends to zero, uniformly in t and x. After a time Λ ε \|log ε\| its entropy relative to the flow is at most C ε^(1+a) with a > 0, and it tends to the flow in ‖·‖ₚ. The homogeneous solutions φ in the layer are constructed too, and they are unique. |
| Theorem 1.2 | `theorem_1_2` | Let the datum be rough, bounded by P in ‖·‖ₚ, with entropy at most h ε relative to a smooth flow, for any numbers P, h > 0. For small ε there is exactly one solution on [0, T]. Its norm is at most C and its relative entropy at most C ε. Outside of a set of times with measure at most C′ ε it is within κ of the flow, uniformly in x, for each κ > 0. C′ depends on κ. |
| The sentence after Theorem 1.2 | `theorem_1_2_mean` | In Theorem 1.2, over a bounded interval of x, the integral of the distance to the flow is at most C ε^(1/2) at every time in [0, T], for small ε. |
| Theorem 1.3 | `theorem_1_3` | For each expanding datum there is a flow that is smooth for all times, and it is unique. For small ε there is exactly one solution for t ≥ 0. Its norm is at most C and its relative entropy at most C ε at all times, and it converges to the flow for t → ∞. The same is true for data far from local equilibrium, but there the entropy bound holds only after the time Λ ε \|log ε\|. |
| Theorem 1.4 | `theorem_1_4` | A rarefaction wave of any strength without vacuum survives each disturbance with ‖f₀‖ₚ ≤ P and relative entropy at most h, if the wave is old enough. There is exactly one solution for all later times, it is bounded, and it converges to the wave uniformly in x. The age and the bound depend only on p, P, h and a box of states that contains the wave. |
| Proposition 5.5 | `proposition_5_5` | In Theorem 1.4, where the wave may have to be older, the entropy relative to the centered wave stays below C (h + 1). For K ≥ 1 the mean distance to the wave over \|x\| ≤ K t is at most C ((h + 1) K t)^(1/2). |
| Corollary 1.5 | `corollary_1_5` | A weak wave need not be old. It may start from a jump. |
| Corollary 1.6 | `corollary_1_6` | Theorem 1.4 for a gas that flows away from a mirror, 0 < u₊ < 3 c₊. |
| Corollary 1.6 | `corollary_1_6_slow` | Corollary 1.5 above the mirror, if the gas far away flows slowly. |
| Theorem 1.10 | `theorem_1_10` | A rarefaction wave of any strength without vacuum and of any age t₀ ≥ 0, also the jump itself, absorbs every disturbance with finite norm ‖·‖ₚ and finite relative entropy H₀. There is exactly one solution for all later times, it is bounded in ‖·‖ₚ, and it converges to the wave uniformly in x. Its entropy relative to the wave is at most C (H₀ + 1), and C depends only on a box of states that contains the wave. |
| The remark after Theorem 1.10 | `theorem_1_10_norm` | The bound for the norm depends only on p, the box and bounds for the norm and the entropy of the datum, not on the age. |
| Theorem 1.11 | `theorem_1_11_waves` | Let a wave start from a jump, and let 0 < ε ≤ 1. For every datum with finite norm and finite relative entropy H₀ there is exactly one solution for t ≥ 0, and its entropy relative to the wave is at most C (H₀ + ε) at all times. |
| Theorem 1.11 | `theorem_1_11_flow` | The same for an expanding flow. |
| Corollary 11.2 (i) | `corollary_11_2_mirror` | Theorem 1.10, and Theorem 1.11 for waves, for a gas that flows away from a mirror, 0 < u₊ < 3 c₊. |
| Corollary 11.2 (ii) | `corollary_11_2_waves` | Every solution in Theorem 1.11 is bounded in ‖·‖ₚ for all times and converges to the wave, uniformly in x. |
| Corollary 11.2 (ii) | `corollary_11_2_flow` | The same for an expanding flow. |

## What is not in Lean

Part II of the paper, "Small entropy is enough", was added in version 2. This library does not contain four of its results:

- Theorem 1.7: the entropy relative to a smooth flow for all data with finite norm and finite entropy, and its exact order,
- Theorem 1.8: flows with contact discontinuities,
- Theorem 1.9: Riemann problems without shocks for all times,
- Theorem 12.1: more on Riemann problems, with the place of the contact discontinuity.

## Mathematical inputs

There are none besides Lean's three standard axioms and Mathlib. The paper cites results from the literature. They are proved here as well:

- Carleman's representation of the gain term, in the form of [Zhu](https://arxiv.org/abs/2612.02164), and Zhu's bound for the gain term in the weighted norm, which has a factor below one in front of the collision frequency, up to a remainder ([CitedCarleman](GasFollowsEuler/Steps/CitedCarleman.lean), [CitedGainLoss](GasFollowsEuler/Steps/CitedGainLoss.lean)),
- the gain term gains one derivative in L², for g ≥ 0 with ∫ (1 + |v|)⁴ g² dv < ∞, from Bouchut and Desvillettes ([CitedRegularity](GasFollowsEuler/Steps/CitedRegularity.lean)),
- measurable collision invariants are the classical ones ([CitedMaxwellians](GasFollowsEuler/Steps/CitedMaxwellians.lean)),
- velocity averaging for free transport ([CitedAveraging](GasFollowsEuler/Steps/CitedAveraging.lean)),
- for gases that do not depend on x, with density and temperature one and mean velocity zero, the two theorems of the companion paper that Theorem 1.1 uses: a bound for all times ([HomFree](GasFollowsEuler/Steps/HomFree.lean)) and stability of Maxwellians ([HomNear](GasFollowsEuler/Steps/HomNear.lean)),
- classical solutions for all times of the two Riemann invariants of an expanding flow ([DiagonalPast](GasFollowsEuler/Steps/DiagonalPast.lean)).

Some proofs differ from the printed ones, and some supporting lemmas are proved in a weaker form that is enough for the proofs. The [proof guide](WHAT_TO_READ.md) says where. The [claim map](CLAIM_MAP.tsv) lists the compared statements and the supporting ones.

[Examples](GasFollowsEuler/Steps/Examples.lean) contains concrete objects that satisfy the hypotheses: a wave between two different states, a disturbance with a vacuum, a flow that is not constant, the datum of an expanding flow, and a gas of two streams.

The compared theorems make no claim about states that depend on more than one space variable, flows with vacuum, times after the first shock, or rates in the supremum norm. The constants are not explicit.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash and Python 3. Use a Linux environment that supports Lake's comparator sandbox. In this directory run

```sh
bash scripts/check.sh
```

The script checks the source hashes, builds the proof library with the pinned toolchain and Mathlib, prints the sixteen theorem types and their axiom dependencies, and runs Lake Comparator. On success it ends with `PASS: sixteen proofs match the sixteen Lean statements.` The expected placeholder warnings concern only the sixteen comparison statements.

Copyright (C) Dave Goel 2026–now. All rights reserved.
