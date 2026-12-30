<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The main results of Part I of the paper are proved, Theorems 1.1 to 1.4 and Corollaries 1.5 and 1.6. Some supporting statements have a narrower form in Lean, which is enough for these proofs: Lemmas 2.2, 2.3, 2.4, 3.2 and 4.1 and Propositions 2.6, 4.3 (i) and 4.4. Lemma 5.9 (ii) is not in the library. The [guide](WHAT_TO_READ.md) gives the details. No result of others is assumed, and there are no custom Lean axioms. The results of Part II are not in Lean: Theorems 1.7 to 1.11, Corollary 11.2 and Theorem 12.1.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The proof library builds and its terms pass Lean's kernel. | Passed |
| nanoda | An independent checker verified the exported proofs of the nine compared theorems. | Passed |
| Comparator | All nine compared theorems match the stated Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_sphere_gas_follows_euler/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 2 of the paper.

# A Planar Hard-Sphere Boltzmann Gas Follows Euler's Equations Until the First Shock, However Far From Local Equilibrium It Starts

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hard_sphere_gas_follows_euler).

This proof uses the enclosed definitions and lemmas from our companion paper [*Hard-sphere Boltzmann gases varying in one direction relax exponentially fast, however far from equilibrium they start*](https://doi.org/10.5281/zenodo.25767900). The verification described here covers the results listed below.

## What is proved

The gas consists of hard spheres. Its state depends on one space variable x ∈ ℝ, on the time and on the velocity v ∈ ℝ³. The norm ‖g‖ₚ is the essential supremum of (1 + |v|²)^(p/2) |g|, always with p > 6, and H(f | g) is the relative entropy. A solution is nonnegative and measurable, bounded in this norm on bounded time intervals, and along almost every free path it is the integral of its derivative. Equality of solutions is equality almost everywhere. All data are measurable and nonnegative.

The nine declarations below have the prefix `GasFollowsEuler.Results`. The independent [statement file](RegistryChallenge.lean) has nine open proof bodies, and the six short files in [RegistryChallenge](RegistryChallenge) repeat the definitions that it needs. None of them imports the proof library. The [solution](RegistrySolution.lean) imports their proofs.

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

## What is not in Lean

Part II of the paper, "Small entropy is enough", was added in version 2. This library does not contain its results:

- Theorem 1.7: the entropy relative to a smooth flow for all data with finite norm and finite entropy, and its exact order,
- Theorem 1.8: flows with contact discontinuities,
- Theorem 1.9: Riemann problems without shocks for all times,
- Theorem 1.10: rarefaction waves of every age,
- Theorem 1.11: the limit for all times to rarefaction waves and expanding flows,
- Corollary 11.2: Theorem 1.10 and the part of Theorem 1.11 on waves for a gas above a mirror, and the convergence in the norm for all solutions near an expanding flow,
- Theorem 12.1: more on Riemann problems, with the place of the contact discontinuity.

## Mathematical inputs

There are none besides Lean's three standard axioms and Mathlib. Part I of the paper cites results from the literature. They are proved here as well:

- Carleman's representation of the gain term, in the form of [Zhu](https://arxiv.org/abs/2612.02164), and Zhu's bound for the gain term in the weighted norm, which has a factor below one in front of the collision frequency, up to a remainder ([CitedCarleman](GasFollowsEuler/Steps/CitedCarleman.lean), [CitedGainLoss](GasFollowsEuler/Steps/CitedGainLoss.lean)),
- the gain term gains one derivative in L², for g ≥ 0 with ∫ (1 + |v|)⁴ g² dv < ∞, from Bouchut and Desvillettes ([CitedRegularity](GasFollowsEuler/Steps/CitedRegularity.lean)),
- measurable collision invariants are the classical ones ([CitedMaxwellians](GasFollowsEuler/Steps/CitedMaxwellians.lean)),
- velocity averaging for free transport ([CitedAveraging](GasFollowsEuler/Steps/CitedAveraging.lean)),
- for gases that do not depend on x, with density and temperature one and mean velocity zero, the two theorems of the companion paper that Theorem 1.1 uses: a bound for all times ([HomFree](GasFollowsEuler/Steps/HomFree.lean)) and stability of Maxwellians ([HomNear](GasFollowsEuler/Steps/HomNear.lean)),
- classical solutions for all times of the two Riemann invariants of an expanding flow ([DiagonalPast](GasFollowsEuler/Steps/DiagonalPast.lean)).

Some proofs differ from the printed ones, and some supporting lemmas are proved in a weaker form that is enough for the proofs. The [proof guide](WHAT_TO_READ.md) says where. The [claim map](CLAIM_MAP.tsv) lists the compared statements and the supporting ones.

[Examples](GasFollowsEuler/Steps/Examples.lean) contains concrete objects that satisfy the hypotheses: a wave between two different states, a disturbance with a vacuum, a flow that is not constant, the datum of an expanding flow, and a gas of two streams.

The compared theorems make no claim about states that depend on more than one space variable, flows with vacuum, times after the first shock, strong waves that are young, or rates in the supremum norm. The constants are not explicit.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash and Python 3. Use a Linux environment that supports Lake's comparator sandbox. In this directory run

```sh
bash scripts/check.sh
```

The script checks the source hashes, builds the proof library with the pinned toolchain and Mathlib, prints the nine theorem types and their axiom dependencies, and runs Lake Comparator. On success it ends with `PASS: nine proofs match the nine Lean statements.` The expected placeholder warnings concern only the nine comparison statements.

Copyright (C) Dave Goel 2026–now. All rights reserved.
