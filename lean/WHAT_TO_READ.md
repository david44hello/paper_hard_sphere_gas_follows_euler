# Guide to the proof

Theorem numbers as in version 2 of the [paper](https://doi.org/10.5281/zenodo.25790940). The library contains Part I. The results of Part II are not in Lean: Theorems 1.7 to 1.11, Corollary 11.2 and Theorem 12.1. Names are relative to the namespace `GasFollowsEuler`. File names without a path are in the folder `GasFollowsEuler/Steps`. The [claim map](CLAIM_MAP.tsv) lists the single entry points.

## Start with the statements

[Theorems](GasFollowsEuler/Theorems.lean) has one theorem for each main result of Part I. They have no hypotheses besides the ones in the paper. The notions behind them are in five files:

- [BoltzmannRelaxation/Defs](BoltzmannRelaxation/Defs.lean): velocities `Vec3`, the hard-sphere operator `Q` with the uniform probability measure on the sphere, the Maxwellians, and the weight `ang v` = (1 + |v|²)^(1/2). These are the definitions of the companion paper.
- [Defs](GasFollowsEuler/Defs.lean): the norm `phaseNorm`, the relative entropy `relEnt`, solutions `IsSolution`, states of the gas, waves without vacuum `RarefactionConnected`, and the centered wave `waveGas`.
- [Flows](GasFollowsEuler/Flows.lean): smooth flows `IsSmoothFlow`, the data of expanding flows `IsExpandingDatum`, homogeneous solutions `IsHomSolution`, and data far from local equilibrium `IsFarDatum`.
- [Weak](GasFollowsEuler/Steps/Weak.lean) and [Mirror](GasFollowsEuler/Steps/Mirror.lean): the strength of a wave and the jump for Corollary 1.5, and the gas above a mirror for Corollary 1.6.

Some points for the comparison with the paper:

- The norm and the relative entropy have values in [0, ∞]. An infinite value is never replaced by zero. The integrand of the relative entropy is not negative.
- `IsSolution ε p t₀ I f f₀` asks that Q(f, f) is integrable along almost every free path on each interval [t₀, t], and that f is the integral. This is the same as absolute continuity together with the equation almost everywhere. The exceptional set of paths does not depend on the time.
- A smooth flow satisfies the three conservation laws at every point of [0, T] × ℝ, with one-sided derivatives at the ends of the time interval.
- In `IsFarDatum` the map x ↦ F(x, ·) has derivatives of every order in the norm ‖·‖ₚ. The functions `D n` are these derivatives.
- `RarefactionConnected L R` says that both states have the same entropy and that the speed of sound of the state in the middle is positive and at most the ones of L and R. So the wave of each family may be trivial. The box in Theorem 1.4 contains L, R and the state in the middle.
- Above the mirror the solutions are defined in [Mirror](GasFollowsEuler/Steps/Mirror.lean) on the half space x > 0. A path that meets the wall continues with the reflected velocity.

[Examples](GasFollowsEuler/Steps/Examples.lean) shows with concrete objects that the hypotheses can be satisfied.

## How the proof goes

1. **The reference.** A structure `IsRef` holds the bounds of Lemma 2.2 for a flow in the mass coordinate. The slope of the velocity may have both signs, so the same estimates serve rarefaction waves, smooth flows and expanding flows. [WaveRef](GasFollowsEuler/Steps/WaveRef.lean), [FlowRef](GasFollowsEuler/Steps/FlowRef.lean) and [ExpandingRef](GasFollowsEuler/Steps/ExpandingRef.lean) construct the three references.
2. **The entropy.** [MassCoord](GasFollowsEuler/Steps/MassCoord.lean) constructs the mass coordinate of a gas that is only a measurable solution. [EntropyCutoff](GasFollowsEuler/Steps/EntropyCutoff.lean) proves the balance of Lemma 2.3. [Pressure](GasFollowsEuler/Steps/Pressure.lean) shows that its macroscopic part has a sign. [Square](GasFollowsEuler/Steps/Square.lean), [CorrCancel](GasFollowsEuler/Steps/CorrCancel.lean) and the files with names that begin with `Err` treat the first correction and all errors. [EntropyBalance](GasFollowsEuler/Steps/EntropyBalance.lean) and [EntropyBound](GasFollowsEuler/Steps/EntropyBound.lean) give Proposition 2.6.
3. **Entropy production.** [Tail](GasFollowsEuler/Steps/Tail.lean), [LinInverse](GasFollowsEuler/Steps/LinInverse.lean), [Close](GasFollowsEuler/Steps/Close.lean), [Hellinger](GasFollowsEuler/Steps/Hellinger.lean) and [ProdBounds](GasFollowsEuler/Steps/ProdBounds.lean) contain Section 3.
4. **The norm.** [GasInterval](GasFollowsEuler/Steps/GasInterval.lean), [Strip](GasFollowsEuler/Steps/Strip.lean), [Flux](GasFollowsEuler/Steps/Flux.lean) and [Loss](GasFollowsEuler/Steps/Loss.lean) lead to Proposition 4.3 in [NormBound](GasFollowsEuler/Steps/NormBound.lean).
5. **All times.** [LocalExistence](GasFollowsEuler/Steps/LocalExistence.lean), [Restart](GasFollowsEuler/Steps/Restart.lean), [Uniqueness](GasFollowsEuler/Steps/Uniqueness.lean) and [Global](GasFollowsEuler/Steps/Global.lean) give existence and the uniform bound. [Means](GasFollowsEuler/Steps/Means.lean), [Converge](GasFollowsEuler/Steps/Converge.lean) and [Space](GasFollowsEuler/Steps/Space.lean) give the convergence, and [Main](GasFollowsEuler/Steps/Main.lean) combines them to Theorem 1.4.
6. **Smooth flows.** [GoodTimes](GasFollowsEuler/Steps/GoodTimes.lean), [ScaledFlow](GasFollowsEuler/Steps/ScaledFlow.lean) and [SmoothFlow](GasFollowsEuler/Steps/SmoothFlow.lean) prove Theorem 1.2. [ExpandingFlow](GasFollowsEuler/Steps/ExpandingFlow.lean) and [ExpandingMain](GasFollowsEuler/Steps/ExpandingMain.lean) prove Theorem 1.3 for data with small relative entropy.
7. **The initial layer.** [LinStability](GasFollowsEuler/Steps/LinStability.lean), [Homogeneous](GasFollowsEuler/Steps/Homogeneous.lean), [LayerEstimates](GasFollowsEuler/Steps/LayerEstimates.lean) and [Layer](GasFollowsEuler/Steps/Layer.lean) prove Theorem 1.1 and the last part of Theorem 1.3.

## Where the formal proof differs from the printed one

The statements are the printed ones. Some proofs take another way:

- **Lemma 3.1.** The bound f ≤ A ⟨v⟩^(−p) + B ⟨v⟩^(−q) is propagated directly, without the iteration in the paper.
- **Lemma 5.2.** An exact identity for the macroscopic part replaces the Taylor expansion and the compactness argument.
- **Proposition 4.3.** The flux lemma follows each particle to the time at which it crosses the path. For the strip bound each pair of particles is followed to its meeting time.
- **Proposition 4.4.** The continuity argument takes steps of a fixed length.
- **Proposition 4.5.** The proof compares the parameters of the gas at two fixed times and lets the velocity tend to infinity. It needs neither velocity averaging nor weak limits.
- **Lemma 5.3.** The limits are four travelling waves with different speeds. They vanish at infinity since the entropy is finite, and so they are zero.
- **Proposition 5.5.** The gas is compared directly with the centered wave at the mass coordinate of the gas.
- **Lemma 5.7.** The equations of an expanding flow are linear in characteristic coordinates. This gives smooth solutions for all times without a cited theorem.
- **Lemma 5.9.** The convergence follows from the bound for the total entropy production: there is a time interval with little production, and near its end the gas is close to its Maxwellian.
- **Theorem 1.1, the initial layer.** Finite differences in x take the place of derivatives, and the gas is compared with homogeneous solutions that are frozen at a point. So local conservation laws are not needed. A bound that improves along the free paths replaces the splitting in Step 4, and differences of homogeneous solutions near the Maxwellian replace the linear estimate of Lemma 5.9 (ii).
- **Theorem 1.3, data far from local equilibrium.** The flow starts again at the end of the layer. Its states at two times that differ by the length of the layer are compared.
- **Uniqueness of the flow in Theorem 1.3.** By Theorem 1.2 one and the same gas is near both flows for every small ε.

## Results of the literature that are proved here

The paper cites them. The structures `CitedInputs` in [Interface](GasFollowsEuler/Interface.lean) and `CompanionInputs` in [HomInput](GasFollowsEuler/Steps/HomInput.lean) state them, many lemmas take them as an argument, and [Cited](GasFollowsEuler/Steps/Cited.lean) proves both. Some lemmas on the initial layer take `HomogeneousInputs` from [Homogeneous](GasFollowsEuler/Steps/Homogeneous.lean), which `homogeneousInputs_of_companion` derives from `CompanionInputs`. So no final theorem depends on them.

- **Carleman's representation** follows from two changes of variables, u = cos 2ψ on the sphere and polar coordinates in a quarter plane.
- **Zhu's Lemma 4.1** follows from it with a pointwise inequality of Young.
- **The regularity of the gain term**: it is a superposition of spherical means, and a spherical mean of the radius r gains one derivative in L² with the constant 1/r.
- **Collision invariants**: second differences of a measurable invariant are constant almost everywhere.
- **Velocity averaging** for bounded functions on the line has a short proof in L² without the Fourier transform.
- **The bound for homogeneous solutions** needs only the conservation laws and the entropy at one time. It uses neither time windows nor results on the circle.
- **Stability near a Maxwellian** follows from the spectral gap, which the companion library proves.

The files of the companion paper in the folder `BoltzmannRelaxation` contain the collision operator, its basic estimates, the balance of the entropy, the spectral gap, and lemmas on solutions that are periodic in x. Only declarations that the results above need are enclosed. Theorem numbers in the comments of this folder are the ones of the companion paper.

## Reading the checks

The comments above the theorems summarize them. Read the declaration for the exact quantifiers. The statement file [RegistryChallenge](RegistryChallenge.lean) and the six files of definitions in the folder of the same name import only Mathlib and each other. They repeat the definitions that the nine statements need, in the order in which the library has them. Comparator checks that the nine proved declarations match it. Lean checks the proofs and reports the axioms behind them, which are Lean's three standard axioms. Whether the Lean statements say the same as the paper is a question that a reader has to answer from the definitions.

The library uses Lean 4.37.1 and Mathlib v4.37.1. The command in the [README](README.md) includes the comparison. In addition, nanoda checked the exported proofs of the nine results.

Copyright (C) Dave Goel 2026–now. All rights reserved.
