# Guide to the proof

Theorem numbers as in version 2 of the [paper](https://doi.org/10.5281/zenodo.25790940). The library contains the main results of Part I, and from Part II Theorems 1.10 and 1.11 and Corollary 11.2. Theorems 1.7, 1.8, 1.9 and 12.1 are not in Lean. Names are relative to the namespace `GasFollowsEuler`. File names without a path are in the folder `GasFollowsEuler/Steps`. The [claim map](CLAIM_MAP.tsv) lists the single entry points.

## Start with the statements

[Theorems](GasFollowsEuler/Theorems.lean) has the main results, first the ones of Part I and then the three of Part II. They have no hypotheses besides the ones in the paper. The notions behind them are in seven files:

- [BoltzmannRelaxation/Defs](BoltzmannRelaxation/Defs.lean): velocities `Vec3`, the hard-sphere operator `Q` with the uniform probability measure on the sphere, the Maxwellians, and the weight `ang v` = (1 + |v|²)^(1/2). These are the definitions of the companion paper.
- [Defs](GasFollowsEuler/Defs.lean): the norm `phaseNorm`, the relative entropy `relEnt`, solutions `IsSolution`, states of the gas, waves without vacuum `RarefactionConnected`, and the centered wave `waveGas`.
- [Flows](GasFollowsEuler/Flows.lean): smooth flows `IsSmoothFlow`, the data of expanding flows `IsExpandingDatum` (smooth, constant outside of a bounded interval, with constant entropy, u + 3c and u − 3c do not decrease, and no vacuum), homogeneous solutions `IsHomSolution`, and data far from local equilibrium `IsFarDatum`.
- [Weak](GasFollowsEuler/Steps/Weak.lean) and [Mirror](GasFollowsEuler/Steps/Mirror.lean): the strength of a wave and the jump for Corollary 1.5, and the gas above a mirror for Corollary 1.6.
- [TwoDefs](GasFollowsEuler/Steps/TwoDefs.lean): the wave `agedGas` of the age t, which is the jump for t = 0, and solutions above a mirror with the mean free path ε.
- [Interface](GasFollowsEuler/Interface.lean): the statements use only two definitions of this file, the mean velocity `velU` and the distance `stateDist` of two states.

Some points for the comparison with the paper:

- The norm and the relative entropy have values in [0, ∞]. The integrand of the relative entropy is not negative, since in all statements the second gas is a positive Maxwellian at each point.
- `IsSolution ε p t₀ I f f₀` asks that Q(f, f) is integrable along almost every free path on each interval [t₀, t], and that f is the integral. This is the same as absolute continuity together with the equation almost everywhere. The exceptional set of paths does not depend on the time.
- A smooth flow is twice continuously differentiable, with positive density and temperature, and constant outside of a bounded interval. It satisfies the three conservation laws at every point of [0, T] × ℝ, with one-sided derivatives at the ends of the time interval.
- In `IsFarDatum` the map x ↦ F(x, ·) has derivatives of every order in the norm ‖·‖ₚ. The functions `D n` are these derivatives, measurable in (x, v). The mean velocity has the direction of x at each point, as in the paper.
- `RarefactionConnected L R` says that both states have the same entropy and that the speed of sound of the state in the middle is positive and at most the ones of L and R. So the wave of each family may be trivial. The box in Theorem 1.4 contains L, R and the state in the middle.
- Above the mirror the solutions are defined in [Mirror](GasFollowsEuler/Steps/Mirror.lean) on the half space x > 0. A path that meets the wall continues with the reflected velocity.

[Examples](GasFollowsEuler/Steps/Examples.lean) shows with concrete objects that the hypotheses can be satisfied.

## How the proof goes

1. **The reference.** A structure `IsRef` holds the bounds of Lemma 2.2 that the proofs use, for a flow in the mass coordinate. The slope of the velocity may have both signs, so the same estimates serve rarefaction waves, smooth flows and expanding flows. [WaveRef](GasFollowsEuler/Steps/WaveRef.lean), [FlowRef](GasFollowsEuler/Steps/FlowRef.lean) and [ExpandingRef](GasFollowsEuler/Steps/ExpandingRef.lean) construct the three references.
2. **The entropy.** [MassCoord](GasFollowsEuler/Steps/MassCoord.lean) constructs the mass coordinate of a gas that is only a measurable solution. [EntropyCutoff](GasFollowsEuler/Steps/EntropyCutoff.lean) proves the balance of Lemma 2.3. [Pressure](GasFollowsEuler/Steps/Pressure.lean) shows that its macroscopic part has a sign. [Square](GasFollowsEuler/Steps/Square.lean), [CorrCancel](GasFollowsEuler/Steps/CorrCancel.lean) and the files with names that begin with `Err` treat the first correction and all errors. [EntropyBalance](GasFollowsEuler/Steps/EntropyBalance.lean) and [EntropyBound](GasFollowsEuler/Steps/EntropyBound.lean) give Proposition 2.6, without the macroscopic term on its left side.
3. **Entropy production.** [Tail](GasFollowsEuler/Steps/Tail.lean), [LinInverse](GasFollowsEuler/Steps/LinInverse.lean), [Close](GasFollowsEuler/Steps/Close.lean), [Hellinger](GasFollowsEuler/Steps/Hellinger.lean) and [ProdBounds](GasFollowsEuler/Steps/ProdBounds.lean) contain the results of Section 3 that the proofs use.
4. **The norm.** [GasInterval](GasFollowsEuler/Steps/GasInterval.lean), [Strip](GasFollowsEuler/Steps/Strip.lean), [Flux](GasFollowsEuler/Steps/Flux.lean) and [Loss](GasFollowsEuler/Steps/Loss.lean) lead to Proposition 4.3 in [NormBound](GasFollowsEuler/Steps/NormBound.lean), with a weaker bound in part (i).
5. **All times.** [LocalExistence](GasFollowsEuler/Steps/LocalExistence.lean), [Restart](GasFollowsEuler/Steps/Restart.lean), [Uniqueness](GasFollowsEuler/Steps/Uniqueness.lean) and [Global](GasFollowsEuler/Steps/Global.lean) give existence and the uniform bound. [Means](GasFollowsEuler/Steps/Means.lean), [Converge](GasFollowsEuler/Steps/Converge.lean) and [Space](GasFollowsEuler/Steps/Space.lean) give the convergence, and [Main](GasFollowsEuler/Steps/Main.lean) combines them to Theorem 1.4.
6. **Smooth flows.** [GoodTimes](GasFollowsEuler/Steps/GoodTimes.lean), [ScaledFlow](GasFollowsEuler/Steps/ScaledFlow.lean) and [SmoothFlow](GasFollowsEuler/Steps/SmoothFlow.lean) prove Theorem 1.2. [ExpandingFlow](GasFollowsEuler/Steps/ExpandingFlow.lean) and [ExpandingMain](GasFollowsEuler/Steps/ExpandingMain.lean) prove Theorem 1.3 for data with small relative entropy.
7. **The initial layer.** [LinStability](GasFollowsEuler/Steps/LinStability.lean), [Homogeneous](GasFollowsEuler/Steps/Homogeneous.lean), [LayerEstimates](GasFollowsEuler/Steps/LayerEstimates.lean) and [Layer](GasFollowsEuler/Steps/Layer.lean) prove Theorem 1.1 and the last part of Theorem 1.3.
8. **Finite entropy is enough** (Theorems 1.10 and 1.11). In this part no constant in the bound for the entropy depends on the norm of the gas. [TwoBulk](GasFollowsEuler/Steps/TwoBulk.lean) measures the velocities in units of the smallest ball with three quarters of the mass. [TwoTail](GasFollowsEuler/Steps/TwoTail.lean), [TwoSpike](GasFollowsEuler/Steps/TwoSpike.lean), [TwoFluxBound](GasFollowsEuler/Steps/TwoFluxBound.lean), [TwoClose](GasFollowsEuler/Steps/TwoClose.lean), [TwoBig](GasFollowsEuler/Steps/TwoBig.lean) and [TwoNear](GasFollowsEuler/Steps/TwoNear.lean) contain Sections 7.2 to 7.5: what the entropy production controls in these units. [TwoRef](GasFollowsEuler/Steps/TwoRef.lean), [TwoWaveRef](GasFollowsEuler/Steps/TwoWaveRef.lean), [TwoExpRef](GasFollowsEuler/Steps/TwoExpRef.lean) and [TwoStart](GasFollowsEuler/Steps/TwoStart.lean) treat the references of Section 9, whose errors are small for small ε at every age. [TwoPress](GasFollowsEuler/Steps/TwoPress.lean) and [TwoPoint](GasFollowsEuler/Steps/TwoPoint.lean) prove the bounds of Section 10 at one point, with the three cases in [TwoPointMuch](GasFollowsEuler/Steps/TwoPointMuch.lean), [TwoPointFar](GasFollowsEuler/Steps/TwoPointFar.lean) and [TwoPointNear](GasFollowsEuler/Steps/TwoPointNear.lean), and [TwoBalance](GasFollowsEuler/Steps/TwoBalance.lean) integrates them. [TwoNorm](GasFollowsEuler/Steps/TwoNorm.lean) and [TwoExist](GasFollowsEuler/Steps/TwoExist.lean) give the bound for the norm and the existence. [TwoAge](GasFollowsEuler/Steps/TwoAge.lean) proves Theorem 1.10, [TwoLimit](GasFollowsEuler/Steps/TwoLimit.lean) Theorem 1.11, and [TwoMirror](GasFollowsEuler/Steps/TwoMirror.lean) Corollary 11.2.

## Where the formal proof differs from the printed one

The sixteen compared statements agree with the paper. Some supporting lemmas have another form than in print, and it is enough for the proofs:

- **Lemma 2.2.** The error 𝗋 has a constant as its bound, and not a multiple of the slope 𝖺. The bounds for its integrals are the printed ones, but their exponent may depend on the box of states. The reference is twice continuously differentiable.
- **Lemma 2.3.** Only the inequality with the cut-off is stated, and not the equality for smooth solutions. It has two parts, `entropy_cutoff` for the entropy production and `EntAux.entropy_cutoff_nonneg` for the sign of the right side.
- **Lemma 2.4.** The error in the second part is C (A + 𝗋) e^(−κR²), where A is the bound for the slopes, in print C 𝖺 e^(−cR²). In the first part the error is the quadratic form itself.
- **Proposition 2.6.** The integral of the macroscopic term 𝖺 𝖯 on the left side is left out. The constants depend on the bound W for the norm, as in print.
- **Lemma 3.2** is proved only for the two functions in the first correction, with their first derivatives.
- **Lemma 4.1.** The distance to the centered wave is at most K t^(−1/3), and the integral of its square is bounded.
- **Proposition 4.3 (i).** The integral of the collision frequency along the free paths is at least log 8 on each time interval of a fixed length T₁. In print the bound is c₃ ⟨v⟩ T′ for all T′ ≥ T₁.
- **Proposition 4.4.** In place of the bound for the whole integral of the entropy production the statement says that the production in time intervals of a fixed length tends to zero. Uniqueness is proved in [Main](GasFollowsEuler/Steps/Main.lean).
- **Lemma 5.9 (ii)** is not in the library, because the proof does not need it.
- **Lemma 10.1 (i).** The bound for p_* is a step in the proof and not a part of the statement.

Some proofs take another way:

- **Lemma 3.1.** The bound f ≤ A ⟨v⟩^(−p) + B ⟨v⟩^(−q) is propagated directly, without the iteration in the paper.
- **Lemma 5.2.** An exact identity for the macroscopic part replaces the Taylor expansion and the compactness argument.
- **Proposition 4.3.** The flux lemma follows each particle to the time at which it crosses the path. For the strip bound each pair of particles is followed to its meeting time.
- **Proposition 4.4.** The continuity argument takes steps of a fixed length.
- **Proposition 4.5.** The proof compares the parameters of the gas at two fixed times and lets the velocity tend to infinity. This comparison needs neither velocity averaging nor weak limits.
- **Lemma 5.3.** The third difference of the logarithm of the quotient, limit by Maxwellian, is a sum of four travelling waves with different speeds. They vanish at infinity since the entropy is finite, and so they are zero.
- **Proposition 5.5.** The gas is compared directly with the centered wave at the mass coordinate of the gas.
- **Lemma 5.7.** The equations of an expanding flow are linear in characteristic coordinates. This gives smooth solutions for all times without a cited theorem.
- **Lemma 5.9.** The convergence follows from the bound for the total entropy production: there is a time interval with little production, and near its end the gas is close to its Maxwellian.
- **Theorem 1.1, the initial layer.** Finite differences in x take the place of derivatives, and the gas is compared with homogeneous solutions that are frozen at a point. So local conservation laws are not needed. A bound that improves along the free paths replaces the splitting in Step 4, and differences of homogeneous solutions near the Maxwellian replace the linear estimate of Lemma 5.9 (ii).
- **Theorem 1.3, data far from local equilibrium.** The flow starts again at the end of the layer. Its states at two times that differ by the length of the layer are compared.
- **Uniqueness of the flow in Theorem 1.3.** By Theorem 1.2 one and the same gas is near both flows for every small ε.
- **Section 10, the radius.** The paper takes R = A^(−b) with A = min {ε, 1/t}, which has a corner at t = 1/ε. The library takes R = (1/ε + t)^b. It is smooth and lies between A^(−b) and 2^b A^(−b).
- **Section 10, Case 2.** The two subcases are divided at fixed large bounds for the density and the pressure of the bulk, and not at a small distance from the wave.

## Results of the literature that are proved here

The paper cites them. The structures `CitedInputs` in [Interface](GasFollowsEuler/Interface.lean) and `CompanionInputs` in [HomInput](GasFollowsEuler/Steps/HomInput.lean) state them, many lemmas take them as an argument, and [Cited](GasFollowsEuler/Steps/Cited.lean) proves both. Some lemmas on the initial layer take `HomogeneousInputs` from [Homogeneous](GasFollowsEuler/Steps/Homogeneous.lean), which `homogeneousInputs_of_companion` derives from `CompanionInputs`. So no final theorem depends on them.

- **Carleman's representation** follows from two changes of variables, u = cos 2ψ on the sphere and polar coordinates in a quarter plane.
- **Zhu's Lemma 4.1**, a bound for the gain term in the weighted norm, follows from it with a pointwise inequality of Young.
- **The regularity of the gain term**: it is a superposition of spherical means, and for functions in L¹ ∩ L² a spherical mean of the radius r > 0 gains one derivative in L² with the constant 1/r.
- **Collision invariants**: second differences of a measurable invariant are constant almost everywhere.
- **Velocity averaging** for bounded functions on the line has a short proof in L² without the Fourier transform.
- **The bound for homogeneous solutions** needs only the conservation laws and the entropy at one time, and no time windows. The balance of the entropy comes from the companion library, for solutions on the circle that do not depend on x.
- **Stability near a Maxwellian** follows from the spectral gap, which the companion library proves.

The files of the companion paper in the folder `BoltzmannRelaxation` contain the collision operator, its basic estimates, the balance of the entropy, the spectral gap, and lemmas on solutions that are periodic in x. The folder is reduced to the declarations that the results above need, and a few definitions beside them. Theorem numbers in the comments of this folder are the ones of the companion paper.

## Reading the checks

The comments above the theorems summarize them. Read the declaration for the exact quantifiers. The statement file [RegistryChallenge](RegistryChallenge.lean) and the seven files of definitions in the folder of the same name import only Mathlib and each other. They repeat the definitions that the sixteen statements need, in the order in which the library has them. Comparator checks that the sixteen proved declarations match it. Lean checks the proofs and reports the axioms behind them, which are Lean's three standard axioms. Whether the Lean statements say the same as the paper is a question that a reader has to answer from the definitions.

The library uses Lean 4.37.1 and Mathlib v4.37.1. The command in the [README](README.md) includes the comparison. In addition, nanoda checked the exported proofs of the sixteen results.

Copyright (C) Dave Goel 2026–now. All rights reserved.
