-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.CitedCarleman

public import GasFollowsEuler.Steps.CitedGainLoss

public import GasFollowsEuler.Steps.CitedRegularity

public import GasFollowsEuler.Steps.CitedMaxwellians

public import GasFollowsEuler.Steps.CitedAveraging

public import GasFollowsEuler.Steps.HomFree

public import GasFollowsEuler.Steps.HomNear

@[expose] public section

/-!
# The theorems that the paper cites

The paper cites them from the literature. Here they are proved, so that the main theorems need no hypothesis of this kind.
-/

namespace GasFollowsEuler

/-- The published theorems on the collision operator and on velocity averaging that the paper uses. -/
theorem citedInputs : CitedInputs where
  carleman := carleman_representation
  gainLoss := gain_loss carleman_representation
  gainRegularity := gain_regularity
  maxwellians := boltzmann_equation_solutions
  averaging := velocity_averaging

/-- The two theorems of [R1] that the paper uses, for solutions that do not depend on `x`. -/
theorem companionInputs : CompanionInputs where
  bound := homogeneous_bound_free citedInputs
  near := homogeneous_stability citedInputs

end GasFollowsEuler
