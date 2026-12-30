-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import RegistryChallenge.Collisions
public import RegistryChallenge.Gas
public import RegistryChallenge.Velocity
public import RegistryChallenge.Flows

@[expose] public section
set_option autoImplicit false

/-! The strength of a wave, and the jump at the time zero. -/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The strength of a wave: the largest distance between two of its constant states. -/
noncomputable def waveStrength (L R : State) : ℝ :=
  max (stateDist L R) (max (stateDist L (midState L R)) (stateDist (midState L R) R))

/-- `M₋` for `x < 0` and `M₊` for `x > 0`. -/
noncomputable def jumpGas (L R : State) (z : Phase) : ℝ := if z.1 < 0 then L.gas z.2 else R.gas z.2

end GasFollowsEuler
