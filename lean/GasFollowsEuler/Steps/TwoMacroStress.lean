-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoMacroAux

public import GasFollowsEuler.Steps.TwoNear

public import GasFollowsEuler.Steps.ErrMomentsAux

import Mathlib.Tactic

@[expose] public section

/-!
# The stress of a gas near a reference (the last part of the proof of Lemma 8.3)

The stress is computed relative to the Maxwellian of Lemma 7.6 in the units of the bulk: the part over the ball `|w| ≤ R`, which the entropy
production bounds, and the fast particles, which only the entropy bounds.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The components of the mean velocity. -/
theorem meanV_apply {g : Vec3 → ℝ} (hg : VelFin g) (i : Fin 3) : meanV g i = (dens g)⁻¹ * ∫ v : Vec3, v i * g v := by
  obtain ⟨p, hp, W, hW, h⟩ := hg.adm
  have i2 := EntAux.smul_int hp (by linarith) h
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm i2
  have h3 : (∫ v, g v • v) i = ∫ v : Vec3, (g v • v) i := h1.symm
  unfold meanV
  rw [PiLp.smul_apply, h3, smul_eq_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp [mul_comm]

/-! ### The fast particles in the units of the bulk -/

/-! ### The Maxwellians near `M^♮` -/

end GasFollowsEuler
