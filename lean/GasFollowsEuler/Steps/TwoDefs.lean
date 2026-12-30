-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Flows

public import GasFollowsEuler.Steps.Weak

public import GasFollowsEuler.Steps.Mirror

public import Mathlib.Topology.EMetricSpace.BoundedVariation

public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic

@[expose] public section

/-!
# Definitions for the theorems in which only the entropy of the data matters

The rarefaction wave of a given age, Riemann problems without shock and without vacuum, and solutions above a mirror for every mean
free path. If the two states have the same entropy, there is no contact discontinuity, and the state between the two waves is the
one of Part I (`leftMid_eq_midState`).
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Rarefaction waves with the jump at the time zero -/

/-- `M^R(x / t, v)` for `t ≠ 0`, and for `t = 0` the jump from `M₋` to `M₊` at `x = 0`: the rarefaction wave of the age `t` in
Theorems 1.10 and 1.11. -/
noncomputable def agedGas (L R : State) (t : ℝ) (z : Phase) : ℝ := if t = 0 then jumpGas L R z else waveGas L R t z

/-! ### Riemann problems without shock and vacuum -/

/-- The pressure `p = ρ θ` of a state. -/
noncomputable def State.pres (S : State) : ℝ := S.ρ * S.θ

/-- The quotient `c_{m+} / c_{m-}` of the speeds of sound on the two sides of the contact discontinuity. On an isentrope the
pressure is a multiple of `c⁵`, and the pressures on the two sides are equal. -/
noncomputable def contactRatio (L R : State) : ℝ := R.sound / L.sound * (L.pres / R.pres) ^ (1 / 5 : ℝ)

/-- The speed of sound `c_{m-}` on the left side of the contact discontinuity. In the wave of the first family `u + 3 c` is
constant, in the one of the third family `u - 3 c`, and the velocities on the two sides are equal. -/
noncomputable def leftMidSound (L R : State) : ℝ := (L.sound + R.sound - (R.u - L.u) / 3) / (1 + contactRatio L R)

/-- The speed of sound `c_{m+}` on the right side of the contact discontinuity. -/
noncomputable def rightMidSound (L R : State) : ℝ := contactRatio L R * leftMidSound L R

/-- The state between the wave of the first family and the contact discontinuity. Its Maxwellian is `M_{m-}`. -/
noncomputable def leftMid (L R : State) : State :=
  isentropic L (leftMidSound L R) (L.u + 3 * (L.sound - leftMidSound L R))

/-- The solution of the equations of Euler for the jump from `L` to `R` contains **no shock and no vacuum**: it consists of a
rarefaction wave of the first family from `L` to `leftMid L R`, a contact discontinuity at which the speed of sound becomes
`rightMidSound L R`, and a rarefaction wave of the third family from there to `R`. Each of the three may be missing. -/
structure RiemannConnected (L R : State) : Prop where
  ρL : 0 < L.ρ
  θL : 0 < L.θ
  ρR : 0 < R.ρ
  θR : 0 < R.θ
  noVacuum : 0 < leftMidSound L R
  first : leftMidSound L R ≤ L.sound
  third : rightMidSound L R ≤ R.sound

/-! ### A gas above a mirror, for every mean free path -/

/-- A solution of `∂_t f + v₁ ∂_x f = ε⁻¹ Q(f, f)` above the mirror. For `ε = 1` this is `IsMirrorSolution`. -/
structure IsMirrorSolutionEps (ε p t₀ : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ≥ t₀, ∀ z, 0 ≤ f t z
  bounded : ∀ T ≥ t₀, ∃ W : ℝ, ∀ t ∈ Icc t₀ T, mirrorNorm p (f t) ≤ ENNReal.ofReal W
  init : f t₀ =ᵐ[volume.restrict aboveMirror] f₀
  mild : ∀ᵐ z : Phase ∂(volume.restrict aboveMirror), ∀ t ≥ t₀,
    IntervalIntegrable (fun s => Q (fun w => f s ((mirrorPath (s - t₀) z).1, w)) (mirrorPath (s - t₀) z).2)
      volume t₀ t ∧
    f t (mirrorPath (t - t₀) z) =
      f t₀ z + ε⁻¹ * ∫ s in t₀..t, Q (fun w => f s ((mirrorPath (s - t₀) z).1, w)) (mirrorPath (s - t₀) z).2

/-! ### Equal entropies: the definition agrees with the one of Part I -/

private lemma sound_pos {S : State} (h : 0 < S.θ) : 0 < S.sound := Real.sqrt_pos.mpr (by positivity)

private lemma sound_sq {S : State} (h : 0 < S.θ) : S.sound ^ 2 = 5 / 3 * S.θ := Real.sq_sqrt (by positivity)

/-- On an isentrope the density is a multiple of the third power of the speed of sound. -/
theorem density_ratio {L R : State} (h : RarefactionConnected L R) :
    L.ρ / R.ρ = (L.sound / R.sound) ^ 3 := by
  have hL := h.ρL
  have hR := h.ρR
  have h1 : L.θ / R.θ = (L.ρ / R.ρ) ^ (2 / 3 : ℝ) := by
    have he := h.entropy
    rw [Real.rpow_neg hL.le, Real.rpow_neg hR.le] at he
    rw [Real.div_rpow hL.le hR.le]
    have a1 := Real.rpow_pos_of_pos hL (2 / 3)
    have a2 := Real.rpow_pos_of_pos hR (2 / 3)
    have a3 := h.θR
    field_simp at he ⊢
    linarith
  have h2 : (L.sound / R.sound) ^ 2 = L.θ / R.θ := by
    rw [div_pow, sound_sq h.θL, sound_sq h.θR]
    have a3 := h.θR
    field_simp
  have h3 : L.sound / R.sound = (L.ρ / R.ρ) ^ (1 / 3 : ℝ) := by
    have a1 : 0 < L.sound / R.sound := div_pos (sound_pos h.θL) (sound_pos h.θR)
    have a2 : 0 < L.ρ / R.ρ := div_pos hL hR
    refine (pow_left_inj₀ a1.le (Real.rpow_nonneg a2.le _) two_ne_zero).mp ?_
    rw [h2, h1, ← Real.rpow_natCast, ← Real.rpow_mul a2.le]
    norm_num
  rw [h3, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos hL hR).le]
  norm_num

private lemma contactRatio_eq_one {L R : State} (h : RarefactionConnected L R) : contactRatio L R = 1 := by
  have cL := sound_pos h.θL
  have cR := sound_pos h.θR
  have h1 : L.pres / R.pres = (L.sound / R.sound) ^ 5 := by
    have h2 : (L.sound / R.sound) ^ 2 = L.θ / R.θ := by
      rw [div_pow, sound_sq h.θL, sound_sq h.θR]
      have a3 := h.θR
      field_simp
    calc L.pres / R.pres = L.ρ / R.ρ * (L.θ / R.θ) := by
          unfold State.pres
          rw [mul_div_mul_comm]
      _ = (L.sound / R.sound) ^ 5 := by rw [density_ratio h, ← h2]; ring
  unfold contactRatio
  rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (div_pos cL cR).le]
  norm_num
  field_simp

private lemma leftMidSound_eq {L R : State} (h : RarefactionConnected L R) : leftMidSound L R = midSound L R := by
  unfold leftMidSound midSound
  rw [contactRatio_eq_one h]
  ring

private lemma rightMidSound_eq {L R : State} (h : RarefactionConnected L R) : rightMidSound L R = midSound L R := by
  unfold rightMidSound
  rw [contactRatio_eq_one h, leftMidSound_eq h, one_mul]

/-- For equal entropies the state on the left side of the contact discontinuity is the constant state between the two waves. -/
theorem leftMid_eq_midState {L R : State} (h : RarefactionConnected L R) : leftMid L R = midState L R := by
  unfold leftMid midState
  rw [leftMidSound_eq h]

/-- Two states that rarefaction waves connect are a Riemann problem without shock and vacuum. -/
theorem RarefactionConnected.riemannConnected {L R : State} (h : RarefactionConnected L R) : RiemannConnected L R where
  ρL := h.ρL
  θL := h.θL
  ρR := h.ρR
  θR := h.θR
  noVacuum := by rw [leftMidSound_eq h]; exact h.noVacuum
  first := by rw [leftMidSound_eq h]; exact h.first
  third := by rw [rightMidSound_eq h]; exact h.third

/-- For `t > 0` the wave of the age `t` is the centered wave. -/
theorem agedGas_of_pos {L R : State} {t : ℝ} (ht : 0 < t) : agedGas L R t = waveGas L R t := by
  funext z
  unfold agedGas
  rw [ite_eq_right ht.ne']

end GasFollowsEuler
