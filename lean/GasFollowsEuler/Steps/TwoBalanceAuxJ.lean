-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoBalanceAuxI

public import GasFollowsEuler.Steps.TwoBalanceAuxE

import Mathlib.Tactic

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy (Section 10.4): the sum over the dyadic time intervals
-/

namespace GasFollowsEuler

namespace TwoBal

open MeasureTheory Set Filter BoltzmannRelaxation EntAux

open scoped ENNReal Topology

/-- `A_j = 2^{-j} ε`. -/
noncomputable def dyA (ε : ℝ) (j : ℕ) : ℝ := ε * (1 / 2) ^ j

/-- The left end of the `j`-th time interval. -/
noncomputable def dyL (ε : ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else (dyA ε j)⁻¹ / 2

/-- The ratio of the geometric sums. -/
noncomputable def dyR : ℝ := (1 / 2 : ℝ) ^ (1 / 40 : ℝ)

lemma dyR_bounds : 0 < dyR ∧ dyR < 1 :=
  ⟨by unfold dyR; positivity, Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)⟩

lemma dyA_pos {ε : ℝ} (hε : 0 < ε) (j : ℕ) : 0 < dyA ε j := by unfold dyA; positivity

lemma dyA_le {ε : ℝ} (hε : 0 < ε) (j : ℕ) : dyA ε j ≤ ε :=
  mul_le_of_le_one_right hε.le (pow_le_one₀ (by norm_num) (by norm_num))

/-- `A_j^γ ≤ ε^γ r^j` for `γ ≥ 1/40`. -/
lemma dyA_rpow {ε γ : ℝ} (hε : 0 < ε) (hγ : 1 / 40 ≤ γ) (j : ℕ) : dyA ε j ^ γ ≤ ε ^ γ * dyR ^ j := by
  unfold dyA dyR
  rw [Real.mul_rpow hε.le (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  refine Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ?_
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- The intervals cover all times `≥ 0`. -/
lemma dy_cover {ε q : ℝ} (hε : 0 < ε) (hq : 0 ≤ q) : ∃ j : ℕ, q ∈ Icc (dyL ε j) (dyA ε j)⁻¹ := by
  classical
  have hinv : ∀ j : ℕ, (dyA ε j)⁻¹ = ε⁻¹ * 2 ^ j := fun j => by
    unfold dyA
    rw [mul_inv, ← inv_pow, one_div, inv_inv]
  have hex : ∃ j : ℕ, q ≤ (dyA ε j)⁻¹ := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (q * ε) (by norm_num : (1 : ℝ) < 2)
    refine ⟨j, ?_⟩
    rw [hinv, inv_mul_eq_div, le_div_iff₀ hε]
    exact hj.le
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  unfold dyL
  split_ifs with h0
  · exact hq
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h1 : ¬ q ≤ (dyA ε k)⁻¹ := Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self k)
    rw [hk, hinv, Nat.succ_eq_add_one, pow_succ]
    rw [hinv, not_le] at h1
    linarith

/-- The slope on the `j`-th interval. -/
lemma dy_slope {ε q : ℝ} (hε : 0 < ε) {j : ℕ} (hq : q ∈ Icc (dyL ε j) (dyA ε j)⁻¹) : slopeA ε q ≤ 2 * dyA ε j := by
  have hA := dyA_pos hε j
  by_cases hj : j = 0
  · subst hj
    refine (slopeA_le hε q).trans ?_
    unfold dyA; simp; linarith
  · have h1 : (dyA ε j)⁻¹ / 2 ≤ q := by have := hq.1; unfold dyL at this; rwa [if_neg hj] at this
    have h2 : 0 < q := lt_of_lt_of_le (by positivity) h1
    refine (slopeA_le_inv hε h2).trans ?_
    rw [div_le_iff₀ h2]
    calc (1 : ℝ) = 2 * dyA ε j * ((dyA ε j)⁻¹ / 2) := by field_simp
      _ ≤ _ := by gcongr

/-- The size of the factor in `𝖤₂` on the `j`-th interval, in both cases. -/
lemma dy_factor {b ε Cd : ℝ} (hb : 0 < b) (hb4 : b ≤ 1 / 400) (hε : ε ∈ Ioc (0 : ℝ) 1) (hCd : 1 ≤ Cd) {J : Set ℝ} {Rb : ℝ → ℝ}
    (hc : (∀ t ∈ J, Rb t ≤ Cd * ε * slopeA ε t ^ (3 / 2 - 8 * b : ℝ)) ∨
        ((∀ t ∈ J, Rb t ≤ Cd * ε ^ (3 - 16 * b : ℝ)) ∧ ∀ t ∈ J, ε ^ 2 ≤ slopeA ε t)) (j : ℕ) {S : Set ℝ} (hSJ : S ⊆ J)
    (hS : S ⊆ Icc (dyL ε j) (dyA ε j)⁻¹) (hne : S.Nonempty) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ q ∈ S, slopeA ε q ^ 2 + Rb q ≤ M) ∧ M ≤ 16 * Cd * (ε ^ 2 * dyR ^ j) ∧
      M * dyA ε j ^ (-(9 / 8) : ℝ) ≤ 16 * Cd * (ε ^ (1 / 2 : ℝ) * dyR ^ j) := by
  have hε0 := hε.1
  have hA := dyA_pos hε0 j
  have hAε := dyA_le hε0 j
  have hA1 : dyA ε j ≤ 1 := hAε.trans hε.2
  have hr := dyR_bounds.1
  have hrj : 0 < dyR ^ j := pow_pos hr j
  have hsl : ∀ q ∈ S, slopeA ε q ^ 2 ≤ 4 * dyA ε j ^ 2 := fun q hq => by
    have h1 := pow_le_pow_left₀ (slopeA_pos hε0 q).le (dy_slope hε0 (hS hq)) 2
    calc _ ≤ _ := h1
      _ = _ := by ring
  -- powers
  have a2 : dyA ε j ^ 2 ≤ ε ^ 2 * dyR ^ j := by
    have := dyA_rpow hε0 (γ := 2) (by norm_num) j
    simpa only [Real.rpow_two] using this
  have a78 : dyA ε j ^ 2 * dyA ε j ^ (-(9 / 8) : ℝ) ≤ ε ^ (1 / 2 : ℝ) * dyR ^ j := by
    have h1 : dyA ε j ^ 2 * dyA ε j ^ (-(9 / 8) : ℝ) = dyA ε j ^ (7 / 8 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_add hA]; norm_num
    rw [h1]
    refine (dyA_rpow hε0 (by norm_num) j).trans (mul_le_mul_of_nonneg_right ?_ hrj.le)
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε.2 (by norm_num)
  have hA98 : 0 < dyA ε j ^ (-(9 / 8) : ℝ) := Real.rpow_pos_of_pos hA _
  rcases hc with hc | ⟨hc, hc2⟩
  · refine ⟨4 * Cd * (dyA ε j ^ 2 + ε * dyA ε j ^ (7 / 5 : ℝ)), by positivity, fun q hq => ?_, ?_, ?_⟩
    · have h1 : slopeA ε q ^ (3 / 2 - 8 * b : ℝ) ≤ 4 * dyA ε j ^ (7 / 5 : ℝ) := by
        have hs := slopeA_pos hε0 q
        have hs1 := (slopeA_le hε0 q).trans hε.2
        calc _ ≤ slopeA ε q ^ (7 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
          _ ≤ (2 * dyA ε j) ^ (7 / 5 : ℝ) := Real.rpow_le_rpow hs.le (dy_slope hε0 (hS hq)) (by norm_num)
          _ = 2 ^ (7 / 5 : ℝ) * dyA ε j ^ (7 / 5 : ℝ) := Real.mul_rpow (by norm_num) hA.le
          _ ≤ 2 ^ (2 : ℝ) * dyA ε j ^ (7 / 5 : ℝ) := by
              gcongr
              · norm_num
              · norm_num
          _ = _ := by norm_num
      have h2 := hc q (hSJ hq)
      have h3 : Cd * ε * slopeA ε q ^ (3 / 2 - 8 * b : ℝ) ≤ Cd * ε * (4 * dyA ε j ^ (7 / 5 : ℝ)) := by gcongr
      have h4 : 4 * dyA ε j ^ 2 ≤ 4 * Cd * dyA ε j ^ 2 := by gcongr; linarith
      linarith [hsl q hq]
    · have h1 : ε * dyA ε j ^ (7 / 5 : ℝ) ≤ ε ^ 2 * dyR ^ j := by
        have h2 := dyA_rpow hε0 (γ := 7 / 5) (by norm_num) j
        calc _ ≤ ε * (ε ^ (7 / 5 : ℝ) * dyR ^ j) := by gcongr
          _ = ε ^ (1 + 7 / 5 : ℝ) * dyR ^ j := by rw [Real.rpow_add hε0, Real.rpow_one]; ring
          _ ≤ ε ^ (2 : ℝ) * dyR ^ j := by
              refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hε0 hε.2 (by norm_num)) hrj.le
          _ = _ := by rw [Real.rpow_two]
      have h3 : 0 ≤ Cd * (ε ^ 2 * dyR ^ j) := by positivity
      calc _ ≤ 4 * Cd * (ε ^ 2 * dyR ^ j + ε ^ 2 * dyR ^ j) := by gcongr
        _ ≤ _ := by linarith
    · have h1 : ε * dyA ε j ^ (7 / 5 : ℝ) * dyA ε j ^ (-(9 / 8) : ℝ) ≤ ε ^ (1 / 2 : ℝ) * dyR ^ j := by
        have h2 := dyA_rpow hε0 (γ := 11 / 40) (by norm_num) j
        calc _ = ε * dyA ε j ^ (11 / 40 : ℝ) := by rw [mul_assoc, ← Real.rpow_add hA]; norm_num
          _ ≤ ε * (ε ^ (11 / 40 : ℝ) * dyR ^ j) := by gcongr
          _ = ε ^ (1 + 11 / 40 : ℝ) * dyR ^ j := by rw [Real.rpow_add hε0, Real.rpow_one]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hε0 hε.2 (by norm_num)) hrj.le
      have h3 : 0 ≤ Cd * (ε ^ (1 / 2 : ℝ) * dyR ^ j) := by positivity
      calc _ = 4 * Cd * (dyA ε j ^ 2 * dyA ε j ^ (-(9 / 8) : ℝ) + ε * dyA ε j ^ (7 / 5 : ℝ) * dyA ε j ^ (-(9 / 8) : ℝ)) := by ring
        _ ≤ 4 * Cd * (ε ^ (1 / 2 : ℝ) * dyR ^ j + ε ^ (1 / 2 : ℝ) * dyR ^ j) := by gcongr
        _ ≤ _ := by linarith
  · obtain ⟨q₀, hq₀⟩ := hne
    have hεA : ε ^ 2 ≤ 2 * dyA ε j := (hc2 q₀ (hSJ hq₀)).trans (dy_slope hε0 (hS hq₀))
    refine ⟨4 * Cd * (dyA ε j ^ 2 + ε ^ (14 / 5 : ℝ)), by positivity, fun q hq => ?_, ?_, ?_⟩
    · have h1 : ε ^ (3 - 16 * b : ℝ) ≤ ε ^ (14 / 5 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε0 hε.2 (by linarith)
      have h2 := hc q (hSJ hq)
      have h3 : Cd * ε ^ (3 - 16 * b : ℝ) ≤ Cd * ε ^ (14 / 5 : ℝ) := by gcongr
      have h4 : 4 * dyA ε j ^ 2 ≤ 4 * Cd * dyA ε j ^ 2 := by gcongr; linarith
      have h5 : 0 ≤ Cd * ε ^ (14 / 5 : ℝ) := by positivity
      linarith [hsl q hq]
    · have h1 : ε ^ (14 / 5 : ℝ) ≤ 2 * (ε ^ 2 * dyR ^ j) := by
        have h2 := dyA_rpow hε0 (γ := 1 / 4) (by norm_num) j
        have h3 : ε ^ (1 / 2 : ℝ) ≤ 2 * dyA ε j ^ (1 / 4 : ℝ) := by
          calc ε ^ (1 / 2 : ℝ) = (ε ^ 2) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]; norm_num
            _ ≤ (2 * dyA ε j) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hεA (by norm_num)
            _ = 2 ^ (1 / 4 : ℝ) * dyA ε j ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hA.le
            _ ≤ 2 ^ (1 : ℝ) * dyA ε j ^ (1 / 4 : ℝ) := by
                gcongr
                · norm_num
                · norm_num
            _ = _ := by norm_num
        calc ε ^ (14 / 5 : ℝ) = ε ^ (23 / 10 : ℝ) * ε ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hε0]; norm_num
          _ ≤ ε ^ (23 / 10 : ℝ) * (2 * (ε ^ (1 / 4 : ℝ) * dyR ^ j)) := by
              gcongr; linarith
          _ = 2 * (ε ^ (23 / 10 + 1 / 4 : ℝ) * dyR ^ j) := by rw [Real.rpow_add hε0]; ring
          _ ≤ 2 * (ε ^ (2 : ℝ) * dyR ^ j) := by
              have := Real.rpow_le_rpow_of_exponent_ge hε0 hε.2 (by norm_num : (2 : ℝ) ≤ 23 / 10 + 1 / 4)
              gcongr
          _ = _ := by rw [Real.rpow_two]
      calc _ ≤ 4 * Cd * (ε ^ 2 * dyR ^ j + 2 * (ε ^ 2 * dyR ^ j)) := by gcongr
        _ ≤ _ := by
            have h3 : 0 ≤ Cd * (ε ^ 2 * dyR ^ j) := by positivity
            linarith
    · have h1 : ε ^ (14 / 5 : ℝ) * dyA ε j ^ (-(9 / 8) : ℝ) ≤ 3 * (ε ^ (1 / 2 : ℝ) * dyR ^ j) := by
        have h2 := dyA_rpow (ε := ε) hε0 (γ := 1 / 40) le_rfl j
        have h2' : dyA ε j ^ (1 / 40 : ℝ) ≤ dyR ^ j := by
          refine h2.trans (mul_le_of_le_one_left hrj.le (Real.rpow_le_one hε0.le hε.2 (by norm_num)))
        have h3 : dyA ε j ^ (-(23 / 20) : ℝ) ≤ 3 * ε ^ (-(23 / 10) : ℝ) := by
          have h4 : ε ^ 2 / 2 ≤ dyA ε j := by linarith
          calc _ ≤ (ε ^ 2 / 2) ^ (-(23 / 20) : ℝ) := Real.rpow_le_rpow_of_nonpos (by positivity) h4 (by norm_num)
            _ = ε ^ (-(23 / 10) : ℝ) * 2 ^ (23 / 20 : ℝ) := by
                rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul hε0.le,
                  Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
                norm_num
            _ ≤ ε ^ (-(23 / 10) : ℝ) * 3 := by
                gcongr
                calc (2 : ℝ) ^ (23 / 20 : ℝ) ≤ 2 ^ (3 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = Real.sqrt 8 := by
                      rw [Real.sqrt_eq_rpow, show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
                  _ ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
            _ = _ := by ring
        calc _ = ε ^ (14 / 5 : ℝ) * (dyA ε j ^ (-(23 / 20) : ℝ) * dyA ε j ^ (1 / 40 : ℝ)) := by
              rw [← Real.rpow_add hA]; norm_num
          _ ≤ ε ^ (14 / 5 : ℝ) * (3 * ε ^ (-(23 / 10) : ℝ) * dyR ^ j) := by gcongr
          _ = 3 * (ε ^ (14 / 5 : ℝ) * ε ^ (-(23 / 10) : ℝ) * dyR ^ j) := by ring
          _ = _ := by rw [← Real.rpow_add hε0]; norm_num
      calc _ = 4 * Cd * (dyA ε j ^ 2 * dyA ε j ^ (-(9 / 8) : ℝ) + ε ^ (14 / 5 : ℝ) * dyA ε j ^ (-(9 / 8) : ℝ)) := by ring
        _ ≤ 4 * Cd * (ε ^ (1 / 2 : ℝ) * dyR ^ j + 3 * (ε ^ (1 / 2 : ℝ) * dyR ^ j)) := by gcongr
        _ = _ := by ring

end TwoBal

end GasFollowsEuler
