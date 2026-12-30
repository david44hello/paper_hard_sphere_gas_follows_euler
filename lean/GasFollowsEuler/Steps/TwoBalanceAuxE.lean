-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPoint

import Mathlib.Tactic

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy (Section 10.4): the integrals over the time, (10.4)
-/

namespace GasFollowsEuler

namespace TwoBal

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- `∫ A^γ dt ≤ γ / (γ - 1) ε^{γ - 1}` for `γ > 1`. -/
lemma slope_time {ε γ : ℝ} (hε : 0 < ε) (hγ : 1 < γ) {J : Set ℝ} (hJ : ∀ t ∈ J, 0 ≤ t) :
    (∫⁻ t in J, ENNReal.ofReal (slopeA ε t ^ γ)) ≤ ENNReal.ofReal ((1 + 1 / (γ - 1)) * ε ^ (γ - 1)) := by
  have hγ1 : 0 < γ - 1 := by linarith
  have hεi : 0 < ε⁻¹ := inv_pos.mpr hε
  have hsub : J ⊆ Icc 0 ε⁻¹ ∪ Ioi ε⁻¹ := fun t ht => by
    rcases le_or_gt t ε⁻¹ with h | h
    · exact Or.inl ⟨hJ t ht, h⟩
    · exact Or.inr h
  have h1 : (∫⁻ t in Icc 0 ε⁻¹, ENNReal.ofReal (slopeA ε t ^ γ)) ≤ ENNReal.ofReal (ε ^ (γ - 1)) := by
    calc _ ≤ ∫⁻ _ in Icc 0 ε⁻¹, ENNReal.ofReal (ε ^ γ) := by
          refine lintegral_mono fun t => ENNReal.ofReal_le_ofReal ?_
          exact Real.rpow_le_rpow (slopeA_pos hε t).le (slopeA_le hε t) (by linarith)
      _ = _ := by
          rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity), sub_zero, Real.rpow_sub_one hε.ne']
          rfl
  have h2 : (∫⁻ t in Ioi ε⁻¹, ENNReal.ofReal (slopeA ε t ^ γ)) ≤ ENNReal.ofReal (1 / (γ - 1) * ε ^ (γ - 1)) := by
    calc _ ≤ ∫⁻ t in Ioi ε⁻¹, ENNReal.ofReal (t ^ (-γ)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun t ht => ENNReal.ofReal_le_ofReal ?_
          have ht0 : 0 < t := hεi.trans ht
          rw [Real.rpow_neg ht0.le, ← Real.inv_rpow ht0.le]
          exact Real.rpow_le_rpow (slopeA_pos hε t).le ((slopeA_le_inv hε ht0).trans (one_div t).le) (by linarith)
      _ = _ := by
          have hi := integrableOn_Ioi_rpow_of_lt (a := -γ) (by linarith) hεi
          rw [← ofReal_integral_eq_lintegral_ofReal hi (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            exact Real.rpow_nonneg (hεi.trans ht).le _), integral_Ioi_rpow_of_lt (by linarith) hεi]
          congr 1
          rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le, show -(-γ + 1) = γ - 1 by ring,
            show -γ + 1 = -(γ - 1) by ring]
          field_simp
  calc _ ≤ ∫⁻ t in Icc 0 ε⁻¹ ∪ Ioi ε⁻¹, ENNReal.ofReal (slopeA ε t ^ γ) := lintegral_mono_set hsub
    _ ≤ _ := (lintegral_union_le _ _ _).trans (add_le_add h1 h2)
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

lemma b_bounds {c : RefList} (hc : c.Good) : 0 < c.b ∧ c.b ≤ 1 / 400 ∧ 100 * c.b ≤ c.ϖ := by
  have h1 := hc.ϖ_pos
  have h2 := hc.ϖ_le
  unfold RefList.b
  exact ⟨by linarith, by linarith, by linarith⟩

lemma radR_pos {b ε t : ℝ} (hb : 0 < b) (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) : 0 < radR b ε t :=
  lt_of_lt_of_le one_pos (one_le_radR hb hε ht)

/-- `R^n ≤ 2^n A^{-n b}`. -/
lemma radR_pow {b ε t : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) (n : ℕ) :
    radR b ε t ^ n ≤ 2 ^ n * slopeA ε t ^ (-(n * b)) := by
  have hA := slopeA_pos hε.1 t
  calc radR b ε t ^ n ≤ (2 * slopeA ε t ^ (-b)) ^ n :=
        pow_le_pow_left₀ (radR_pos hb hε ht).le (radR_bounds hb hb1 hε ht).2 n
    _ = _ := by
        rw [mul_pow, ← Real.rpow_natCast (slopeA ε t ^ (-b)) n, ← Real.rpow_mul hA.le]
        congr 2; ring

/-- A power of `R` times a power of `A`. -/
lemma radR_mul {b ε t : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) (n : ℕ) {γ γ' : ℝ}
    (h : γ' ≤ γ - n * b) : radR b ε t ^ n * slopeA ε t ^ γ ≤ 2 ^ n * slopeA ε t ^ γ' := by
  have hA := slopeA_pos hε.1 t
  have hA1 : slopeA ε t ≤ 1 := (slopeA_le hε.1 t).trans hε.2
  calc _ ≤ 2 ^ n * slopeA ε t ^ (-(n * b)) * slopeA ε t ^ γ :=
        mul_le_mul_of_nonneg_right (radR_pow hb hb1 hε ht n) (Real.rpow_nonneg hA.le _)
    _ = 2 ^ n * slopeA ε t ^ (γ - n * b) := by
        rw [mul_assoc, ← Real.rpow_add hA]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hA hA1 h) (by positivity)

/-- `R^n ≤ 2^n ε^{-2 n b}`, if `A ≥ ε²`. -/
lemma radR_eps {b ε t : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) (hA2 : ε ^ 2 ≤ slopeA ε t) (n : ℕ) :
    radR b ε t ^ n ≤ 2 ^ n * ε ^ (-(2 * n * b)) := by
  refine (radR_pow hb hb1 hε ht n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h0 : 0 < ε ^ 2 := by have := hε.1; positivity
  calc slopeA ε t ^ (-(n * b)) ≤ (ε ^ 2) ^ (-(n * b)) :=
        Real.rpow_le_rpow_of_nonpos h0 hA2 (by have : 0 ≤ (n : ℝ) * b := by positivity
                                               linarith)
    _ = _ := by
        rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.1.le]; congr 1; push_cast; ring

lemma normY_add_le {k₁ k₂ : ℝ → ℝ} (hk : Measurable k₁) : normY (fun y => k₁ y + k₂ y) ≤ 2 * (normY k₁ + normY k₂) := by
  unfold normY
  have hm : Measurable fun y => ENNReal.ofReal 2 * ENNReal.ofReal (k₁ y ^ 2) := (hk.pow_const 2).ennreal_ofReal.const_mul _
  have h1 : (∫⁻ y, ENNReal.ofReal ((k₁ y + k₂ y) ^ 2)) ≤
      ENNReal.ofReal 2 * (∫⁻ y, ENNReal.ofReal (k₁ y ^ 2)) + ENNReal.ofReal 2 * ∫⁻ y, ENNReal.ofReal (k₂ y ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left hm]
    refine lintegral_mono fun y => ?_
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (k₁ y - k₂ y)])
  have h2 : (ENNReal.ofReal 2) ^ (1 / 2 : ℝ) ≤ 2 := by
    rw [ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.ofReal_ofNat 2]
    apply ENNReal.ofReal_le_ofReal
    calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  calc _ ≤ (ENNReal.ofReal 2 * (∫⁻ y, ENNReal.ofReal (k₁ y ^ 2)) + ENNReal.ofReal 2 * ∫⁻ y, ENNReal.ofReal (k₂ y ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h1 (by norm_num)
    _ ≤ (ENNReal.ofReal 2 * (∫⁻ y, ENNReal.ofReal (k₁ y ^ 2))) ^ (1 / 2 : ℝ) +
          (ENNReal.ofReal 2 * ∫⁻ y, ENNReal.ofReal (k₂ y ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
    _ ≤ _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_add]
        exact mul_le_mul' h2 le_rfl

variable {c : RefList} {δ₁ ε : ℝ} {J : Set ℝ} {R : Ref}

lemma slice_cont {k : ℝ → ℝ → ℝ} (hk : ContinuousOn (Function.uncurry k) (J ×ˢ univ)) {t : ℝ} (ht : t ∈ J) : Continuous (k t) :=
  continuousOn_univ.1 (hk.comp (f := fun y => (t, y)) (by fun_prop) fun y _ => ⟨ht, mem_univ _⟩)

lemma adm_ε (h : IsAdmRef c δ₁ ε J R) : ε ∈ Ioc (0 : ℝ) 1 := ⟨h.ε_pos, h.ε_le⟩

lemma continuousOn_rs (h : IsAdmRef c δ₁ ε J R) : ContinuousOn (Function.uncurry (R.rs ε)) (J ×ˢ univ) :=
  h.continuousOn_rr.add (h.continuousOn_a.mul ((slopeA_continuous ε).comp continuous_fst).continuousOn)

/-- `∫ (𝖺 A)² dy ≤ C A³`. -/
lemma normY_aA (h : IsAdmRef c δ₁ ε J R) (hc : c.Good) {t : ℝ} (ht : t ∈ J) :
    normY (fun y => R.a t y * slopeA ε t) ≤ ENNReal.ofReal ((1 + c.Cl 2) * slopeA ε t ^ (3 / 2 : ℝ)) := by
  have hA := slopeA_pos h.ε_pos t
  have hC2 := hc.Cl_nonneg 2
  have h1 := h.a_int t ht 2 (by norm_num)
  unfold normY
  have h2 : (∫⁻ y, ENNReal.ofReal ((R.a t y * slopeA ε t) ^ 2)) ≤ ENNReal.ofReal (((1 + c.Cl 2) * slopeA ε t ^ (3 / 2 : ℝ)) ^ 2) := by
    calc _ = ∫⁻ y, ENNReal.ofReal (slopeA ε t ^ 2) * ENNReal.ofReal (R.a t y ^ (2 : ℝ)) := by
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_two]; congr 1; ring
      _ = ENNReal.ofReal (slopeA ε t ^ 2) * ∫⁻ y, ENNReal.ofReal (R.a t y ^ (2 : ℝ)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (slopeA ε t ^ 2) * ENNReal.ofReal (c.Cl 2 * slopeA ε t ^ ((2 : ℝ) - 1)) := by gcongr
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have e1 : (slopeA ε t ^ (3 / 2 : ℝ)) ^ 2 = slopeA ε t ^ 3 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le, ← Real.rpow_natCast]; norm_num
          have e2 : slopeA ε t ^ ((2 : ℝ) - 1) = slopeA ε t := by norm_num
          rw [mul_pow, e1, e2]
          have : 0 < slopeA ε t ^ 3 := by positivity
          calc slopeA ε t ^ 2 * (c.Cl 2 * slopeA ε t) = c.Cl 2 * slopeA ε t ^ 3 := by ring
            _ ≤ _ := by gcongr; nlinarith
  calc _ ≤ (ENNReal.ofReal (((1 + c.Cl 2) * slopeA ε t ^ (3 / 2 : ℝ)) ^ 2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h2 (by norm_num)
    _ = _ := by
        have h0 : 0 ≤ (1 + c.Cl 2) * slopeA ε t ^ (3 / 2 : ℝ) := by positivity
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        congr 1
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq h0]

/-- The two cases for the supremum and the norm of `𝗋_*`, times `R⁶`. -/
lemma rs_bounds (h : IsAdmRef c δ₁ ε J R) (hc : c.Good) :
    ((∀ t ∈ J, ENNReal.ofReal (radR c.b ε t ^ 6) * supY (R.rs ε t) ≤
        ENNReal.ofReal (64 * (2 * c.C) * slopeA ε t ^ (6 / 5 : ℝ))) ∧
      ∀ t ∈ J, ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t) ≤
        ENNReal.ofReal (128 * (c.C + 1 + c.Cl 2) * slopeA ε t ^ (6 / 5 : ℝ))) ∨
    (RefH2 c.C c.ϖ ε J R ∧ (∀ t ∈ J, ENNReal.ofReal (radR c.b ε t ^ 6) * supY (R.rs ε t) ≤
        ENNReal.ofReal (64 * (2 * c.C) * slopeA ε t ^ (6 / 5 : ℝ)) + ENNReal.ofReal (64 * ε ^ (-(12 * c.b))) * supY (R.rr t)) ∧
      ∀ t ∈ J, ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t) ≤
        ENNReal.ofReal (128 * (c.C + 1 + c.Cl 2) * slopeA ε t ^ (6 / 5 : ℝ)) +
          2 * ENNReal.ofReal (64 * ε ^ (-(12 * c.b))) * normY (R.rr t)) := by
  have hε := adm_ε h
  obtain ⟨hb, hb4, -⟩ := b_bounds hc
  have hb1 : c.b ≤ 1 := by linarith
  have hC := hc.one_le_C
  have hC0 : 0 < c.C := by linarith
  have hC2 := hc.Cl_nonneg 2
  have hsup : ∀ t, supY (R.rs ε t) ≤ supY (R.rr t) + supY (fun y => R.a t y * slopeA ε t) := fun t => by
    refine iSup_le fun y => ?_
    calc _ ≤ ENNReal.ofReal (|R.rr t y| + |R.a t y * slopeA ε t|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
      _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add (le_iSup (fun y => ENNReal.ofReal |R.rr t y|) y)
          (le_iSup (fun y => ENNReal.ofReal |R.a t y * slopeA ε t|) y))
  have hsa : ∀ t ∈ J, ENNReal.ofReal (radR c.b ε t ^ 6) * supY (fun y => R.a t y * slopeA ε t) ≤
      ENNReal.ofReal (64 * c.C * slopeA ε t ^ (6 / 5 : ℝ)) := by
    intro t ht
    have hA := slopeA_pos hε.1 t
    have h1 : supY (fun y => R.a t y * slopeA ε t) ≤ ENNReal.ofReal (c.C * slopeA ε t ^ (2 : ℝ)) := by
      refine iSup_le fun y => ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg (mul_nonneg (h.a_nonneg t ht y) hA.le), Real.rpow_two]
      nlinarith [h.a_le t ht y]
    refine (mul_le_mul' le_rfl h1).trans ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (radR_pos hb hε (h.nonneg t ht)).le 6)]
    apply ENNReal.ofReal_le_ofReal
    have h2 := radR_mul hb hb1 hε (h.nonneg t ht) 6 (γ := 2) (γ' := 6 / 5) (by push_cast; linarith)
    calc _ = c.C * (radR c.b ε t ^ 6 * slopeA ε t ^ (2 : ℝ)) := by ring
      _ ≤ c.C * (2 ^ 6 * slopeA ε t ^ (6 / 5 : ℝ)) := by gcongr
      _ = _ := by ring
  have hnorm : ∀ t ∈ J, normY (R.rs ε t) ≤ 2 * (normY (R.rr t) + normY (fun y => R.a t y * slopeA ε t)) := fun t ht =>
    normY_add_le (slice_cont h.continuousOn_rr ht).measurable
  have hna : ∀ t ∈ J, ENNReal.ofReal (radR c.b ε t ^ 6) * normY (fun y => R.a t y * slopeA ε t) ≤
      ENNReal.ofReal (64 * (1 + c.Cl 2) * slopeA ε t ^ (6 / 5 : ℝ)) := by
    intro t ht
    refine (mul_le_mul' le_rfl (normY_aA h hc ht)).trans ?_
    rw [← ENNReal.ofReal_mul (pow_nonneg (radR_pos hb hε (h.nonneg t ht)).le 6)]
    apply ENNReal.ofReal_le_ofReal
    have h2 := radR_mul hb hb1 hε (h.nonneg t ht) 6 (γ := 3 / 2) (γ' := 6 / 5) (by push_cast; linarith)
    calc _ = (1 + c.Cl 2) * (radR c.b ε t ^ 6 * slopeA ε t ^ (3 / 2 : ℝ)) := by ring
      _ ≤ (1 + c.Cl 2) * (2 ^ 6 * slopeA ε t ^ (6 / 5 : ℝ)) := by gcongr
      _ = _ := by ring
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rcases h.cond with h1 | h1
  · refine Or.inl ⟨fun t ht => ?_, fun t ht => ?_⟩
    · have hA := slopeA_pos hε.1 t
      have e1 : ENNReal.ofReal (radR c.b ε t ^ 6) * supY (R.rr t) ≤ ENNReal.ofReal (64 * c.C * slopeA ε t ^ (6 / 5 : ℝ)) := by
        have h3 : supY (R.rr t) ≤ ENNReal.ofReal (c.C * slopeA ε t ^ (3 / 2 : ℝ)) :=
          iSup_le fun y => ENNReal.ofReal_le_ofReal (by rw [abs_of_nonneg (R.rr_nonneg _ _)]; exact h1.sup t ht y)
        refine (mul_le_mul' le_rfl h3).trans ?_
        rw [← ENNReal.ofReal_mul (pow_nonneg (radR_pos hb hε (h.nonneg t ht)).le 6)]
        apply ENNReal.ofReal_le_ofReal
        have h2 := radR_mul hb hb1 hε (h.nonneg t ht) 6 (γ := 3 / 2) (γ' := 6 / 5) (by push_cast; linarith)
        calc _ = c.C * (radR c.b ε t ^ 6 * slopeA ε t ^ (3 / 2 : ℝ)) := by ring
          _ ≤ c.C * (2 ^ 6 * slopeA ε t ^ (6 / 5 : ℝ)) := by gcongr
          _ = _ := by ring
      calc _ ≤ ENNReal.ofReal (radR c.b ε t ^ 6) * (supY (R.rr t) + supY (fun y => R.a t y * slopeA ε t)) := mul_le_mul' le_rfl (hsup t)
        _ ≤ _ := by
            rw [mul_add]
            refine (add_le_add e1 (hsa t ht)).trans ?_
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
    · have hA := slopeA_pos hε.1 t
      have e1 : ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rr t) ≤ ENNReal.ofReal (64 * c.C * slopeA ε t ^ (6 / 5 : ℝ)) := by
        refine (mul_le_mul' le_rfl (h1.norm t ht)).trans ?_
        rw [← ENNReal.ofReal_mul (pow_nonneg (radR_pos hb hε (h.nonneg t ht)).le 6)]
        apply ENNReal.ofReal_le_ofReal
        have h2 := radR_mul hb hb1 hε (h.nonneg t ht) 6 (γ := 5 / 4) (γ' := 6 / 5) (by push_cast; linarith)
        calc _ = c.C * (radR c.b ε t ^ 6 * slopeA ε t ^ (5 / 4 : ℝ)) := by ring
          _ ≤ c.C * (2 ^ 6 * slopeA ε t ^ (6 / 5 : ℝ)) := by gcongr
          _ = _ := by ring
      calc _ ≤ ENNReal.ofReal (radR c.b ε t ^ 6) * (2 * (normY (R.rr t) + normY (fun y => R.a t y * slopeA ε t))) :=
            mul_le_mul' le_rfl (hnorm t ht)
        _ = 2 * (ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rr t) +
              ENNReal.ofReal (radR c.b ε t ^ 6) * normY (fun y => R.a t y * slopeA ε t)) := by ring
        _ ≤ 2 * (ENNReal.ofReal (64 * c.C * slopeA ε t ^ (6 / 5 : ℝ)) + ENNReal.ofReal (64 * (1 + c.Cl 2) * slopeA ε t ^ (6 / 5 : ℝ))) :=
            mul_le_mul' le_rfl (add_le_add e1 (hna t ht))
        _ = _ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity), h2, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
  · have hA2 : ∀ t ∈ J, ε ^ 2 ≤ slopeA ε t := by
      intro t ht
      have h3 := h1.time t ht
      have h4 : (0 : ℝ) < max 1 (ε * t) := lt_of_lt_of_le one_pos (le_max_left _ _)
      have h5 : ε * t ≤ ε⁻¹ := by
        calc ε * t ≤ ε * (ε ^ 2)⁻¹ := mul_le_mul_of_nonneg_left h3 hε.1.le
          _ = ε⁻¹ := by have := hε.1.ne'; field_simp
      have h6 : max 1 (ε * t) ≤ ε⁻¹ := max_le ((one_le_inv₀ hε.1).mpr hε.2) h5
      unfold slopeA
      rw [le_div_iff₀ h4]
      calc ε ^ 2 * max 1 (ε * t) ≤ ε ^ 2 * ε⁻¹ := by gcongr
        _ = ε := by have := hε.1.ne'; field_simp
    have hR6 : ∀ t ∈ J, ENNReal.ofReal (radR c.b ε t ^ 6) ≤ ENNReal.ofReal (64 * ε ^ (-(12 * c.b))) := fun t ht => by
      apply ENNReal.ofReal_le_ofReal
      have := radR_eps hb hb1 hε (h.nonneg t ht) (hA2 t ht) 6
      calc _ ≤ _ := this
        _ = _ := by norm_num
    refine Or.inr ⟨h1, fun t ht => ?_, fun t ht => ?_⟩
    · have hA := slopeA_pos hε.1 t
      calc _ ≤ ENNReal.ofReal (radR c.b ε t ^ 6) * (supY (R.rr t) + supY (fun y => R.a t y * slopeA ε t)) := mul_le_mul' le_rfl (hsup t)
        _ ≤ _ := by
            rw [mul_add, add_comm]
            refine add_le_add ((hsa t ht).trans (ENNReal.ofReal_le_ofReal ?_)) (mul_le_mul' (hR6 t ht) le_rfl)
            have : 0 < slopeA ε t ^ (6 / 5 : ℝ) := by positivity
            nlinarith [mul_pos hC0 this]
    · have hA := slopeA_pos hε.1 t
      calc _ ≤ ENNReal.ofReal (radR c.b ε t ^ 6) * (2 * (normY (R.rr t) + normY (fun y => R.a t y * slopeA ε t))) :=
            mul_le_mul' le_rfl (hnorm t ht)
        _ = 2 * (ENNReal.ofReal (radR c.b ε t ^ 6) * normY (fun y => R.a t y * slopeA ε t)) +
              2 * ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rr t) := by ring
        _ ≤ 2 * ENNReal.ofReal (64 * (1 + c.Cl 2) * slopeA ε t ^ (6 / 5 : ℝ)) +
              2 * ENNReal.ofReal (64 * ε ^ (-(12 * c.b))) * normY (R.rr t) :=
            add_le_add (mul_le_mul' le_rfl (hna t ht)) (mul_le_mul' (mul_le_mul' le_rfl (hR6 t ht)) le_rfl)
        _ ≤ _ := by
            refine add_le_add ?_ le_rfl
            rw [h2, ← ENNReal.ofReal_mul (by norm_num)]
            apply ENNReal.ofReal_le_ofReal
            have : 0 < slopeA ε t ^ (6 / 5 : ℝ) := by positivity
            nlinarith [mul_pos hC0 this]

/-- (10.4), with explicit functions of the time. -/
lemma time_int (hc : c.Good) :
    ∃ C ≥ (1 : ℝ), ∀ (δ₁ ε : ℝ) (J : Set ℝ) (R : Ref), IsAdmRef c δ₁ ε J R →
      ∃ rs zs bs : ℝ → ℝ, Measurable rs ∧ Measurable zs ∧ Measurable bs ∧
        (∀ t ∈ J, ∀ y, ErrBounds R ε t y (rs t) (zs t) (bs t)) ∧
        (∫⁻ t in J, ENNReal.ofReal (slopeA ε t ^ (5 / 4 : ℝ) + radR c.b ε t ^ 6 * rs t)) ≤ ENNReal.ofReal (C * ε ^ (c.ϖ / 5)) ∧
        (∫⁻ t in J, ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t)) ≤ ENNReal.ofReal (C * ε ^ (c.ϖ / 5)) ∧
        (∫⁻ t in J, ENNReal.ofReal (zs t)) ≤ ENNReal.ofReal δ₁ ∧
        ((∀ t ∈ J, radR c.b ε t ^ 8 * bs t ≤ C * ε * slopeA ε t ^ (3 / 2 - 8 * c.b : ℝ)) ∨
          ((∀ t ∈ J, radR c.b ε t ^ 8 * bs t ≤ C * ε ^ (3 - 16 * c.b : ℝ)) ∧ ∀ t ∈ J, ε ^ 2 ≤ slopeA ε t)) := by
  obtain ⟨hb, hb4, hbϖ⟩ := b_bounds hc
  have hb1 : c.b ≤ 1 := by linarith
  have hC := hc.one_le_C
  have hC0 : 0 < c.C := by linarith
  have hC2 := hc.Cl_nonneg 2
  have hϖ := hc.ϖ_pos
  have hϖ1 := hc.ϖ_le
  set K₁ : ℝ := 6 * (1 + 128 * (c.C + 1 + c.Cl 2)) with hK₁
  set K : ℝ := K₁ + 128 * c.C + 256 * c.C ^ 2 with hK
  have hK₁1 : 1 ≤ K₁ := by rw [hK₁]; nlinarith
  refine ⟨K, by rw [hK]; nlinarith, fun δ₁ ε J R h => ?_⟩
  have hε := adm_ε h
  have hJm : MeasurableSet J := h.conn.measurableSet
  have hεϖ : 0 < ε ^ (c.ϖ / 5) := Real.rpow_pos_of_pos hε.1 _
  -- finite suprema
  have hsfin : ∀ t ∈ J, supY (R.rs ε t) ≠ ⊤ := fun t ht => by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := c.C + c.C)) (iSup_le fun y => ENNReal.ofReal_le_ofReal ?_)
    have h1 := h.a_nonneg t ht y
    have h2 := slopeA_pos hε.1 t
    have h3 : slopeA ε t ≤ 1 := (slopeA_le hε.1 t).trans hε.2
    have h4 := h.a_le t ht y
    unfold Ref.rs
    rw [abs_of_nonneg (add_nonneg (R.rr_nonneg _ _) (mul_nonneg h1 h2.le))]
    have h5 : R.a t y * slopeA ε t ≤ c.C := by
      calc _ ≤ R.a t y * 1 := by gcongr
        _ ≤ c.C := by nlinarith
    linarith [h.rr_le t ht y]
  have hzfin : ∀ t ∈ J, supY (R.r₀ t) ≠ ⊤ := fun t ht => by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := c.C * c.C)) (iSup_le fun y => ENNReal.ofReal_le_ofReal ?_)
    have h1 := h.slopes t ht y
    have h3 : slopeA ε t ≤ 1 := (slopeA_le hε.1 t).trans hε.2
    have h4 := h.a_le t ht y
    have h5 : R.a t y ≤ c.C := by nlinarith
    nlinarith [abs_nonneg (deriv (R.τ t) y), abs_nonneg (R.b t y)]
  set rs : ℝ → ℝ := fun t => (J.indicator (fun t => supY (R.rs ε t)) t).toReal with hrs
  set zs : ℝ → ℝ := fun t => (J.indicator (fun t => supY (R.r₀ t)) t).toReal with hzs
  have hrsm : Measurable rs := (IsAdmRef.measurable_supY hJm (continuousOn_rs h)).ennreal_toReal
  have hzsm : Measurable zs := (IsAdmRef.measurable_supY hJm (h.continuousOn_r₀ hc)).ennreal_toReal
  have hrsJ : ∀ t ∈ J, ENNReal.ofReal (rs t) = supY (R.rs ε t) := fun t ht => by
    simp only [hrs, indicator_of_mem ht]; exact ENNReal.ofReal_toReal (hsfin t ht)
  have hzsJ : ∀ t ∈ J, ENNReal.ofReal (zs t) = supY (R.r₀ t) := fun t ht => by
    simp only [hzs, indicator_of_mem ht]; exact ENNReal.ofReal_toReal (hzfin t ht)
  have hrs0 : ∀ t, 0 ≤ rs t := fun t => ENNReal.toReal_nonneg
  have hrsle : ∀ t ∈ J, ∀ y, R.rs ε t y ≤ rs t := fun t ht y => by
    have h1 : ENNReal.ofReal |R.rs ε t y| ≤ ENNReal.ofReal (rs t) := by
      rw [hrsJ t ht]; exact le_iSup (fun y => ENNReal.ofReal |R.rs ε t y|) y
    exact (le_abs_self _).trans ((ENNReal.ofReal_le_ofReal_iff (hrs0 t)).1 h1)
  have hzsle : ∀ t ∈ J, ∀ y, |R.r₀ t y| ≤ zs t := fun t ht y => by
    have h1 : ENNReal.ofReal |R.r₀ t y| ≤ ENNReal.ofReal (zs t) := by
      rw [hzsJ t ht]; exact le_iSup (fun y => ENNReal.ofReal |R.r₀ t y|) y
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1 h1
  -- the integral of the powers of `A`
  have hint : ∀ k : ℝ, 0 ≤ k → (∫⁻ t in J, ENNReal.ofReal (k * slopeA ε t ^ (6 / 5 : ℝ))) ≤ ENNReal.ofReal (6 * k * ε ^ (c.ϖ / 5)) := by
    intro k hk
    have h1 := slope_time hε.1 (γ := 6 / 5) (by norm_num) h.nonneg
    calc _ = ENNReal.ofReal k * ∫⁻ t in J, ENNReal.ofReal (slopeA ε t ^ (6 / 5 : ℝ)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun t => ENNReal.ofReal_mul hk
      _ ≤ _ := by
          refine (mul_le_mul' le_rfl h1).trans ?_
          rw [← ENNReal.ofReal_mul hk]
          apply ENNReal.ofReal_le_ofReal
          have h2 : ε ^ ((6 / 5 : ℝ) - 1) ≤ ε ^ (c.ϖ / 5) := Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by linarith)
          calc _ = 6 * k * ε ^ ((6 / 5 : ℝ) - 1) := by norm_num; ring
            _ ≤ _ := by gcongr
  have h54 : ∀ t, slopeA ε t ^ (5 / 4 : ℝ) ≤ slopeA ε t ^ (6 / 5 : ℝ) := fun t =>
    Real.rpow_le_rpow_of_exponent_ge (slopeA_pos hε.1 t) ((slopeA_le hε.1 t).trans hε.2) (by norm_num)
  have hA0 : ∀ t, 0 < slopeA ε t ^ (6 / 5 : ℝ) := fun t => Real.rpow_pos_of_pos (slopeA_pos hε.1 t) _
  have hA5 : ∀ t, 0 < slopeA ε t ^ (5 / 4 : ℝ) := fun t => Real.rpow_pos_of_pos (slopeA_pos hε.1 t) _
  have hsplit : ∀ t ∈ J, ENNReal.ofReal (slopeA ε t ^ (5 / 4 : ℝ) + radR c.b ε t ^ 6 * rs t) ≤
      ENNReal.ofReal (slopeA ε t ^ (6 / 5 : ℝ)) + ENNReal.ofReal (radR c.b ε t ^ 6) * supY (R.rs ε t) := fun t ht => by
    have hR0 : 0 ≤ radR c.b ε t ^ 6 := pow_nonneg (radR_pos hb hε (h.nonneg t ht)).le 6
    rw [ENNReal.ofReal_add (hA5 t).le (mul_nonneg hR0 (hrs0 t)), ENNReal.ofReal_mul hR0, hrsJ t ht]
    exact add_le_add (ENNReal.ofReal_le_ofReal (h54 t)) le_rfl
  have hmA : ∀ k : ℝ, Measurable fun t => ENNReal.ofReal (k * slopeA ε t ^ (6 / 5 : ℝ)) := fun k =>
    (((slopeA_continuous ε).measurable.pow_const _).const_mul k).ennreal_ofReal
  -- the integrals in the case (H2)
  have hH2 : ∀ X : ℝ≥0∞, X ≤ ENNReal.ofReal (c.C * ε ^ (c.ϖ / 2)) →
      2 * ENNReal.ofReal (64 * ε ^ (-(12 * c.b))) * X ≤ ENNReal.ofReal (128 * c.C * ε ^ (c.ϖ / 5)) := by
    intro X hX
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    refine (mul_le_mul' le_rfl hX).trans ?_
    have e0 : 0 < ε ^ (-(12 * c.b)) := Real.rpow_pos_of_pos hε.1 _
    rw [h2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have e1 : ε ^ (-(12 * c.b)) * ε ^ (c.ϖ / 2) ≤ ε ^ (c.ϖ / 5) := by
      rw [← Real.rpow_add hε.1]
      exact Real.rpow_le_rpow_of_exponent_ge hε.1 hε.2 (by linarith)
    calc _ = 128 * c.C * (ε ^ (-(12 * c.b)) * ε ^ (c.ϖ / 2)) := by ring
      _ ≤ _ := by gcongr
  have hbs := h.exists_bsup hc
  have hmain : (∫⁻ t in J, ENNReal.ofReal (slopeA ε t ^ (5 / 4 : ℝ) + radR c.b ε t ^ 6 * rs t)) ≤ ENNReal.ofReal (K * ε ^ (c.ϖ / 5)) ∧
      (∫⁻ t in J, ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t)) ≤ ENNReal.ofReal (K * ε ^ (c.ϖ / 5)) := by
    have g1 : ∀ t, ENNReal.ofReal (slopeA ε t ^ (6 / 5 : ℝ)) + ENNReal.ofReal (64 * (2 * c.C) * slopeA ε t ^ (6 / 5 : ℝ)) ≤
        ENNReal.ofReal ((1 + 128 * (c.C + 1 + c.Cl 2)) * slopeA ε t ^ (6 / 5 : ℝ)) := fun t => by
      have := hA0 t
      rw [← ENNReal.ofReal_add this.le (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [mul_nonneg hC2 this.le]
    have g2 : ∀ t, ENNReal.ofReal (128 * (c.C + 1 + c.Cl 2) * slopeA ε t ^ (6 / 5 : ℝ)) ≤
        ENNReal.ofReal ((1 + 128 * (c.C + 1 + c.Cl 2)) * slopeA ε t ^ (6 / 5 : ℝ)) := fun t => by
      have := hA0 t
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have g3 := hint (1 + 128 * (c.C + 1 + c.Cl 2)) (by positivity)
    have g4 : ENNReal.ofReal (6 * (1 + 128 * (c.C + 1 + c.Cl 2)) * ε ^ (c.ϖ / 5)) + ENNReal.ofReal (128 * c.C * ε ^ (c.ϖ / 5)) ≤
        ENNReal.ofReal (K * ε ^ (c.ϖ / 5)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [← add_mul, hK, hK₁]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hεϖ.le
    rcases rs_bounds h hc with ⟨s1, s2⟩ | ⟨hH, s1, s2⟩
    · constructor
      · refine le_trans (setLIntegral_mono' hJm fun t ht => (hsplit t ht).trans ((add_le_add le_rfl (s1 t ht)).trans (g1 t))) ?_
        exact g3.trans (le_self_add.trans g4)
      · exact le_trans (setLIntegral_mono' hJm fun t ht => (s2 t ht).trans (g2 t)) (g3.trans (le_self_add.trans g4))
    · have i1 : (∫⁻ t in J, supY (R.rr t)) ≤ ENNReal.ofReal (c.C * ε ^ (c.ϖ / 2)) :=
        (lintegral_mono fun t => le_self_add).trans hH.int
      have i2 : (∫⁻ t in J, normY (R.rr t)) ≤ ENNReal.ofReal (c.C * ε ^ (c.ϖ / 2)) :=
        (lintegral_mono fun t => le_add_self).trans hH.int
      set k₂ : ℝ≥0∞ := 2 * ENNReal.ofReal (64 * ε ^ (-(12 * c.b))) with hk₂
      have hk₂t : k₂ ≠ ⊤ := by rw [hk₂]; finiteness
      constructor
      · calc _ ≤ ∫⁻ t in J, (ENNReal.ofReal ((1 + 128 * (c.C + 1 + c.Cl 2)) * slopeA ε t ^ (6 / 5 : ℝ)) + k₂ * supY (R.rr t)) := by
              refine setLIntegral_mono' hJm fun t ht => (hsplit t ht).trans ((add_le_add le_rfl (s1 t ht)).trans ?_)
              rw [← add_assoc]
              refine add_le_add (g1 t) (mul_le_mul' ?_ le_rfl)
              rw [hk₂, two_mul]; exact le_self_add
          _ ≤ _ := by
              rw [lintegral_add_left (hmA _), lintegral_const_mul' _ _ hk₂t]
              exact (add_le_add g3 (hH2 _ i1)).trans g4
      · calc _ ≤ ∫⁻ t in J, (ENNReal.ofReal ((1 + 128 * (c.C + 1 + c.Cl 2)) * slopeA ε t ^ (6 / 5 : ℝ)) + k₂ * normY (R.rr t)) :=
              setLIntegral_mono' hJm fun t ht => (s2 t ht).trans (add_le_add (g2 t) le_rfl)
          _ ≤ _ := by
              rw [lintegral_add_left (hmA _), lintegral_const_mul' _ _ hk₂t]
              exact (add_le_add g3 (hH2 _ i2)).trans g4
  obtain ⟨m1, m2⟩ := hmain
  have hz : (∫⁻ t in J, ENNReal.ofReal (zs t)) ≤ ENNReal.ofReal δ₁ :=
    (le_of_eq (setLIntegral_congr_fun hJm hzsJ)).trans h.r₀_sup
  have hK256 : 256 * c.C ^ 2 ≤ K := by rw [hK]; nlinarith
  have hCC : c.C ≤ c.C ^ 2 := le_self_pow₀ hC (by norm_num)
  rcases hbs with hbs | ⟨hbs, hA2⟩
  · have hm : Measurable fun t => c.C ^ 2 * ε * slopeA ε t ^ (3 / 2 : ℝ) :=
      ((slopeA_continuous ε).measurable.pow_const _).const_mul _
    refine ⟨rs, zs, _, hrsm, hzsm, hm, fun t ht y => ⟨hrsle t ht y, hzsle t ht y, ?_, hbs t ht y⟩, m1, m2, hz, Or.inl fun t ht => ?_⟩
    · have := slopeA_pos hε.1 t
      have := hε.1
      positivity
    · have hA := slopeA_pos hε.1 t
      have h2 := radR_mul hb hb1 hε (h.nonneg t ht) 8 (γ := 3 / 2) (γ' := 3 / 2 - 8 * c.b) (by push_cast; linarith)
      have hA' : 0 < slopeA ε t ^ (3 / 2 - 8 * c.b : ℝ) := Real.rpow_pos_of_pos hA _
      have hε0 := hε.1
      calc _ = c.C ^ 2 * ε * (radR c.b ε t ^ 8 * slopeA ε t ^ (3 / 2 : ℝ)) := by ring
        _ ≤ c.C ^ 2 * ε * (2 ^ 8 * slopeA ε t ^ (3 / 2 - 8 * c.b : ℝ)) := by gcongr
        _ = 256 * c.C ^ 2 * (ε * slopeA ε t ^ (3 / 2 - 8 * c.b : ℝ)) := by ring
        _ ≤ K * (ε * slopeA ε t ^ (3 / 2 - 8 * c.b : ℝ)) := by gcongr
        _ = _ := by ring
  · refine ⟨rs, zs, fun _ => c.C * ε ^ 3, hrsm, hzsm, measurable_const, fun t ht y => ⟨hrsle t ht y, hzsle t ht y, ?_, hbs t ht y⟩,
      m1, m2, hz, Or.inr ⟨fun t ht => ?_, hA2⟩⟩
    · have := hε.1
      positivity
    · have h2 := radR_eps hb hb1 hε (h.nonneg t ht) (hA2 t ht) 8
      have hε0 := hε.1
      have h3 : ε ^ (-(2 * ((8 : ℕ) : ℝ) * c.b)) * ε ^ 3 = ε ^ (3 - 16 * c.b : ℝ) := by
        rw [← Real.rpow_natCast ε 3, ← Real.rpow_add hε0]; congr 1; push_cast; ring
      have h4 : 0 < ε ^ (3 - 16 * c.b : ℝ) := Real.rpow_pos_of_pos hε0 _
      calc _ ≤ 2 ^ 8 * ε ^ (-(2 * ((8 : ℕ) : ℝ) * c.b)) * (c.C * ε ^ 3) := by gcongr
        _ = 256 * c.C * (ε ^ (-(2 * ((8 : ℕ) : ℝ) * c.b)) * ε ^ 3) := by ring
        _ = 256 * c.C * ε ^ (3 - 16 * c.b : ℝ) := by rw [h3]
        _ ≤ _ := by gcongr; nlinarith

end TwoBal

end GasFollowsEuler
