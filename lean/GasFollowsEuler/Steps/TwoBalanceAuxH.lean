-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoBalanceAuxG

import Mathlib.Tactic

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy (Section 10.4): the integrals of the correction and of `𝖤₃` over `x`
-/

namespace GasFollowsEuler

namespace TwoBal

open MeasureTheory Set Filter BoltzmannRelaxation EntAux

open scoped ENNReal Topology

variable {c : RefList} {δ₁ ε p W t : ℝ} {J : Set ℝ} {R : Ref} {g : Phase → ℝ} {Yc : ℝ → ℝ}

/-- The norm of a power of the slope in `L²(dy)`. -/
lemma normY_apow (h : IsAdmRef c δ₁ ε J R) (hc : c.Good) (ht : t ∈ J) {k : ℝ} (hk : 0 ≤ k) (j : ℕ) (hj : 1 ≤ j) :
    normY (fun y => k * R.a t y ^ j) ≤ ENNReal.ofReal (k * (1 + c.Cl (2 * j)) * slopeA ε t ^ ((2 * j - 1) / 2 : ℝ)) := by
  have hA := slopeA_pos h.ε_pos t
  have hC2 := hc.Cl_nonneg (2 * j)
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 := h.a_int t ht (2 * j) (by linarith)
  have h0 : 0 ≤ k * (1 + c.Cl (2 * j)) * slopeA ε t ^ ((2 * j - 1) / 2 : ℝ) := by positivity
  unfold normY
  have h2 : (∫⁻ y, ENNReal.ofReal ((k * R.a t y ^ j) ^ 2)) ≤
      ENNReal.ofReal ((k * (1 + c.Cl (2 * j)) * slopeA ε t ^ ((2 * j - 1) / 2 : ℝ)) ^ 2) := by
    calc _ = ∫⁻ y, ENNReal.ofReal (k ^ 2) * ENNReal.ofReal (R.a t y ^ (2 * j : ℝ)) := by
          refine lintegral_congr fun y => ?_
          rw [← ENNReal.ofReal_mul (by positivity), mul_pow, ← pow_mul,
            show R.a t y ^ (2 * j : ℝ) = R.a t y ^ (j * 2) by rw [← Real.rpow_natCast]; congr 1; push_cast; ring]
      _ = ENNReal.ofReal (k ^ 2) * ∫⁻ y, ENNReal.ofReal (R.a t y ^ (2 * j : ℝ)) := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (k ^ 2) * ENNReal.ofReal (c.Cl (2 * j) * slopeA ε t ^ ((2 * j : ℝ) - 1)) := by gcongr
      _ ≤ _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have e1 : (slopeA ε t ^ ((2 * j - 1) / 2 : ℝ)) ^ 2 = slopeA ε t ^ ((2 * j : ℝ) - 1) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hA.le]; congr 1; push_cast; ring
          rw [mul_pow, mul_pow, e1]
          have : 0 < slopeA ε t ^ ((2 * j : ℝ) - 1) := by positivity
          calc _ = k ^ 2 * c.Cl (2 * j) * slopeA ε t ^ ((2 * j : ℝ) - 1) := by ring
            _ ≤ _ := by gcongr; nlinarith
  calc _ ≤ (ENNReal.ofReal ((k * (1 + c.Cl (2 * j)) * slopeA ε t ^ ((2 * j - 1) / 2 : ℝ)) ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h2 (by norm_num)
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        congr 1
        rw [← Real.sqrt_eq_rpow, Real.sqrt_sq h0]

lemma a_int_nat (h : IsAdmRef c δ₁ ε J R) (ht : t ∈ J) (l : ℕ) (hl : 1 ≤ l) :
    (∫⁻ y, ENNReal.ofReal (R.a t y ^ l)) ≤ ENNReal.ofReal (c.Cl l * slopeA ε t ^ (l - 1)) := by
  have h1 := h.a_int t ht l (by exact_mod_cast hl)
  have e1 : ∀ x : ℝ, x ^ (l : ℝ) = x ^ l := fun x => Real.rpow_natCast x l
  have e2 : slopeA ε t ^ ((l : ℝ) - 1) = slopeA ε t ^ (l - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hl]; norm_num
  simpa only [e1, e2] using h1

lemma slice_meas_a (h : IsAdmRef c δ₁ ε J R) (ht : t ∈ J) : Measurable (R.a t) := (slice_cont h.continuousOn_a ht).measurable

lemma slice_meas_rs (h : IsAdmRef c δ₁ ε J R) (ht : t ∈ J) : Measurable (R.rs ε t) :=
  (slice_cont (continuousOn_rs h) ht).measurable

/-- The integral of the correction over a part of the line. -/
lemma corr_space (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄)
    {δ₂ : ℝ} (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) :
    ∃ ε₁ ∈ Ioc (0 : ℝ) 1, ∃ C ≥ (1 : ℝ), ∀ {δ₁ ε p W t : ℝ} {J : Set ℝ} {R : Ref} {g : Phase → ℝ} {Yc : ℝ → ℝ},
      TS c δ₁ ε J R p W t g Yc → ε ≤ ε₁ → ∀ (S : Set ℝ) (E : ℝ), 1 ≤ E →
        (∫⁻ x in S, ENNReal.ofReal (eX R t g Yc x)) ≤ ENNReal.ofReal (c.m⁻¹ * E) →
          (∫⁻ x in S, ENNReal.ofReal |∫ v, g (x, v) * phiII R χ₁ χ₄ δ₂ c.b ε t (Yc x) v|) ≤
            ENNReal.ofReal (C * ε ^ (1 / 4 : ℝ) * E) := by
  obtain ⟨hb, hb4, -⟩ := b_bounds hc
  have hb1 : c.b ≤ 1 := by linarith
  obtain ⟨κ₀, hκ, K, hK, hbox⟩ := near_box hc
  obtain ⟨ε₁, hε₁, C, hC, hpt⟩ := phi_point hc h₁ h₄ hδ hκ
  have hm := hc.m_pos
  have hmi : 1 ≤ c.m⁻¹ := (one_le_inv₀ hm).2 hc.m_le
  have hC1 := hc.Cl_nonneg 1
  have hC2 := hc.Cl_nonneg 2
  have hK0 : 0 ≤ K := by linarith
  refine ⟨ε₁, hε₁, C * (Real.sqrt K * (2 * (1 + c.Cl 2)) * c.m⁻¹ + K * c.Cl 1 + 8 * c.m⁻¹ + 1), ?_,
    fun {δ₁ ε p W t J R g Yc} h hε S E hE hES => ?_⟩
  · have : 0 ≤ Real.sqrt K * (2 * (1 + c.Cl 2)) * c.m⁻¹ + K * c.Cl 1 + 8 * c.m⁻¹ := by positivity
    nlinarith
  have hεI := h.εI
  have ht0 := h.adm.nonneg t h.mem
  have hA := slopeA_pos hεI.1 t
  have hAε := slopeA_le hεI.1 t
  have hR1 := one_le_radR hb hεI ht0
  have hR0 : 0 < radR c.b ε t := by linarith
  have hε4 : 0 < ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hεI.1 _
  have hε0 : 0 < ε := hεI.1
  have hE' : 1 ≤ c.m⁻¹ * E := one_le_mul_of_one_le_of_one_le hmi hE
  have hE0 : 0 ≤ c.m⁻¹ * E := by linarith
  set k : ℝ → ℝ := fun y => radR c.b ε t * R.a t y ^ 1 with hk
  have hkm : Measurable k := ((slice_meas_a h.adm h.mem).pow_const 1).const_mul _
  set T1 : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.sqrt (K * rhoX g x) * (|k (Yc x)| * Real.sqrt (eX R t g Yc x))) with hT1
  set T2 : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (K * rhoX g x) * ENNReal.ofReal (R.a t (Yc x) ^ 1) with hT2
  set T3 : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (eX R t g Yc x) with hT3
  have m1 : Measurable T1 := ((Real.continuous_sqrt.measurable.comp (h.rho_meas.const_mul K)).mul
    ((continuous_abs.measurable.comp (hkm.comp h.y_meas)).mul (Real.continuous_sqrt.measurable.comp h.e_meas))).ennreal_ofReal
  have m2 : Measurable T2 := (h.rho_meas.const_mul K).ennreal_ofReal.mul
    (((slice_meas_a h.adm h.mem).comp h.y_meas).pow_const 1).ennreal_ofReal
  have hle : ∀ᵐ x : ℝ, ENNReal.ofReal |∫ v, g (x, v) * phiII R χ₁ χ₄ δ₂ c.b ε t (Yc x) v| ≤
      ENNReal.ofReal C * (T1 x + (ENNReal.ofReal (ε ^ (1 / 4 : ℝ)) * T2 x + ENNReal.ofReal (slopeA ε t * radR c.b ε t ^ 3) * T3 x)) := by
    filter_upwards [h.fin, h.e_ae] with x hx hex
    obtain ⟨p1, p2⟩ := hpt ε R t (Yc x) (h.admAt _) hε _ hx
    have ha := h.adm.a_nonneg t h.mem (Yc x)
    have he0 := hex.1
    have hρ0 := h.rho_nonneg x
    have hs0 := Real.sqrt_nonneg (eX R t g Yc x)
    rcases le_or_gt (eX R t g Yc x) κ₀ with hn | hn
    · have hρ : 1 ≤ K * rhoX g x := by
        have h3 := (hbox ε R t (Yc x) (h.admAt _) _ hx hn).1
        calc (1 : ℝ) = K * K⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 hK0
      have hsρ : 1 ≤ Real.sqrt (K * rhoX g x) := Real.one_le_sqrt.2 hρ
      have hkx : |k (Yc x)| = R.a t (Yc x) * radR c.b ε t := by
        simp only [hk, pow_one]; rw [abs_of_nonneg (by positivity)]; ring
      have p1' := p1 hn
      calc _ ≤ ENNReal.ofReal (C * (Real.sqrt (K * rhoX g x) * (|k (Yc x)| * Real.sqrt (eX R t g Yc x)) +
            ε ^ (1 / 4 : ℝ) * (K * rhoX g x * R.a t (Yc x) ^ 1))) := by
            apply ENNReal.ofReal_le_ofReal
            refine p1'.trans ?_
            rw [hkx, pow_one]
            change C * (R.a t (Yc x) * radR c.b ε t) * Real.sqrt (eX R t g Yc x) + _ ≤ _
            have e1 : R.a t (Yc x) * radR c.b ε t * Real.sqrt (eX R t g Yc x) ≤
                Real.sqrt (K * rhoX g x) * (R.a t (Yc x) * radR c.b ε t * Real.sqrt (eX R t g Yc x)) :=
              le_mul_of_one_le_left (by positivity) hsρ
            have e2 : R.a t (Yc x) * ε ^ (1 / 4 : ℝ) ≤ ε ^ (1 / 4 : ℝ) * (K * rhoX g x * R.a t (Yc x)) := by
              rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left ha hρ) hε4.le
            calc _ = C * (R.a t (Yc x) * radR c.b ε t * Real.sqrt (eX R t g Yc x) + R.a t (Yc x) * ε ^ (1 / 4 : ℝ)) := by ring
              _ ≤ _ := by gcongr
        _ ≤ _ := by
            have n0 : 0 ≤ K * rhoX g x := mul_nonneg hK0 hρ0
            have n1 : 0 ≤ ε ^ (1 / 4 : ℝ) * (K * rhoX g x * R.a t (Yc x) ^ 1) := mul_nonneg hε4.le (mul_nonneg n0 (pow_nonneg ha 1))
            rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_add (by positivity) n1,
              ENNReal.ofReal_mul (p := ε ^ (1 / 4 : ℝ)) hε4.le, ENNReal.ofReal_mul (p := K * rhoX g x) n0]
            exact mul_le_mul' le_rfl (add_le_add le_rfl le_self_add)
    · have p2' := p2 hn
      calc _ ≤ ENNReal.ofReal (C * (slopeA ε t * radR c.b ε t ^ 3 * eX R t g Yc x)) :=
            ENNReal.ofReal_le_ofReal (p2'.trans (le_of_eq (mul_assoc _ _ _)))
        _ ≤ _ := by
            rw [ENNReal.ofReal_mul (by linarith), ENNReal.ofReal_mul (p := slopeA ε t * radR c.b ε t ^ 3) (by positivity)]
            exact mul_le_mul' le_rfl (le_add_left le_add_self)
  have i1 : (∫⁻ x in S, T1 x) ≤ ENNReal.ofReal (Real.sqrt K * (2 * (1 + c.Cl 2)) * c.m⁻¹ * (ε ^ (1 / 4 : ℝ) * E)) := by
    refine (h.cs hK0 hkm S hE0 hES).trans ?_
    have h2 := normY_apow h.adm hc h.mem hR0.le 1 le_rfl
    refine (mul_le_mul' (mul_le_mul' le_rfl h2) le_rfl).trans ?_
    have hC2' := hc.Cl_nonneg (2 * ((1 : ℕ) : ℝ))
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg hR0.le (by linarith)) (Real.rpow_nonneg hA.le _)))]
    apply ENNReal.ofReal_le_ofReal
    have e1 : radR c.b ε t * slopeA ε t ^ (1 / 2 : ℝ) ≤ 2 * ε ^ (1 / 4 : ℝ) := by
      have h3 := radR_mul hb hb1 hεI ht0 1 (γ := 1 / 2) (γ' := 1 / 4) (by push_cast; linarith)
      rw [pow_one, pow_one] at h3
      refine h3.trans ?_
      have := Real.rpow_le_rpow hA.le hAε (by norm_num : (0 : ℝ) ≤ 1 / 4)
      linarith
    have e2 : Real.sqrt (c.m⁻¹ * E) ≤ c.m⁻¹ * E := Real.sqrt_le_iff.2 ⟨hE0, by nlinarith⟩
    push_cast
    norm_num
    have e3 : (0 : ℝ) ≤ 1 + c.Cl 2 := by linarith
    calc Real.sqrt K * (radR c.b ε t * (1 + c.Cl 2) * slopeA ε t ^ (1 / 2 : ℝ)) * Real.sqrt (c.m⁻¹ * E)
        = Real.sqrt K * (1 + c.Cl 2) * (radR c.b ε t * slopeA ε t ^ (1 / 2 : ℝ)) * Real.sqrt (c.m⁻¹ * E) := by ring
      _ ≤ Real.sqrt K * (1 + c.Cl 2) * (2 * ε ^ (1 / 4 : ℝ)) * (c.m⁻¹ * E) := by gcongr
      _ = _ := by ring
  have i2 : (∫⁻ x in S, T2 x) ≤ ENNReal.ofReal (K * c.Cl 1) := by
    refine (h.near_int hK0 (fun y => ENNReal.ofReal (R.a t y ^ 1)) S).trans ?_
    rw [ENNReal.ofReal_mul hK0]
    refine mul_le_mul' le_rfl ((a_int_nat h.adm h.mem 1 le_rfl).trans (le_of_eq ?_))
    simp
  have i3 : ENNReal.ofReal (slopeA ε t * radR c.b ε t ^ 3) * (∫⁻ x in S, T3 x) ≤ ENNReal.ofReal (8 * c.m⁻¹ * (ε ^ (1 / 4 : ℝ) * E)) := by
    refine (mul_le_mul' le_rfl hES).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h3 := radR_mul hb hb1 hεI ht0 3 (γ := 1) (γ' := 1 / 4) (by push_cast; linarith)
    rw [Real.rpow_one] at h3
    have h4 := Real.rpow_le_rpow hA.le hAε (by norm_num : (0 : ℝ) ≤ 1 / 4)
    calc _ = radR c.b ε t ^ 3 * slopeA ε t * (c.m⁻¹ * E) := by ring
      _ ≤ 2 ^ 3 * slopeA ε t ^ (1 / 4 : ℝ) * (c.m⁻¹ * E) := by gcongr
      _ ≤ 2 ^ 3 * ε ^ (1 / 4 : ℝ) * (c.m⁻¹ * E) := by gcongr
      _ = _ := by ring
  refine (lintegral_mono_ae (ae_restrict_of_ae hle)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m1, lintegral_add_left (m2.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (add_le_add i1 (add_le_add (mul_le_mul' le_rfl i2) i3))).trans ?_
  rw [← ENNReal.ofReal_mul hε4.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by linarith)]
  apply ENNReal.ofReal_le_ofReal
  have e4 : ε ^ (1 / 4 : ℝ) * (K * c.Cl 1) ≤ K * c.Cl 1 * (ε ^ (1 / 4 : ℝ) * E) := by
    have : 0 ≤ K * c.Cl 1 * ε ^ (1 / 4 : ℝ) := by positivity
    nlinarith
  have e5 : 0 ≤ ε ^ (1 / 4 : ℝ) * E := by positivity
  calc _ ≤ C * (Real.sqrt K * (2 * (1 + c.Cl 2)) * c.m⁻¹ * (ε ^ (1 / 4 : ℝ) * E) + (K * c.Cl 1 * (ε ^ (1 / 4 : ℝ) * E) +
          8 * c.m⁻¹ * (ε ^ (1 / 4 : ℝ) * E))) := by gcongr
    _ ≤ C * ((Real.sqrt K * (2 * (1 + c.Cl 2)) * c.m⁻¹ + K * c.Cl 1 + 8 * c.m⁻¹ + 1) * (ε ^ (1 / 4 : ℝ) * E)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        nlinarith
    _ = _ := by ring

/-- The integral of `𝖤₃` over a part of the line. -/
lemma three_space (hc : c.Good) :
    ∃ κ₁ ∈ Ioc (0 : ℝ) 1, ∀ κ₀ ∈ Ioc 0 κ₁, ∃ C ≥ (1 : ℝ), ∀ {δ₁ ε p W t : ℝ} {J : Set ℝ} {R : Ref} {g : Phase → ℝ} {Yc : ℝ → ℝ},
      TS c δ₁ ε J R p W t g Yc → ∀ (S : Set ℝ) (E rs : ℝ), 1 ≤ E →
        (∫⁻ x in S, ENNReal.ofReal (eX R t g Yc x)) ≤ ENNReal.ofReal (c.m⁻¹ * E) → (∀ y', R.rs ε t y' ≤ rs) →
        (∫⁻ x in S, ENNReal.ofReal (errThree κ₀ R c.b ε t (Yc x) (fun v => g (x, v)))) ≤
          ENNReal.ofReal C * ((ENNReal.ofReal (radR c.b ε t ^ 6 * slopeA ε t ^ (3 / 2 : ℝ)) + normY (R.rs ε t) + normY (R.r₀ t)) *
              ENNReal.ofReal (Real.sqrt E) +
            ENNReal.ofReal (radR c.b ε t ^ 12 * slopeA ε t ^ 2) + ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t) ^ 2 +
            ENNReal.ofReal (radR c.b ε t ^ 3 * rs)) := by
  obtain ⟨hb, hb4, -⟩ := b_bounds hc
  obtain ⟨κ₁, hκ₁, K, hK, hbox⟩ := near_box hc
  have hm := hc.m_pos
  have hC := hc.one_le_C
  have hC1 := hc.Cl_nonneg 1
  have hC3 := hc.Cl_nonneg 3
  have hC4 := hc.Cl_nonneg 4
  have hK0 : 0 ≤ K := by linarith
  set N : ℝ := Real.sqrt K * Real.sqrt c.m⁻¹ with hN
  have hN0 : 0 ≤ N := by positivity
  set M : ℝ := 1 + N * (1 + c.Cl 4) + K * (c.Cl 3 + 2 * c.Cl 1 + c.C + 1) + K * c.Cl 1 with hM
  have hM1 : 1 ≤ M := by
    have : 0 ≤ N * (1 + c.Cl 4) + K * (c.Cl 3 + 2 * c.Cl 1 + c.C + 1) + K * c.Cl 1 := by positivity
    linarith
  refine ⟨κ₁, hκ₁, fun κ₀ hκ₀ => ⟨M, hM1, fun {δ₁ ε p W t J R g Yc} h S E rs hE hES hrs => ?_⟩⟩
  have hεI := h.εI
  have ht0 := h.adm.nonneg t h.mem
  have hA := slopeA_pos hεI.1 t
  have hA1 : slopeA ε t ≤ 1 := (slopeA_le hεI.1 t).trans hεI.2
  have hR1 := one_le_radR hb hεI ht0
  have hR0 : 0 < radR c.b ε t := by linarith
  have hE0 : 0 ≤ c.m⁻¹ * E := by positivity
  have hrsy : ∀ y', 0 ≤ R.rs ε t y' := fun y' => add_nonneg (R.rr_nonneg _ _) (mul_nonneg (h.adm.a_nonneg t h.mem y') hA.le)
  have hrs0 : 0 ≤ rs := (hrsy 0).trans (hrs 0)
  have mA := slice_meas_a h.adm h.mem
  have mrs := slice_meas_rs h.adm h.mem
  have mr0 : Measurable (R.r₀ t) := (slice_cont (h.adm.continuousOn_r₀ hc) h.mem).measurable
  -- the functions
  set k1 : ℝ → ℝ := fun y => radR c.b ε t ^ 6 * R.a t y ^ 2 with hk1
  have mk1 : Measurable k1 := (mA.pow_const 2).const_mul _
  set T : (ℝ → ℝ) → ℝ → ℝ≥0∞ := fun k x => ENNReal.ofReal (Real.sqrt (K * rhoX g x) * (|k (Yc x)| * Real.sqrt (eX R t g Yc x))) with hT
  have mT : ∀ k : ℝ → ℝ, Measurable k → Measurable (T k) := fun k hk =>
    ((Real.continuous_sqrt.measurable.comp (h.rho_meas.const_mul K)).mul
      ((continuous_abs.measurable.comp (hk.comp h.y_meas)).mul (Real.continuous_sqrt.measurable.comp h.e_meas))).ennreal_ofReal
  set G : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (radR c.b ε t ^ 12) * ENNReal.ofReal (R.a t y ^ 3) +
    (ENNReal.ofReal (radR c.b ε t ^ 6) * ENNReal.ofReal (R.rs ε t y ^ 2) +
      (ENNReal.ofReal (radR c.b ε t ^ 3 * rs + slopeA ε t ^ 2) * ENNReal.ofReal (R.a t y ^ 1) +
        ENNReal.ofReal (slopeA ε t ^ 2) * ENNReal.ofReal (R.rs ε t y))) with hG
  have hle : ∀ᵐ x : ℝ, ENNReal.ofReal (errThree κ₀ R c.b ε t (Yc x) (fun v => g (x, v))) ≤
      T k1 x + (T (R.rs ε t) x + (T (R.r₀ t) x + ENNReal.ofReal (K * rhoX g x) * G (Yc x))) := by
    filter_upwards [h.fin, h.e_ae] with x hx hex
    unfold errThree
    split_ifs with hn
    · have hn' : NearWave κ₁ R t (Yc x) fun v => g (x, v) := le_trans hn hκ₀.2
      have hρ : 1 ≤ K * rhoX g x := by
        have h3 := (hbox ε R t (Yc x) (h.admAt _) _ hx hn').1
        calc (1 : ℝ) = K * K⁻¹ := (mul_inv_cancel₀ (by linarith)).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 hK0
      have hsρ : 1 ≤ Real.sqrt (K * rhoX g x) := Real.one_le_sqrt.2 hρ
      have ha := h.adm.a_nonneg t h.mem (Yc x)
      have hs0 := Real.sqrt_nonneg (eX R t g Yc x)
      have hsy := hrsy (Yc x)
      have hsle := hrs (Yc x)
      have hTk : ∀ k : ℝ → ℝ, ENNReal.ofReal (|k (Yc x)| * Real.sqrt (eX R t g Yc x)) ≤ T k x := fun k =>
        ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) hsρ)
      have hGx : ENNReal.ofReal (R.a t (Yc x) ^ 3 * radR c.b ε t ^ 12 + R.rs ε t (Yc x) ^ 2 * radR c.b ε t ^ 6 +
          R.rs ε t (Yc x) * R.a t (Yc x) * radR c.b ε t ^ 3 + slopeA ε t ^ 2 * (R.a t (Yc x) + R.rs ε t (Yc x))) ≤
          ENNReal.ofReal (K * rhoX g x) * G (Yc x) := by
        have h5 : ENNReal.ofReal (R.a t (Yc x) ^ 3 * radR c.b ε t ^ 12 + R.rs ε t (Yc x) ^ 2 * radR c.b ε t ^ 6 +
          R.rs ε t (Yc x) * R.a t (Yc x) * radR c.b ε t ^ 3 + slopeA ε t ^ 2 * (R.a t (Yc x) + R.rs ε t (Yc x))) ≤ G (Yc x) := by
          simp only [hG]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have h6 : R.rs ε t (Yc x) * R.a t (Yc x) * radR c.b ε t ^ 3 ≤ rs * R.a t (Yc x) * radR c.b ε t ^ 3 := by gcongr
          rw [pow_one]
          nlinarith
        refine h5.trans (le_mul_of_one_le_left (zero_le) ?_)
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hρ
      calc _ = ENNReal.ofReal (|k1 (Yc x)| * Real.sqrt (eX R t g Yc x) + (|R.rs ε t (Yc x)| * Real.sqrt (eX R t g Yc x) +
            (|R.r₀ t (Yc x)| * Real.sqrt (eX R t g Yc x) + (R.a t (Yc x) ^ 3 * radR c.b ε t ^ 12 + R.rs ε t (Yc x) ^ 2 * radR c.b ε t ^ 6 +
              R.rs ε t (Yc x) * R.a t (Yc x) * radR c.b ε t ^ 3 + slopeA ε t ^ 2 * (R.a t (Yc x) + R.rs ε t (Yc x)))))) := by
            congr 1
            rw [abs_of_nonneg hsy, show |k1 (Yc x)| = R.a t (Yc x) ^ 2 * radR c.b ε t ^ 6 by
              simp only [hk1]; rw [abs_of_nonneg (by positivity)]; ring]
            change (R.a t (Yc x) ^ 2 * radR c.b ε t ^ 6 + R.rs ε t (Yc x) + |R.r₀ t (Yc x)|) * Real.sqrt (eX R t g Yc x) + _ + _ + _ + _ = _
            ring
        _ ≤ _ := by
            refine ENNReal.ofReal_add_le.trans (add_le_add (hTk k1) (ENNReal.ofReal_add_le.trans (add_le_add (hTk _)
              (ENNReal.ofReal_add_le.trans (add_le_add (hTk _) hGx)))))
    · simp
  have hcs : ∀ k : ℝ → ℝ, Measurable k → (∫⁻ x in S, T k x) ≤ ENNReal.ofReal N * (normY k * ENNReal.ofReal (Real.sqrt E)) := by
    intro k hk
    refine (h.cs hK0 hk S hE0 hES).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), ENNReal.ofReal_mul (Real.sqrt_nonneg _), hN, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    ring
  have hGint : (∫⁻ y, G y) ≤ ENNReal.ofReal (radR c.b ε t ^ 12) * ENNReal.ofReal (c.Cl 3 * slopeA ε t ^ 2) +
      (ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t) ^ 2 +
        (ENNReal.ofReal (radR c.b ε t ^ 3 * rs + slopeA ε t ^ 2) * ENNReal.ofReal (c.Cl 1) +
          ENNReal.ofReal (slopeA ε t ^ 2) * ENNReal.ofReal (c.C + c.Cl 1))) := by
    have n1 : Measurable fun y => ENNReal.ofReal (radR c.b ε t ^ 12) * ENNReal.ofReal (R.a t y ^ 3) :=
      (mA.pow_const 3).ennreal_ofReal.const_mul _
    have n2 : Measurable fun y => ENNReal.ofReal (radR c.b ε t ^ 6) * ENNReal.ofReal (R.rs ε t y ^ 2) :=
      (mrs.pow_const 2).ennreal_ofReal.const_mul _
    have n3 : Measurable fun y => ENNReal.ofReal (radR c.b ε t ^ 3 * rs + slopeA ε t ^ 2) * ENNReal.ofReal (R.a t y ^ 1) :=
      (mA.pow_const 1).ennreal_ofReal.const_mul _
    simp only [hG]
    rw [lintegral_add_left n1, lintegral_add_left n2, lintegral_add_left n3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have q1 := a_int_nat h.adm h.mem 3 (by norm_num)
    have q2 : (∫⁻ y, ENNReal.ofReal (R.rs ε t y ^ 2)) = normY (R.rs ε t) ^ 2 := by
      unfold normY
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    have q3 := a_int_nat h.adm h.mem 1 le_rfl
    simp only [Nat.cast_one, le_refl, tsub_eq_zero_of_le, pow_zero, mul_one] at q3
    have q4 : (∫⁻ y, ENNReal.ofReal (R.rs ε t y)) ≤ ENNReal.ofReal (c.C + c.Cl 1) := by
      calc _ ≤ ∫⁻ y, (ENNReal.ofReal (R.rr t y) + ENNReal.ofReal (R.a t y ^ 1)) := by
            refine lintegral_mono fun y => ?_
            rw [← ENNReal.ofReal_add (R.rr_nonneg _ _) (pow_nonneg (h.adm.a_nonneg t h.mem y) 1)]
            apply ENNReal.ofReal_le_ofReal
            unfold Ref.rs
            rw [pow_one]
            have := mul_le_of_le_one_right (h.adm.a_nonneg t h.mem y) hA1
            linarith
        _ ≤ _ := by
            rw [lintegral_add_right _ (mA.pow_const 1).ennreal_ofReal, ENNReal.ofReal_add (by linarith) hC1]
            exact add_le_add (h.adm.rr_int t h.mem) q3
    have q1' : (∫⁻ y, ENNReal.ofReal (R.a t y ^ 3)) ≤ ENNReal.ofReal (c.Cl 3 * slopeA ε t ^ 2) := by simpa using q1
    rw [q2]
    gcongr
  refine (lintegral_mono_ae (ae_restrict_of_ae hle)).trans ?_
  rw [lintegral_add_left (mT _ mk1), lintegral_add_left (mT _ mrs), lintegral_add_left (mT _ mr0)]
  have w1 : normY k1 ≤ ENNReal.ofReal (1 + c.Cl 4) * ENNReal.ofReal (radR c.b ε t ^ 6 * slopeA ε t ^ (3 / 2 : ℝ)) := by
    refine (normY_apow h.adm hc h.mem (by positivity : 0 ≤ radR c.b ε t ^ 6) 2 (by norm_num)).trans ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq
    norm_num
    ring
  set Es : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt E) with hEs
  set X1 := ENNReal.ofReal (radR c.b ε t ^ 6 * slopeA ε t ^ (3 / 2 : ℝ)) with hX1
  set X4 := ENNReal.ofReal (radR c.b ε t ^ 12 * slopeA ε t ^ 2) with hX4
  set X5 := ENNReal.ofReal (radR c.b ε t ^ 6) * normY (R.rs ε t) ^ 2 with hX5
  set X6 := ENNReal.ofReal (radR c.b ε t ^ 3 * rs) with hX6
  have hNM : ENNReal.ofReal N ≤ ENNReal.ofReal M := by
    apply ENNReal.ofReal_le_ofReal
    have : 0 ≤ N * c.Cl 4 + K * (c.Cl 3 + 2 * c.Cl 1 + c.C + 1) + K * c.Cl 1 := by positivity
    rw [hM]; linarith
  have b1 : (∫⁻ x in S, T k1 x) ≤ ENNReal.ofReal M * (X1 * Es) := by
    refine (hcs k1 mk1).trans ?_
    calc _ ≤ ENNReal.ofReal N * ((ENNReal.ofReal (1 + c.Cl 4) * X1) * Es) := by gcongr
      _ = (ENNReal.ofReal N * ENNReal.ofReal (1 + c.Cl 4)) * (X1 * Es) := by ring
      _ ≤ _ := by
          refine mul_le_mul' ?_ le_rfl
          rw [← ENNReal.ofReal_mul hN0]
          apply ENNReal.ofReal_le_ofReal
          have : 0 ≤ K * (c.Cl 3 + 2 * c.Cl 1 + c.C + 1) + K * c.Cl 1 := by positivity
          rw [hM]; linarith
  have b2 : (∫⁻ x in S, T (R.rs ε t) x) ≤ ENNReal.ofReal M * (normY (R.rs ε t) * Es) :=
    (hcs _ mrs).trans (mul_le_mul' hNM le_rfl)
  have b3 : (∫⁻ x in S, T (R.r₀ t) x) ≤ ENNReal.ofReal M * (normY (R.r₀ t) * Es) :=
    (hcs _ mr0).trans (mul_le_mul' hNM le_rfl)
  have b4 : (∫⁻ x in S, ENNReal.ofReal (K * rhoX g x) * G (Yc x)) ≤ ENNReal.ofReal M * (X4 + X5 + X6) := by
    refine (h.near_int hK0 G S).trans ((mul_le_mul' le_rfl hGint).trans ?_)
    have r1 : ENNReal.ofReal (radR c.b ε t ^ 12) * ENNReal.ofReal (c.Cl 3 * slopeA ε t ^ 2) = ENNReal.ofReal (c.Cl 3) * X4 := by
      rw [← ENNReal.ofReal_mul (by positivity), hX4, ← ENNReal.ofReal_mul hC3]; congr 1; ring
    have r2 : ENNReal.ofReal (slopeA ε t ^ 2) ≤ X4 := by
      apply ENNReal.ofReal_le_ofReal
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hR1)
    have r3 : ENNReal.ofReal (radR c.b ε t ^ 3 * rs + slopeA ε t ^ 2) ≤ X6 + X4 :=
      ENNReal.ofReal_add_le.trans (add_le_add le_rfl r2)
    rw [r1]
    calc _ ≤ ENNReal.ofReal K * (ENNReal.ofReal (c.Cl 3) * X4 + (X5 + ((X6 + X4) * ENNReal.ofReal (c.Cl 1) +
          X4 * ENNReal.ofReal (c.C + c.Cl 1)))) := by gcongr
      _ = (ENNReal.ofReal K * (ENNReal.ofReal (c.Cl 3) + ENNReal.ofReal (c.Cl 1) + ENNReal.ofReal (c.C + c.Cl 1))) * X4 +
            ENNReal.ofReal K * X5 + (ENNReal.ofReal K * ENNReal.ofReal (c.Cl 1)) * X6 := by ring
      _ ≤ ENNReal.ofReal M * X4 + ENNReal.ofReal M * X5 + ENNReal.ofReal M * X6 := by
          have z0 : 0 ≤ N * (1 + c.Cl 4) := by positivity
          have z1 : 0 ≤ K * c.Cl 1 := by positivity
          have z2 : 0 ≤ K * (c.Cl 3 + 2 * c.Cl 1 + c.C) := by positivity
          refine add_le_add (add_le_add (mul_le_mul' ?_ le_rfl) (mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl)) (mul_le_mul' ?_ le_rfl)
          · rw [← ENNReal.ofReal_add hC3 hC1, ← ENNReal.ofReal_add (by linarith) (by linarith), ← ENNReal.ofReal_mul hK0]
            apply ENNReal.ofReal_le_ofReal
            rw [hM]; nlinarith
          · rw [hM]; nlinarith
          · rw [← ENNReal.ofReal_mul hK0]
            apply ENNReal.ofReal_le_ofReal
            rw [hM]; nlinarith
      _ = _ := by ring
  refine (add_le_add b1 (add_le_add b2 (add_le_add b3 b4))).trans (le_of_eq ?_)
  ring

end TwoBal

end GasFollowsEuler
