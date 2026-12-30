-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPress

import Mathlib.Analysis.Complex.ExponentialBounds

import Mathlib.Tactic

@[expose] public section

/-!
# The pointwise bound, Case 2: inequalities between numbers

The good term (10.15) in the pressure, and the absorption of all multiples of the production and of the good term.
-/

namespace GasFollowsEuler.FarAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### The good term -/

lemma psi_half {z : ℝ} (hz : 0 < z) : z / 2 - 1 ≤ psiF z := by
  have h1 := Real.log_le_sub_one_of_pos (half_pos hz)
  rw [Real.log_div hz.ne' (by norm_num)] at h1
  unfold psiF
  linarith [Real.log_two_lt_d9]

lemma psi_small {z : ℝ} (hz : 0 < z) (h : z ≤ 1 / 8) : 1 ≤ psiF z := by
  have h1 := Real.log_le_log hz h
  have h2 : Real.log (1 / 8) = -(3 * Real.log 2) := by
    rw [one_div, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  unfold psiF
  linarith [Real.log_two_gt_d9]

/-- (10.15): the good term is large, or the density and the pressure of the bulk are in a compact set. -/
lemma good_term {m B : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hB : 1 ≤ B) {τb θb ρ q : ℝ} (h1 : m ≤ τb) (h2 : τb ≤ B) (h3 : m ≤ θb)
    (h4 : θb ≤ B) (hρ : 0 < ρ) (hq : 0 < q) :
    0 ≤ ρ * (θb / τb) * (psiF (q / (θb / τb)) + 5 / 3 * psiF (τb⁻¹ / ρ)) ∧
    (m / (12 * B ^ 2) * (1 + ρ + ρ * q) ≤ ρ * (θb / τb) * (psiF (q / (θb / τb)) + 5 / 3 * psiF (τb⁻¹ / ρ)) ∨
      (1 ≤ 8 * B / m * ρ ∧ ρ ≤ 8 * B / m ∧ 1 ≤ 8 * B / m * q ∧ q ≤ 8 * B / m)) := by
  have hτ : 0 < τb := hm.trans_le h1
  have hθ : 0 < θb := hm.trans_le h3
  have hB0 : 0 < B := by linarith
  have hp : 0 < θb / τb := by positivity
  have hp1 : m / B ≤ θb / τb := div_le_div₀ hθ.le h3 hτ h2
  have hp2 : θb / τb ≤ B / m := div_le_div₀ hB0.le h4 hm h1
  have ht1 : B⁻¹ ≤ τb⁻¹ := inv_anti₀ hτ h2
  have ht2 : τb⁻¹ ≤ m⁻¹ := inv_anti₀ hm h1
  have hx : 0 < q / (θb / τb) := by positivity
  have hy : 0 < τb⁻¹ / ρ := by positivity
  have p1 := psiF_nonneg hx
  have p2 := psiF_nonneg hy
  refine ⟨by positivity, ?_⟩
  by_cases hS : 1 ≤ psiF (q / (θb / τb)) + psiF (τb⁻¹ / ρ)
  · left
    have g1 := psi_half hx
    have g2 := psi_half hy
    have g3 : (1 + q / (θb / τb) + τb⁻¹ / ρ) / 12 ≤ psiF (q / (θb / τb)) + 5 / 3 * psiF (τb⁻¹ / ρ) := by linarith
    have g4 := mul_le_mul_of_nonneg_left g3 (mul_pos hρ hp).le
    have e : ρ * (θb / τb) * ((1 + q / (θb / τb) + τb⁻¹ / ρ) / 12) = (ρ * (θb / τb) + ρ * q + (θb / τb) * τb⁻¹) / 12 := by
      have := hp.ne'
      have := hρ.ne'
      generalize θb / τb = p at *
      field_simp
    rw [e] at g4
    refine le_trans ?_ g4
    have g5 : m / B ^ 2 ≤ m / B := div_le_div_of_nonneg_left hm.le hB0 (by nlinarith only [hB])
    have g6 : m / B ^ 2 ≤ θb / τb * τb⁻¹ := by
      calc m / B ^ 2 = m / B * B⁻¹ := by field_simp
        _ ≤ _ := mul_le_mul hp1 ht1 (by positivity) hp.le
    have g7 : m / B ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith only [hm1, hB]
    have g8 : m / (12 * B ^ 2) = m / B ^ 2 / 12 := by field_simp
    rw [g8]
    have g9 : m / B ^ 2 * ρ ≤ θb / τb * ρ := mul_le_mul_of_nonneg_right (g5.trans hp1) hρ.le
    have g10 : m / B ^ 2 * (ρ * q) ≤ 1 * (ρ * q) := mul_le_mul_of_nonneg_right g7 (by positivity)
    have g11 : m / B ^ 2 / 12 * (1 + ρ + ρ * q) = (m / B ^ 2 + m / B ^ 2 * ρ + m / B ^ 2 * (ρ * q)) / 12 := by ring
    rw [g11]
    linarith only [g6, g9, g10]
  · right
    rw [not_le] at hS
    have x1 : 1 / 8 < q / (θb / τb) := by
      by_contra h
      have := psi_small hx (not_lt.1 h)
      linarith
    have x2 : q / (θb / τb) < 8 := by
      by_contra h
      have := psi_half hx
      linarith [not_lt.1 h]
    have y1 : 1 / 8 < τb⁻¹ / ρ := by
      by_contra h
      have := psi_small hy (not_lt.1 h)
      linarith
    have y2 : τb⁻¹ / ρ < 8 := by
      by_contra h
      have := psi_half hy
      linarith [not_lt.1 h]
    rw [div_lt_iff₀ hp] at x2
    rw [lt_div_iff₀ hp] at x1
    rw [div_lt_iff₀ hρ] at y2
    rw [lt_div_iff₀ hρ] at y1
    have k1 : 1 / m ≤ B / m := div_le_div_of_nonneg_right hB hm.le
    have k2 : 8 * B / m = 8 * (B / m) := by ring
    have k3 : m * (B / m) = B := by field_simp
    have k4 : m * m⁻¹ = 1 := mul_inv_cancel₀ hm.ne'
    have k5 : B * B⁻¹ = 1 := mul_inv_cancel₀ hB0.ne'
    have k6 : B / m * (m / B) = 1 := by field_simp
    have k7 : 0 < B / m := by positivity
    have k8 : B ≤ B / m := by rw [le_div_iff₀ hm]; nlinarith only [hm1, hB]
    rw [one_div] at k1
    refine ⟨?_, by rw [k2]; linarith, ?_, by rw [k2]; linarith⟩
    · rw [k2]
      calc (1 : ℝ) = B * B⁻¹ := k5.symm
        _ ≤ B / m * (8 * ρ) := mul_le_mul k8 (by linarith) (by positivity) k7.le
        _ = _ := by ring
    · rw [k2]
      calc (1 : ℝ) = B / m * (m / B) := k6.symm
        _ ≤ B / m * (8 * q) := mul_le_mul_of_nonneg_left (by linarith) k7.le
        _ = _ := by ring

lemma young_prod {k z p q α : ℝ} (hα : 0 < α) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : z ^ 2 ≤ p * q) :
    k * z ≤ α * p + k ^ 2 / (4 * α) * q := by
  have h1 : 0 ≤ α * p + k ^ 2 / (4 * α) * q := by positivity
  have h2 : (k * z) ^ 2 ≤ (α * p + k ^ 2 / (4 * α) * q) ^ 2 := by
    have e : (α * p + k ^ 2 / (4 * α) * q) ^ 2 = (α * p - k ^ 2 / (4 * α) * q) ^ 2 + k ^ 2 * (p * q) := by
      field_simp; ring
    rw [e, mul_pow]
    have := mul_le_mul_of_nonneg_left h (sq_nonneg k)
    linarith [sq_nonneg (α * p - k ^ 2 / (4 * α) * q)]
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq h2 h1)

set_option maxHeartbeats 1600000 in
/-- The numbers in Case 2: all multiples of the production and of the good term are absorbed. -/
lemma far_real {ρ r W X mr A Ah Rc a q q' rs zs bs e E sD Db D s Z I₁ I₂ F Tg V z₀ G θM θt κ₀ nT cm cC Ct L Λ Cv Ca Cr c₁ c₀ Kb K₇ Kr K₆ S σ
    q₁ q₂ q₃ q₄ q₅ w₁ w₂ w₃ w₄ C : ℝ}
    (hm : 0 < cm) (hnT : 0 < nT) (hk₀ : 0 < κ₀) (hk₁ : κ₀ ≤ 1) (p1 : 0 < L) (p3 : 0 < Cv) (p4 : 0 < Ca) (p5 : 0 < Cr) (p7 : 0 < Ct)
    (p8 : 0 < cC) (hΛ : Λ = (1 + L) * L) (pΛ : 0 < Λ) (pc₀ : 0 < c₀) (hc₁ : c₁ = c₀ * min 1 (nT / 2)) (pc : 0 < c₁) (pKb : 0 < Kb)
    (hK₇ : K₇ = 2 * Kb ^ 2 / nT) (pK₇ : 0 < K₇) (hKr : Kr = 1 + K₇) (pKr : 0 < Kr) (hK₆ : K₆ = 2 * nT * Kb * Kr) (pK₆ : 0 < K₆)
    (hS : S = Ct * L * (cC * Ca) + Ct * Λ * (cC ^ 2 * Ca) + Ct * Λ * Cr + L * (K₆ + Kr) * cC) (pS : 0 < S) (pσ : 0 < σ)
    (σ1 : (1 + S) * σ ≤ cm / 4) (σ2 : 16 * L * σ ≤ c₁) (σ3 : Ct * Λ * (cC * Ca) * σ ≤ c₁ / 4)
    (hq₁ : q₁ = 2 * (Ct * L) ^ 2 / cm * cC ^ 2) (hq₂ : q₂ = Ct * L * cC + Ct * Λ * (cC ^ 2 * Ca) + Ct * Λ * Cr)
    (hq₃ : q₃ = (Ct * Λ) ^ 2 / c₁) (hq₄ : q₄ = 2 * (L * Kr) ^ 2 / cm * cC ^ 2) (hq₅ : q₅ = L * (2 * Kr + K₆) * cC)
    (hw₁ : w₁ = Ct * Λ * (cC ^ 2 * Ca) * (K₇ / κ₀)) (hw₂ : w₂ = 2 * Ct * Cv / κ₀) (hw₃ : w₃ = 2 * Cv / κ₀) (hw₄ : w₄ = Ct * Λ * (K₇ / κ₀))
    (z1 : 0 ≤ q₁) (z2 : 0 ≤ q₂) (z3 : 0 ≤ q₃) (z4 : 0 ≤ q₄) (z5 : 0 ≤ q₅) (z6 : 0 ≤ w₁) (z7 : 0 ≤ w₂) (z8 : 0 ≤ w₃) (z9 : 0 ≤ w₄)
    (hC : C = 1 + q₁ + q₂ + q₃ + q₄ + q₅ + w₁ + w₂ + w₃ + w₄)
    (hρ : 0 < ρ) (hr : 0 < r) (hW : W = ρ ^ 2 * r) (hW0 : 0 < W) (hX : X = ρ * (ρ * r ^ 2)) (hmr0 : 0 < mr) (hmr1 : mr ≤ 1) (hmr2 : mr ≤ r)
    (hA : 0 < A) (hA1 : A ≤ 1) (hA32 : 0 ≤ Ah) (hRc : 1 ≤ Rc) (ha : 0 ≤ a) (haA : a ≤ cC * A) (hrr : 0 ≤ q) (hrrs : q ≤ rs)
    (hrs : 0 ≤ q') (hrsb : q' ≤ rs) (hbs : 0 ≤ bs) (hbs' : q ^ 2 ≤ bs * a) (hz₀ : 0 ≤ z₀) (hzz : z₀ ≤ zs) (hn1 : κ₀ < e)
    (hE0 : 0 < E) (htail : E ≤ A ^ 3) (hsD0 : 0 ≤ sD) (hsD2 : sD ^ 2 = Db) (hDb0 : 0 ≤ Db) (hDe : D = W * Db) (hD0 : 0 ≤ D)
    (hs0 : 0 ≤ s) (hsone : s ≤ 1) (hAs : A ≤ s) (hsσ : s ≤ σ) (hRσ : Rc⁻¹ ≤ σ) (u1 : Db ≤ Rc⁻¹) (u2 : sD ≤ Rc⁻¹)
    (s1 : A * Rc ^ 24 ≤ Ca * s) (s2 : A ^ 2 * Rc ^ 24 ≤ Ca * Ah) (r1 : q * Rc ^ 24 ≤ Cr * s)
    (hθD : cm * D ≤ θt * D) (hθ1 : nT / 2 ≤ θM) (hθ2 : θM ≤ 2 * nT)
    (u3 : F ≤ L * (sD + Rc ^ 12 * Db + E)) (i1 : I₁ ≤ W * ((1 + L) * L * (mr + (Db + E)))) (i2 : I₂ ≤ W * ((1 + L) * L * (mr + (Db + E))))
    (v1 : ρ ≤ Cv * (1 + e)) (v2 : V ≤ Cv * (1 + e)) (hG0 : 0 ≤ G)
    (hpr : G - L * (ρ * (ρ * r ^ 2)) * (sD + E) - L * (ρ * (1 + ρ * r ^ 2)) * (Db + E) ≤ Z)
    (hgood : c₀ * (1 + ρ + ρ * (ρ * r ^ 2 * θM)) ≤ G ∨
      (1 ≤ Kb * ρ ∧ ρ ≤ Kb ∧ 1 ≤ Kb * (ρ * r ^ 2 * θM) ∧ ρ * r ^ 2 * θM ≤ Kb))
    (hterm' : Tg - θt * D ≤ -(a * Z) + Ct * a * (W * F) - 3 / 4 * θt * D + Ct * a ^ 2 * Rc ^ 6 * I₁ + Ct * q' * Rc ^ 3 * ρ +
      Ct * q * Rc ^ 4 * I₂ + V * z₀) :
    Tg - θt * D ≤ -(cm / 4 * D) + C * (Ah * e + Rc ^ 6 * rs * e + zs * e + (A ^ 2 + Rc ^ 8 * bs) * W + 0) := by
  have hX0 : 0 < X := by rw [hX]; positivity
  have hXW : X = W * r := by rw [hX, hW]; ring
  have hWmr : W * mr ≤ X := by rw [hXW]; exact mul_le_mul_of_nonneg_left hmr2 hW0.le
  have hRc0 : 0 < Rc := by linarith
  have mono : ∀ i j : ℕ, i ≤ j → Rc ^ i ≤ Rc ^ j := fun i j h => pow_le_pow_right₀ hRc h
  have hrs0 : 0 ≤ rs := hrr.trans hrrs
  -- the small number `E`
  have hEA2 : E ≤ A ^ 2 := htail.trans (pow_le_pow_of_le_one hA.le hA1 (by norm_num))
  have hEσ : E ≤ σ := by
    refine hEA2.trans ?_
    calc A ^ 2 ≤ A := by nlinarith only [hA, hA1]
      _ ≤ σ := hAs.trans hsσ
  have hWE : W * E ≤ A ^ 2 * W := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hEA2 hW0.le
  have hWE0 : 0 ≤ W * E := by positivity
  -- the rates of the coefficients
  have k1 : a * Rc ^ 12 ≤ cC * Ca * s := by
    calc a * Rc ^ 12 ≤ cC * A * Rc ^ 24 := mul_le_mul haA (mono 12 24 (by norm_num)) (by positivity) (by positivity)
      _ = cC * (A * Rc ^ 24) := by ring
      _ ≤ cC * (Ca * s) := mul_le_mul_of_nonneg_left s1 p8.le
      _ = _ := by ring
  have k2 : a * Rc ^ 6 ≤ cC * Ca * s := (mul_le_mul_of_nonneg_left (mono 6 12 (by norm_num)) ha).trans k1
  have haC : a ≤ cC := haA.trans (mul_le_of_le_one_right p8.le hA1)
  have hs1' : A * Rc ^ 24 ≤ Ca * s := s1
  have ha2 : a ^ 2 ≤ cC ^ 2 * A ^ 2 := by
    calc a ^ 2 ≤ (cC * A) ^ 2 := pow_le_pow_left₀ ha haA 2
      _ = _ := by ring
  have k3 : a ^ 2 * Rc ^ 6 ≤ cC ^ 2 * Ca * s := by
    calc a ^ 2 * Rc ^ 6 = a * (a * Rc ^ 6) := by ring
      _ ≤ cC * (cC * Ca * s) := mul_le_mul haC k2 (by positivity) p8.le
      _ = _ := by ring
  have k4 : q * Rc ^ 4 ≤ Cr * s := (mul_le_mul_of_nonneg_left (mono 4 24 (by norm_num)) hrr).trans r1
  have k5 : a ≤ cC * s := haA.trans (mul_le_mul_of_nonneg_left hAs p8.le)
  have k6 : a ^ 2 * Rc ^ 6 ≤ cC ^ 2 * Ca * Ah := by
    calc a ^ 2 * Rc ^ 6 ≤ cC ^ 2 * A ^ 2 * Rc ^ 24 := mul_le_mul ha2 (mono 6 24 (by norm_num)) (by positivity) (by positivity)
      _ = cC ^ 2 * (A ^ 2 * Rc ^ 24) := by ring
      _ ≤ cC ^ 2 * (Ca * Ah) := mul_le_mul_of_nonneg_left s2 (by positivity)
      _ = _ := by ring
  have k3' : a ^ 2 * Rc ^ 6 ≤ cC ^ 2 * Ca := k3.trans (mul_le_of_le_one_right (by positivity) hsone)
  have k4' : q * Rc ^ 4 ≤ Cr := k4.trans (mul_le_of_le_one_right (by positivity) hsone)
  -- the three terms
  have b1 : Ct * a * (W * F) ≤ Ct * L * (a * (W * sD)) + Ct * L * (a * Rc ^ 12 * D) + Ct * L * (a * (W * E)) := by
    calc Ct * a * (W * F) ≤ Ct * a * (W * (L * (sD + Rc ^ 12 * Db + E))) := by gcongr
      _ = _ := by rw [hDe]; ring
  have hcoef : ∀ x ≥ (0 : ℝ), ∀ I : ℝ, I ≤ W * ((1 + L) * L * (mr + (Db + E))) →
      Ct * x * I ≤ Ct * Λ * (x * (W * mr)) + Ct * Λ * (x * D) + Ct * Λ * (x * (W * E)) := fun x hx I hI => by
    calc Ct * x * I ≤ Ct * x * (W * ((1 + L) * L * (mr + (Db + E)))) := mul_le_mul_of_nonneg_left hI (by positivity)
      _ = _ := by rw [hDe, hΛ]; ring
  have b2 : Ct * a ^ 2 * Rc ^ 6 * I₁ ≤ Ct * Λ * (a ^ 2 * Rc ^ 6 * (W * mr)) + Ct * Λ * (a ^ 2 * Rc ^ 6 * D) +
      Ct * Λ * (a ^ 2 * Rc ^ 6 * (W * E)) := by
    have := hcoef (a ^ 2 * Rc ^ 6) (by positivity) I₁ i1
    rwa [← mul_assoc] at this
  have b3 : Ct * q * Rc ^ 4 * I₂ ≤ Ct * Λ * (q * Rc ^ 4 * (W * mr)) + Ct * Λ * (q * Rc ^ 4 * D) +
      Ct * Λ * (q * Rc ^ 4 * (W * E)) := by
    have := hcoef (q * Rc ^ 4) (by positivity) I₂ i2
    rwa [← mul_assoc] at this
  -- multiples of the production
  have hsD : 0 ≤ s * D := by positivity
  have d1 : Ct * L * (a * Rc ^ 12 * D) ≤ Ct * L * (cC * Ca) * (s * D) := by
    calc _ ≤ Ct * L * (cC * Ca * s * D) := by gcongr
      _ = _ := by ring
  have d2 : Ct * Λ * (a ^ 2 * Rc ^ 6 * D) ≤ Ct * Λ * (cC ^ 2 * Ca) * (s * D) := by
    calc _ ≤ Ct * Λ * (cC ^ 2 * Ca * s * D) := by gcongr
      _ = _ := by ring
  have d3 : Ct * Λ * (q * Rc ^ 4 * D) ≤ Ct * Λ * Cr * (s * D) := by
    calc _ ≤ Ct * Λ * (Cr * s * D) := by gcongr
      _ = _ := by ring
  have d4 : L * (K₆ + Kr) * (a * D) ≤ L * (K₆ + Kr) * cC * (s * D) := by
    calc _ ≤ L * (K₆ + Kr) * (cC * s * D) := by gcongr
      _ = _ := by ring
  have d5 : S * (s * D) + s * D ≤ cm / 4 * D := by
    calc _ = ((1 + S) * s) * D := by ring
      _ ≤ ((1 + S) * σ) * D := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right σ1 hD0
  have d6 : S * (s * D) = Ct * L * (cC * Ca) * (s * D) + Ct * Λ * (cC ^ 2 * Ca) * (s * D) + Ct * Λ * Cr * (s * D) +
      L * (K₆ + Kr) * cC * (s * D) := by rw [hS]; ring
  have d7 : 0 ≤ L * (K₆ + Kr) * cC * (s * D) := by positivity
  -- multiples of `ρ² r A²`
  have hY0 : 0 ≤ A ^ 2 * W := by positivity
  have e1 : a * (W * E) ≤ cC * (A ^ 2 * W) := mul_le_mul haC hWE hWE0 p8.le
  have e2 : a ^ 2 * Rc ^ 6 * (W * E) ≤ cC ^ 2 * Ca * (A ^ 2 * W) := mul_le_mul k3' hWE hWE0 (by positivity)
  have e3 : q * Rc ^ 4 * (W * E) ≤ Cr * (A ^ 2 * W) := mul_le_mul k4' hWE hWE0 p5.le
  have e4 : Ct * L * (a * (W * E)) + Ct * Λ * (a ^ 2 * Rc ^ 6 * (W * E)) + Ct * Λ * (q * Rc ^ 4 * (W * E)) ≤ q₂ * (A ^ 2 * W) := by
    have g1 := mul_le_mul_of_nonneg_left e1 (show 0 ≤ Ct * L by positivity)
    have g2 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ Ct * Λ by positivity)
    have g3 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ Ct * Λ by positivity)
    rw [hq₂]
    linarith only [g1, g2, g3]
  have young : ∀ k : ℝ, k * (a * (W * sD)) ≤ cm / 8 * D + 2 * k ^ 2 / cm * cC ^ 2 * (A ^ 2 * W) := fun k => by
    have g1 := young_prod (k := k) (z := a * sD) (p := Db) (q := a ^ 2) (α := cm / 8) (by positivity) hDb0 (sq_nonneg a)
      (le_of_eq (by rw [mul_pow, hsD2]; ring))
    have g2 : k ^ 2 / (4 * (cm / 8)) = 2 * k ^ 2 / cm := by field_simp; ring
    rw [g2] at g1
    have g3 := mul_le_mul_of_nonneg_left g1 hW0.le
    have g4 : 2 * k ^ 2 / cm * a ^ 2 ≤ 2 * k ^ 2 / cm * (cC ^ 2 * A ^ 2) := mul_le_mul_of_nonneg_left ha2 (by positivity)
    have g5 := mul_le_mul_of_nonneg_left g4 hW0.le
    calc _ = W * (k * (a * sD)) := by ring
      _ ≤ W * (cm / 8 * Db + 2 * k ^ 2 / cm * a ^ 2) := g3
      _ = cm / 8 * D + W * (2 * k ^ 2 / cm * a ^ 2) := by rw [hDe]; ring
      _ ≤ cm / 8 * D + W * (2 * k ^ 2 / cm * (cC ^ 2 * A ^ 2)) := by linarith only [g5]
      _ = _ := by ring
  have y1 := young (Ct * L)
  rw [← hq₁] at y1
  -- the terms with the relative entropy
  have he0 : 0 < e := hk₀.trans hn1
  have h1e : 1 + e ≤ 2 / κ₀ * e := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk₀]
    nlinarith only [hk₀, hk₁, hn1, mul_nonneg (sub_nonneg.2 hk₁) (sub_nonneg.2 hn1.le)]
  have hzs0 : 0 ≤ zs := hz₀.trans hzz
  have x4 : Ct * q' * Rc ^ 3 * ρ ≤ w₂ * (Rc ^ 6 * rs * e) := by
    calc _ ≤ Ct * rs * Rc ^ 6 * (Cv * (2 / κ₀ * e)) := by
          have h1 := mono 3 6 (by norm_num)
          have h2 : ρ ≤ Cv * (2 / κ₀ * e) := v1.trans (mul_le_mul_of_nonneg_left h1e p3.le)
          gcongr
      _ = _ := by rw [hw₂]; ring
  have x5 : V * z₀ ≤ w₃ * (zs * e) := by
    calc V * z₀ ≤ (Cv * (2 / κ₀ * e)) * zs :=
          mul_le_mul (v2.trans (mul_le_mul_of_nonneg_left h1e p3.le)) hzz hz₀ (by positivity)
      _ = _ := by rw [hw₃]; ring
  have n1 : 0 ≤ Ah * e := by positivity
  have n2 : 0 ≤ Rc ^ 6 * rs * e := by positivity
  have n3 : 0 ≤ zs * e := by positivity
  have n4 : 0 ≤ bs * (Rc ^ 8 * W) := by positivity
  have hCsum : C * (Ah * e + Rc ^ 6 * rs * e + zs * e + (A ^ 2 + Rc ^ 8 * bs) * W + 0) =
      C * (Ah * e) + C * (Rc ^ 6 * rs * e) + C * (zs * e) + C * (A ^ 2 * W) + C * (bs * (Rc ^ 8 * W)) := by ring
  have l1 : w₁ * (Ah * e) ≤ C * (Ah * e) := mul_le_mul_of_nonneg_right (by linarith only [hC, z1, z2, z3, z4, z5, z6, z7, z8, z9]) n1
  have l2 : (w₂ + w₄) * (Rc ^ 6 * rs * e) ≤ C * (Rc ^ 6 * rs * e) := mul_le_mul_of_nonneg_right (by linarith only [hC, z1, z2, z3, z4, z5, z6, z7, z8, z9]) n2
  have l3 : w₃ * (zs * e) ≤ C * (zs * e) := mul_le_mul_of_nonneg_right (by linarith only [hC, z1, z2, z3, z4, z5, z6, z7, z8, z9]) n3
  have l4 : (q₁ + q₂ + q₄ + q₅) * (A ^ 2 * W) ≤ C * (A ^ 2 * W) := mul_le_mul_of_nonneg_right (by linarith only [hC, z1, z2, z3, z4, z5, z6, z7, z8, z9]) hY0
  have l5 : q₃ * (bs * (Rc ^ 8 * W)) ≤ C * (bs * (Rc ^ 8 * W)) := mul_le_mul_of_nonneg_right (by linarith only [hC, z1, z2, z3, z4, z5, z6, z7, z8, z9]) n4
  have o1 : 0 ≤ w₁ * (Ah * e) := by positivity
  have o2 : 0 ≤ w₄ * (Rc ^ 6 * rs * e) := by positivity
  have o3 : 0 ≤ q₃ * (bs * (Rc ^ 8 * W)) := by positivity
  have o4 : 0 ≤ q₄ * (A ^ 2 * W) := by positivity
  have o5 : 0 ≤ q₅ * (A ^ 2 * W) := by positivity
  -- the pressure
  have hpa : -(a * Z) ≤ -(a * G) + a * (L * X * (sD + E)) + a * (L * (ρ + X) * (Db + E)) := by
    have h1 := mul_le_mul_of_nonneg_left hpr ha
    have h2 : a * (G - L * (ρ * (ρ * r ^ 2)) * (sD + E) - L * (ρ * (1 + ρ * r ^ 2)) * (Db + E)) =
        a * G - a * (L * X * (sD + E)) - a * (L * (ρ + X) * (Db + E)) := by rw [hX]; ring
    rw [h2] at h1
    linarith only [h1]
  rw [hCsum]
  rcases hgood with hG | ⟨g1, g2, g3, g4⟩
  · -- the good term absorbs
    have hG' : c₁ * (ρ + X) ≤ G := by
      refine le_trans ?_ hG
      rw [hc₁, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ pc₀.le
      have h1 : min 1 (nT / 2) ≤ 1 := min_le_left _ _
      have h2 : min 1 (nT / 2) ≤ θM := (min_le_right _ _).trans hθ1
      have h3 := mul_le_mul_of_nonneg_right h1 hρ.le
      have h4 := mul_le_mul_of_nonneg_right h2 hX0.le
      have h5 : ρ * (ρ * r ^ 2 * θM) = θM * X := by rw [hX]; ring
      rw [h5]
      linarith only [h1, h3, h4]
    have aG := mul_le_mul_of_nonneg_left hG' ha
    have aX : 0 ≤ a * X := by positivity
    have aρ : 0 ≤ a * ρ := by positivity
    have t1 : a * (L * X * (sD + E)) + a * (L * (ρ + X) * (Db + E)) ≤ c₁ / 4 * (a * (ρ + X)) := by
      have h1 : L * X * (sD + E) ≤ L * (ρ + X) * (2 * σ) := by
        have : sD + E ≤ 2 * σ := by linarith only [u2.trans hRσ, hEσ]
        have : X ≤ ρ + X := by linarith only [hρ]
        gcongr
      have h2 : L * (ρ + X) * (Db + E) ≤ L * (ρ + X) * (2 * σ) := by
        have : Db + E ≤ 2 * σ := by linarith only [u1.trans hRσ, hEσ]
        gcongr
      have h3 : L * (ρ + X) * (2 * σ) + L * (ρ + X) * (2 * σ) = (16 * L * σ) / 4 * (ρ + X) := by ring
      have h4 : (16 * L * σ) / 4 * (ρ + X) ≤ c₁ / 4 * (ρ + X) := by gcongr
      calc _ = a * (L * X * (sD + E) + L * (ρ + X) * (Db + E)) := by ring
        _ ≤ a * (c₁ / 4 * (ρ + X)) := mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3, h4]) ha
        _ = _ := by ring
    have t2 : Ct * Λ * (a ^ 2 * Rc ^ 6 * (W * mr)) ≤ c₁ / 4 * (a * X) := by
      calc _ = Ct * Λ * ((a * Rc ^ 6) * (a * (W * mr))) := by ring
        _ ≤ Ct * Λ * ((cC * Ca * σ) * (a * X)) := by
            have := k2.trans (mul_le_mul_of_nonneg_left hsσ (show 0 ≤ cC * Ca by positivity))
            gcongr
        _ = (Ct * Λ * (cC * Ca) * σ) * (a * X) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right σ3 aX
    have t3 : Ct * Λ * (q * Rc ^ 4 * (W * mr)) ≤ c₁ / 4 * (a * X) + q₃ * (bs * (Rc ^ 8 * W)) := by
      have h1 := young_prod (k := Ct * Λ) (z := q * Rc ^ 4 * (W * mr)) (p := a * X) (q := bs * (Rc ^ 8 * W)) (α := c₁ / 4)
        (by positivity) aX n4 (by
          have h2 : mr ^ 2 ≤ r := by nlinarith only [hmr0, hmr1, hmr2]
          calc (q * Rc ^ 4 * (W * mr)) ^ 2 = q ^ 2 * (Rc ^ 8 * W ^ 2 * mr ^ 2) := by ring
            _ ≤ (bs * a) * (Rc ^ 8 * W ^ 2 * r) := mul_le_mul hbs' (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity) (by positivity)
            _ = _ := by rw [hXW]; ring)
      have h3 : (Ct * Λ) ^ 2 / (4 * (c₁ / 4)) = q₃ := by rw [hq₃]; congr 1; ring
      rwa [h3] at h1
    have e6 : c₁ * (a * (ρ + X)) = c₁ * (a * ρ) + c₁ * (a * X) := by ring
    have e7 : c₁ / 4 * (a * (ρ + X)) = c₁ / 4 * (a * ρ) + c₁ / 4 * (a * X) := by ring
    have e8 : a * (c₁ * (ρ + X)) = c₁ * (a * ρ) + c₁ * (a * X) := by ring
    have e9 : 0 ≤ c₁ * (a * ρ) := by positivity
    have e10 : 0 ≤ c₁ * (a * X) := by positivity
    have e11 : 0 ≤ cm * D := by positivity
    rw [e8] at aG
    rw [e7] at t1
    linarith only [hterm', hpa, aG, t1, t2, t3, b1, b2, b3, d1, d2, d3, d5, d6, d7, e4, y1, x4, x5, l1, l2, l3, l4, l5, o1, o2, o4, o5,
      e9, e10, e11, hθD, hsD]
  · -- the density and the radius of the bulk are in a compact set
    have hr2 : ρ * r ^ 2 ≤ 2 * Kb / nT := by
      rw [le_div_iff₀ hnT]
      have h1 : ρ * r ^ 2 * (nT / 2) ≤ ρ * r ^ 2 * θM := mul_le_mul_of_nonneg_left hθ1 (by positivity)
      linarith
    have hr3 : r ^ 2 ≤ K₇ := by
      calc r ^ 2 = 1 * r ^ 2 := (one_mul _).symm
        _ ≤ (Kb * ρ) * r ^ 2 := mul_le_mul_of_nonneg_right g1 (sq_nonneg r)
        _ = Kb * (ρ * r ^ 2) := by ring
        _ ≤ Kb * (2 * Kb / nT) := mul_le_mul_of_nonneg_left hr2 pKb.le
        _ = _ := by rw [hK₇]; ring
    have hrK : r ≤ Kr := by rw [hKr]; nlinarith only [sq_nonneg (r - 1), hr3]
    have hXK : X ≤ K₇ := by
      calc X = ρ * (ρ * r ^ 2) := hX
        _ ≤ Kb * (2 * Kb / nT) := mul_le_mul g2 hr2 (by positivity) pKb.le
        _ = _ := by rw [hK₇]; ring
    have hXW' : X ≤ Kr * W := by rw [hXW, mul_comm]; exact mul_le_mul_of_nonneg_right hrK hW0.le
    have hρW : ρ ≤ K₆ * W := by
      have h1 : 1 ≤ K₆ * (ρ * r) := by
        calc (1 : ℝ) ≤ Kb * (ρ * r ^ 2 * θM) := g3
          _ ≤ Kb * (ρ * (r * Kr) * (2 * nT)) := by
              have : r ^ 2 ≤ r * Kr := by rw [sq]; exact mul_le_mul_of_nonneg_left hrK hr.le
              have : 0 < θM := by linarith
              gcongr
          _ = _ := by rw [hK₆]; ring
      calc ρ = ρ * 1 := (mul_one _).symm
        _ ≤ ρ * (K₆ * (ρ * r)) := mul_le_mul_of_nonneg_left h1 hρ.le
        _ = _ := by rw [hW]; ring
    have haWE : 0 ≤ a * (W * E) := by positivity
    have t1 : a * (L * X * (sD + E)) ≤ L * Kr * (a * (W * sD)) + L * Kr * (a * (W * E)) := by
      calc _ ≤ a * (L * (Kr * W) * (sD + E)) := by gcongr
        _ = _ := by ring
    have t2 : a * (L * (ρ + X) * (Db + E)) ≤ L * (K₆ + Kr) * (a * D) + L * (K₆ + Kr) * (a * (W * E)) := by
      calc _ ≤ a * (L * (K₆ * W + Kr * W) * (Db + E)) := by gcongr
        _ = _ := by rw [hDe]; ring
    have t3 : L * Kr * (a * (W * E)) + L * (K₆ + Kr) * (a * (W * E)) ≤ q₅ * (A ^ 2 * W) := by
      calc _ = L * (2 * Kr + K₆) * (a * (W * E)) := by ring
        _ ≤ L * (2 * Kr + K₆) * (cC * (A ^ 2 * W)) := mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = _ := by rw [hq₅]; ring
    have y2 := young (L * Kr)
    rw [← hq₄] at y2
    have h1κ : 1 ≤ e / κ₀ := by rw [le_div_iff₀ hk₀]; linarith only [hn1]
    have hWm : W * mr ≤ K₇ / κ₀ * e := by
      calc W * mr ≤ K₇ := hWmr.trans hXK
        _ = K₇ * 1 := (mul_one _).symm
        _ ≤ K₇ * (e / κ₀) := mul_le_mul_of_nonneg_left h1κ pK₇.le
        _ = _ := by ring
    have hWm0 : 0 ≤ W * mr := by positivity
    have t4 : Ct * Λ * (a ^ 2 * Rc ^ 6 * (W * mr)) ≤ w₁ * (Ah * e) := by
      calc _ ≤ Ct * Λ * ((cC ^ 2 * Ca * Ah) * (K₇ / κ₀ * e)) := by gcongr
        _ = _ := by rw [hw₁]; ring
    have t5 : Ct * Λ * (q * Rc ^ 4 * (W * mr)) ≤ w₄ * (Rc ^ 6 * rs * e) := by
      calc _ ≤ Ct * Λ * ((rs * Rc ^ 6) * (K₇ / κ₀ * e)) := by
            have := mono 4 6 (by norm_num)
            gcongr
        _ = _ := by rw [hw₄]; ring
    have aG0 : 0 ≤ a * G := mul_nonneg ha hG0
    linarith only [hterm', hpa, aG0, t1, t2, t3, t4, t5, y2, b1, b2, b3, d1, d2, d3, d4, d5, d6, e4, y1, x4, x5, l1, l2, l3, l4, l5,
      o3, hθD, hsD]

end GasFollowsEuler.FarAux
