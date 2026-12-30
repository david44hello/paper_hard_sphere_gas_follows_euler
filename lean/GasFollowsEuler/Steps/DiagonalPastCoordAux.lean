-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.Diagonal

public import GasFollowsEuler.Steps.DiagonalPastAux

import all GasFollowsEuler.Steps.Diagonal

@[expose] public section

/-!
# Helpers for the diagonal system before `t = 0`, the coordinates

The characteristic coordinates of `Steps/Diagonal.lean`, with bounds on the larger half plane `a ≤ b + η`.
-/

namespace GasFollowsEuler

open Set

/-- The characteristic coordinates exist, if the speed is `w ^ 2` and the logarithmic derivatives of `w` are bounded. -/
theorem exists_charCoordX {c w k₁ k₂ : ℝ × ℝ → ℝ} {K ω V : ℝ} (hw : ContDiff ℝ (⊤ : ℕ∞) w)
    (hk₁ : ContDiff ℝ (⊤ : ℕ∞) k₁) (hk₂ : ContDiff ℝ (⊤ : ℕ∞) k₂) (hω : 0 < ω) (hwω : ∀ z, ω ≤ w z)
    (hcw : ∀ z, c z = w z ^ 2) (hcV : ∀ z, c z ≤ V) (hk₁n : ∀ z, 0 ≤ k₁ z) (hk₂n : ∀ z, 0 ≤ k₂ z)
    (hk₁K : ∀ z, k₁ z ≤ K) (hk₂K : ∀ z, k₂ z ≤ K)
    (hwa : ∀ a b, HasDerivAt (fun x => w (x, b)) (k₁ (a, b) * w (a, b)) a)
    (hwb : ∀ a b, HasDerivAt (fun x => w (a, x)) (-(k₂ (a, b) * w (a, b))) b) :
    ∃ (T Y P N : ℝ × ℝ → ℝ) (δ η : ℝ), CharCoordX c T Y P N δ V η := by
  have hw0 : ∀ z, 0 < w z := fun z => hω.trans_le (hwω z)
  have hswap : ContDiff ℝ (⊤ : ℕ∞) (Prod.swap : ℝ × ℝ → ℝ × ℝ) := contDiff_snd.prodMk contDiff_fst
  have hdiag : ContDiff ℝ (⊤ : ℕ∞) fun x : ℝ => w (x, x) := hw.comp (contDiff_id.prodMk contDiff_id)
  let m : ℝ → ℝ := fun x => (2 * w (x, x))⁻¹
  have hm : ContDiff ℝ (⊤ : ℕ∞) m := (contDiff_const.mul hdiag).inv fun x => (mul_pos two_pos (hw0 _)).ne'
  have hm0 : ∀ x, 0 < m x := fun x => inv_pos.2 (mul_pos two_pos (hw0 _))
  have hmb : ∀ x, |m x| ≤ (2 * ω)⁻¹ := fun x => by
    rw [abs_of_pos (hm0 x)]
    exact inv_anti₀ (by positivity) (by linarith [hwω (x, x)])
  let κ' : ℝ × ℝ → ℝ := fun z => -k₁ z.swap
  have hκ' : ContDiff ℝ (⊤ : ℕ∞) κ' := (hk₁.comp hswap).neg
  obtain ⟨p, q, hpc, hqc, hpe, hqe, hpq, C, hC⟩ := volterra_existsX (K := K) (M := (2 * ω)⁻¹) (κ := k₂) (κ' := κ')
    (p₀ := m) (q₀ := m) hk₂.continuous hκ'.continuous (fun z => by rw [abs_of_nonneg (hk₂n z)]; exact hk₂K z)
    (fun z => by simp only [κ', abs_neg]; rw [abs_of_nonneg (hk₁n _)]; exact hk₁K _) hm.continuous hm.continuous hmb hmb
    hk₂n (fun z => neg_nonpos.2 (hk₁n _)) (fun x => (hm0 x).le) (fun x => (hm0 x).le)
  obtain ⟨hp, hq⟩ := volterra_contDiff hk₂ hκ' hm hm hpe hqe hpc hqc
  have hpa : ∀ a b, HasDerivAt (fun x => p (x, b)) (-(k₂ (a, b) * q (b, a))) a := by
    intro a b
    have he : (fun x => p (x, b)) = fun x => m b + segInt (fun z => k₂ z * q z.swap) (x, b) := funext fun x => hpe _
    rw [he]
    exact (hasDerivAt_segInt_fst (g := fun z => k₂ z * q z.swap)
      (hk₂.continuous.mul (hqc.comp continuous_swap)) a b).const_add (m b)
  have hqb : ∀ a b, HasDerivAt (fun x => q (x, a)) (k₁ (a, b) * p (a, b)) b := by
    intro a b
    have he : (fun x => q (x, a)) = fun x => m a + segInt (fun z => κ' z * p z.swap) (x, a) := funext fun x => hqe _
    rw [he]
    have h := (hasDerivAt_segInt_fst (g := fun z => κ' z * p z.swap)
      (hκ'.continuous.mul (hpc.comp continuous_swap)) b a).const_add (m a)
    simpa [κ'] using! h
  have hpd : ∀ b, p (b, b) = m b := fun b => by rw [hpe, segInt_self, add_zero]
  have hqd : ∀ b, q (b, b) = m b := fun b => by rw [hqe, segInt_self, add_zero]
  let P : ℝ × ℝ → ℝ := fun z => p z / w z
  let N : ℝ × ℝ → ℝ := fun z => q z.swap / w z
  have hP : ContDiff ℝ (⊤ : ℕ∞) P := hp.div hw fun z => (hw0 z).ne'
  have hN : ContDiff ℝ (⊤ : ℕ∞) N := (hq.comp hswap).div hw fun z => (hw0 z).ne'
  let E : ℝ × ℝ → ℝ := fun z => (k₁ z * p z + k₂ z * q z.swap) / w z
  have hE : Continuous E := (((hk₁.mul hp).add (hk₂.mul (hq.comp hswap))).div hw fun z => (hw0 z).ne').continuous
  let W : ℝ × ℝ → ℝ := fun z => w z * q z.swap
  have hW : ContDiff ℝ (⊤ : ℕ∞) W := hw.mul (hq.comp hswap)
  let G : ℝ × ℝ → ℝ := fun z => w z * (k₁ z * p z - k₂ z * q z.swap)
  have hG : Continuous G := (hw.mul ((hk₁.mul hp).sub (hk₂.mul (hq.comp hswap)))).continuous
  have hPa : ∀ a b, HasDerivAt (fun x => -P (x, b)) (E (a, b)) a := by
    intro a b
    have h := ((hpa a b).div (hwa a b) (hw0 _).ne').neg
    have h0 := (hw0 (a, b)).ne'
    refine h.congr_deriv ?_
    simp only [E, Prod.swap_prod_mk]
    field_simp; ring
  have hNb : ∀ a b, HasDerivAt (fun x => N (a, x)) (E (a, b)) b := by
    intro a b
    have h := (hqb a b).div (hwb a b) (hw0 _).ne'
    have h0 := (hw0 (a, b)).ne'
    refine h.congr_deriv ?_
    simp only [E, Prod.swap_prod_mk]
    field_simp; ring
  have hWb : ∀ a b, HasDerivAt (fun x => W (a, x)) (G (a, b)) b := by
    intro a b
    refine ((hwb a b).mul (hqb a b)).congr_deriv ?_
    simp only [G, Prod.swap_prod_mk]
    ring
  have hwpa : ∀ a b, HasDerivAt (fun x => w (x, b) * p (x, b)) (G (a, b)) a := by
    intro a b
    refine ((hwa a b).mul (hpa a b)).congr_deriv ?_
    simp only [G, Prod.swap_prod_mk]
    ring
  have hV : 0 < V := (by rw [hcw]; exact pow_pos (hw0 0) 2 : 0 < c 0).trans_le (hcV 0)
  have hww : ∀ z z', w z * w z' ≤ V := fun z z' => by
    have h1 := hcV z
    have h2 := hcV z'
    rw [hcw] at h1 h2
    nlinarith [sq_nonneg (w z - w z')]
  have hδ : ∀ x z, (2 * V)⁻¹ ≤ m x / w z := fun x z => by
    have h1 : m x / w z = (2 * (w (x, x) * w z))⁻¹ := by
      simp only [m]; rw [div_eq_mul_inv, ← mul_inv]; ring_nf
    rw [h1]
    exact inv_anti₀ (mul_pos two_pos (mul_pos (hw0 _) (hw0 _))) (by linarith [hww (x, x) z])
  have hcW : ∀ z, c z * N z = W z := fun z => by
    have h0 := (hw0 z).ne'
    simp only [N, W, hcw]; field_simp
  have hcP : ∀ z, c z * P z = w z * p z := fun z => by
    have h0 := (hw0 z).ne'
    simp only [P, hcw]; field_simp
  have hmV : ∀ x, (2 * √V)⁻¹ ≤ m x := fun x =>
    inv_anti₀ (mul_pos two_pos (hw0 _)) (mul_le_mul_of_nonneg_left
      (Real.le_sqrt_of_sq_le (by rw [← hcw]; exact hcV _)) two_pos.le)
  have hsV : 0 < √V := Real.sqrt_pos.2 hV
  obtain ⟨η, hη, hlow⟩ := volterra_low hpe hqe hC (ε := (2 * √V)⁻¹ / 2) (by positivity)
  have hhalf : ∀ x, m x / 2 ≤ m x - (2 * √V)⁻¹ / 2 := fun x => by linarith [hmV x]
  have hle : ∀ a b, a ≤ b + η → m b / 2 ≤ p (a, b) ∧ m a / 2 ≤ q (b, a) := fun a b hab => by
    rcases le_total a b with h | h
    · exact ⟨(half_le_self (hm0 b).le).trans (hpq a b h).1, (half_le_self (hm0 a).le).trans (hpq a b h).2⟩
    · exact ⟨(hhalf b).trans (hlow a b h hab).1, (hhalf a).trans (hlow a b h hab).2⟩
  have hδ' : ∀ x y z, m x / 2 ≤ y → (2 * V)⁻¹ / 2 ≤ y / w z := fun x y z hy => by
    refine le_trans ?_ (div_le_div_of_nonneg_right hy (hw0 z).le)
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (hδ x z) two_pos.le
  refine ⟨segInt N, fun z => z.2 - segInt W z, P, N, (2 * V)⁻¹ / 2, η, ?_⟩
  exact
    { smoothT := contDiff_segInt hN
      smoothY := contDiff_snd.sub (contDiff_segInt hW)
      contP := hP.continuous
      contN := hN.continuous
      contc := by
        have : c = fun z => w z ^ 2 := funext hcw
        rw [this]; exact hw.continuous.pow 2
      Ta := fun a b => hasDerivAt_segInt_fst hN.continuous a b
      Tb := fun a b => by
        refine (hasDerivAt_segInt_snd hN.continuous hE hNb a b).congr_deriv ?_
        rw [segInt_eq_sub (f := fun z => -P z) hE hPa]
        simp only [N, P, Prod.swap_prod_mk, hpd, hqd]; ring
      Ya := fun a b => by
        refine ((hasDerivAt_segInt_fst hW.continuous a b).const_sub b).congr_deriv ?_
        rw [hcW, neg_neg]
      Yb := fun a b => by
        refine ((hasDerivAt_id' b).sub (hasDerivAt_segInt_snd hW.continuous hG hWb a b)).congr_deriv ?_
        rw [segInt_eq_sub (f := fun z => w z * p z) hG hwpa, hcP]
        have h0 := (hw0 (b, b)).ne'
        simp only [W, Prod.swap_prod_mk, hpd, hqd, m]
        field_simp; ring
      T0 := fun a => segInt_self _ a
      Y0 := fun a => by simp only [segInt_self, sub_zero]
      δpos := by positivity
      cpos := fun z => by rw [hcw]; exact pow_pos (hw0 z) 2
      cV := hcV
      ηpos := hη
      Pδ := fun a b hab => hδ' b _ (a, b) (hle a b hab).1
      Nδ := fun a b hab => hδ' a _ (a, b) (hle a b hab).2 }

/-- The characteristic coordinates for the diagonal system. -/
theorem diagonal_charCoordX {F : ℝ → ℝ} {c₀ V L : ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hc₀ : 0 < c₀)
    (hl : ∀ c, c₀ ≤ F c) (hu : ∀ c, F c ≤ V) {r₀ s₀ : ℝ → ℝ} (hr : ContDiff ℝ (⊤ : ℕ∞) r₀)
    (hs : ContDiff ℝ (⊤ : ℕ∞) s₀) (hrm : Monotone r₀) (hsm : Monotone s₀)
    (hL : ∀ y, L ≤ |y| → deriv r₀ y = 0 ∧ deriv s₀ y = 0) (hF' : ∀ y y' : ℝ, 0 ≤ deriv F ((r₀ y - s₀ y') / 6)) :
    ∃ (T Y P N : ℝ × ℝ → ℝ) (δ η : ℝ), CharCoordX (fun z => F ((r₀ z.1 - s₀ z.2) / 6)) T Y P N δ V η := by
  have hrd : Differentiable ℝ r₀ := hr.differentiable (by simp)
  have hsd : Differentiable ℝ s₀ := hs.differentiable (by simp)
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hr' : ContDiff ℝ (⊤ : ℕ∞) (deriv r₀) := (contDiff_infty_iff_deriv.1 hr).2
  have hs' : ContDiff ℝ (⊤ : ℕ∞) (deriv s₀) := (contDiff_infty_iff_deriv.1 hs).2
  have hF1 : ContDiff ℝ (⊤ : ℕ∞) (deriv F) := (contDiff_infty_iff_deriv.1 hF).2
  have hr0 : ∀ y, 0 ≤ deriv r₀ y := fun y => hrm.deriv_nonneg
  have hs0 : ∀ y, 0 ≤ deriv s₀ y := fun y => hsm.deriv_nonneg
  let g : ℝ × ℝ → ℝ := fun z => (r₀ z.1 - s₀ z.2) / 6
  have hg : ContDiff ℝ (⊤ : ℕ∞) g := ((hr.comp contDiff_fst).sub (hs.comp contDiff_snd)).div_const 6
  let c : ℝ × ℝ → ℝ := fun z => F (g z)
  have hc : ContDiff ℝ (⊤ : ℕ∞) c := hF.comp hg
  have hcp : ∀ z, 0 < c z := fun z => hc₀.trans_le (hl _)
  let w : ℝ × ℝ → ℝ := fun z => √(c z)
  have hw : ContDiff ℝ (⊤ : ℕ∞) w := hc.sqrt fun z => (hcp z).ne'
  have hwp : ∀ z, 0 < w z := fun z => Real.sqrt_pos.2 (hcp z)
  have hww : ∀ z, w z ^ 2 = c z := fun z => Real.sq_sqrt (hcp z).le
  let k₁ : ℝ × ℝ → ℝ := fun z => deriv F (g z) * deriv r₀ z.1 / (12 * c z)
  let k₂ : ℝ × ℝ → ℝ := fun z => deriv F (g z) * deriv s₀ z.2 / (12 * c z)
  have h12 : ∀ z, 12 * c z ≠ 0 := fun z => (mul_pos (by norm_num) (hcp z)).ne'
  have hk₁ : ContDiff ℝ (⊤ : ℕ∞) k₁ :=
    ((hF1.comp hg).mul (hr'.comp contDiff_fst)).div (contDiff_const.mul hc) h12
  have hk₂ : ContDiff ℝ (⊤ : ℕ∞) k₂ :=
    ((hF1.comp hg).mul (hs'.comp contDiff_snd)).div (contDiff_const.mul hc) h12
  have hL1 : ∀ y, |L| ≤ |y| → deriv r₀ y = 0 := fun y hy => (hL y ((le_abs_self L).trans hy)).1
  have hL2 : ∀ y, |L| ≤ |y| → deriv s₀ y = 0 := fun y hy => (hL y ((le_abs_self L).trans hy)).2
  have hgc : ∀ z : ℝ × ℝ, g z = g (clampL |L| z.1, clampL |L| z.2) := fun z => by
    simp only [g]
    rw [eq_clampL hrd (abs_nonneg L) hL1 z.1, eq_clampL hsd (abs_nonneg L) hL2 z.2]
  obtain ⟨K₁, hK₁⟩ := bounded_of_clampL hk₁.continuous (abs_nonneg L) fun z => by
    simp only [k₁, c]
    rw [← hgc z, ← deriv_clampL (abs_nonneg L) hL1 z.1]
  obtain ⟨K₂, hK₂⟩ := bounded_of_clampL hk₂.continuous (abs_nonneg L) fun z => by
    simp only [k₂, c]
    rw [← hgc z, ← deriv_clampL (abs_nonneg L) hL2 z.2]
  refine exists_charCoordX (K := max K₁ K₂) (ω := √c₀) hw hk₁ hk₂ (Real.sqrt_pos.2 hc₀)
    (fun z => Real.sqrt_le_sqrt (hl _)) (fun z => (hww z).symm) (fun z => hu _)
    (fun z => div_nonneg (mul_nonneg (hF' _ _) (hr0 _)) (mul_pos (by norm_num) (hcp z)).le)
    (fun z => div_nonneg (mul_nonneg (hF' _ _) (hs0 _)) (mul_pos (by norm_num) (hcp z)).le)
    (fun z => (le_abs_self _).trans ((hK₁ z).trans (le_max_left _ _)))
    (fun z => (le_abs_self _).trans ((hK₂ z).trans (le_max_right _ _))) (fun a b => ?_) (fun a b => ?_)
  · have h1 : HasDerivAt (fun x => g (x, b)) (deriv r₀ a / 6) a :=
      ((hrd a).hasDerivAt.sub_const (s₀ b)).div_const 6
    have h2 : HasDerivAt (fun x => c (x, b)) (deriv F (g (a, b)) * (deriv r₀ a / 6)) a :=
      HasDerivAt.comp a (hFd (g (a, b))).hasDerivAt h1
    refine (h2.sqrt (hcp _).ne').congr_deriv ?_
    change _ / (2 * w (a, b)) = deriv F (g (a, b)) * deriv r₀ a / (12 * c (a, b)) * w (a, b)
    rw [← hww]
    have h0 := (hwp (a, b)).ne'
    field_simp; ring
  · have h1 : HasDerivAt (fun x => g (a, x)) (-deriv s₀ b / 6) b :=
      ((hsd b).hasDerivAt.const_sub (r₀ a)).div_const 6
    have h2 : HasDerivAt (fun x => c (a, x)) (deriv F (g (a, b)) * (-deriv s₀ b / 6)) b :=
      HasDerivAt.comp b (hFd (g (a, b))).hasDerivAt h1
    refine (h2.sqrt (hcp _).ne').congr_deriv ?_
    change _ / (2 * w (a, b)) = -(deriv F (g (a, b)) * deriv s₀ b / (12 * c (a, b)) * w (a, b))
    rw [← hww]
    have h0 := (hwp (a, b)).ne'
    field_simp; ring

end GasFollowsEuler
