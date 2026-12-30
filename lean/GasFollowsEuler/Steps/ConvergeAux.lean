-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Means

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.Flux

public import BoltzmannRelaxation.Proofs.PartB_Core

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import all BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

namespace GasFollowsEuler.ConvergeAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Tools for the convergence in space and time -/

/-- The chain rule along a Lipschitz curve that is the integral of its derivative. -/
theorem path_chain {K : ℝ × ℝ → ℝ} {Y β : ℝ → ℝ} {a b Λ : ℝ} (hab : a ≤ b)
    (hK : ∀ s ∈ Icc a b, ∀ y, ContDiffAt ℝ 1 K (s, y)) (hβm : IntervalIntegrable β volume a b)
    (hβ : ∀ᵐ s ∂volume.restrict (Ioc a b), |β s| ≤ Λ)
    (hY : ∀ t ∈ Icc a b, Y t = Y a + ∫ s in a..t, β s) :
    IntervalIntegrable (fun s => fderiv ℝ K (s, Y s) (1, β s)) volume a b ∧
      K (b, Y b) = K (a, Y a) + ∫ s in a..b, fderiv ℝ K (s, Y s) (1, β s) := by
  have hsub : ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, IntervalIntegrable β volume u w := by
    intro u hu w hw
    apply hβm.mono_set
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hu hw
  have hlip : LipschitzOnWith (Real.toNNReal Λ) Y (Icc a b) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    have key : ∀ u ∈ Icc a b, ∀ w ∈ Icc a b, u ≤ w → dist (Y w) (Y u) ≤ Real.toNNReal Λ * dist w u := by
      intro u hu w hw huw
      have h1 : Y w - Y u = ∫ s in u..w, β s := by
        have h := intervalIntegral.integral_add_adjacent_intervals
          (hsub a ⟨le_rfl, hab⟩ u hu) (hsub u hu w hw)
        linarith [hY w hw, hY u hu]
      rw [Real.dist_eq, h1, Real.dist_eq]
      have h2 : ∀ᵐ s : ℝ, s ∈ uIoc u w → ‖β s‖ ≤ Real.toNNReal Λ := by
        have h3 := (ae_restrict_iff' measurableSet_Ioc).1 hβ
        filter_upwards [h3] with s hs hsu
        rw [uIoc_of_le huw] at hsu
        exact (hs ⟨hu.1.trans_lt hsu.1, hsu.2.trans hw.2⟩).trans (Real.le_coe_toNNReal Λ)
      exact intervalIntegral.norm_integral_le_of_norm_le_const_ae h2
    intro u hu w hw
    rcases le_total u w with h | h
    · rw [dist_comm, dist_comm u w]; exact key u hu w hw h
    · exact key w hw u hu h
  -- a compact rectangle that contains the curve
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hlip.continuousOn).isBounded.exists_norm_le
  let S : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (-M) M
  have hmem : ∀ s ∈ Icc a b, (s, Y s) ∈ S := by
    intro s hs
    exact ⟨hs, abs_le.1 (hM _ (mem_image_of_mem _ hs))⟩
  have hScont : ContinuousOn (fderiv ℝ K) S := by
    intro z hz
    exact ((hK z.1 hz.1 z.2).continuousAt_fderiv one_ne_zero).continuousWithinAt
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn hScont).isBounded.exists_norm_le
  have hC0 : ∀ z ∈ S, ‖fderiv ℝ K z‖₊ ≤ Real.toNNReal C := by
    intro z hz
    rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC _ (mem_image_of_mem _ hz)).trans (Real.le_coe_toNNReal C)
  have hKlip : LipschitzOnWith (Real.toNNReal C) K S :=
    ((convex_Icc a b).prod (convex_Icc (-M) M)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun z hz => (hK z.1 hz.1 z.2).differentiableAt one_ne_zero) hC0
  let φ : ℝ → ℝ := fun s => K (s, Y s)
  have hcurve : LipschitzOnWith (max 1 (Real.toNNReal Λ)) (fun s => (s, Y s)) (Icc a b) :=
    (LipschitzWith.id.lipschitzOnWith).prodMk hlip
  have hφ : AbsolutelyContinuousOnInterval φ a b := by
    apply LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal C * max 1 (Real.toNNReal Λ))
    rw [uIcc_of_le hab]
    exact hKlip.comp hcurve hmem
  have hder : ∀ᵐ s ∂volume.restrict (Ioc a b), deriv φ s = fderiv ℝ K (s, Y s) (1, β s) := by
    have h1 := hβm.ae_hasDerivAt_integral
    have hne : ∀ᵐ s : ℝ, s ≠ b := by simp [ae_iff, measure_singleton]
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [h1, hne] with s hs hsb hsab
    have hsI : s ∈ Ioo a b := ⟨hsab.1, lt_of_le_of_ne hsab.2 hsb⟩
    have h2 := hs (by rw [uIcc_of_le hab]; exact Ioc_subset_Icc_self hsab) a left_mem_uIcc
    have h3 : HasDerivAt Y (β s) s := by
      have h4 : HasDerivAt (fun t => Y a + ∫ r in a..t, β r) (β s) s := by
        simpa using h2.const_add (Y a)
      apply h4.congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hsI] with t ht
      exact hY t (Ioo_subset_Icc_self ht)
    have h5 : HasDerivAt (fun t : ℝ => (t, Y t)) (1, β s) s := (hasDerivAt_id s).prodMk h3
    have h6 := ((hK s (Ioo_subset_Icc_self hsI) (Y s)).differentiableAt one_ne_zero).hasFDerivAt
    exact (HasFDerivAt.comp_hasDerivAt s h6 h5).deriv
  have hint := hφ.intervalIntegrable_deriv
  have hderu : ∀ᵐ s ∂volume.restrict (uIoc a b), deriv φ s = fderiv ℝ K (s, Y s) (1, β s) := by
    rwa [uIoc_of_le hab]
  refine ⟨hint.congr_ae hderu, ?_⟩
  have h := hφ.integral_deriv_eq_sub
  rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).1 hderu)] at h
  change φ b = φ a + _
  linarith

/-- A comparison along a path with a variable rate: `y' + r y` is at most `r β + H`. -/
theorem damped_path {y D r H : ℝ → ℝ} {a t c A β : ℝ} (hat : a ≤ t) (hc : 0 < c) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hstart : |y a| ≤ A) (hD : IntervalIntegrable D volume a t)
    (he : ∀ b ∈ Icc a t, y b = y a + ∫ s in a..b, D s) (hH : IntervalIntegrable H volume a t)
    (hd : ∀ᵐ s ∂volume.restrict (Ioc a t), c ≤ r s ∧ 0 ≤ H s ∧ |D s + r s * y s| ≤ r s * β + H s) :
    |y t| ≤ Real.exp (-(c * (t - a))) * A + β + ∫ s in a..t, H s := by
  -- one sign at a time
  have main : ∀ (l : ℝ), |l| = 1 → l * y t ≤ Real.exp (-(c * (t - a))) * A + β + ∫ s in a..t, H s := by
    intro l hl
    let φ : ℝ → ℝ := fun s => Real.exp (-(c * (s - a))) * A
    let z : ℝ → ℝ := fun s => l * y s - φ s - β - ∫ q in a..s, H q
    let E : ℝ → ℝ := fun s => l * D s + c * φ s - H s
    have hφd : ∀ s : ℝ, HasDerivAt φ (-c * φ s) s := by
      intro s
      have hh := ((((hasDerivAt_id' s).sub_const a).const_mul c).neg.exp).mul_const A
      unfold φ
      convert hh using 1
      simp only [Pi.neg_apply]
      ring
    have hφc : Continuous φ := by unfold φ; fun_prop
    have hφ0 : ∀ s, 0 ≤ φ s := fun s => mul_nonneg (Real.exp_pos _).le hA
    have hsub : ∀ {g : ℝ → ℝ}, IntervalIntegrable g volume a t → ∀ u ∈ Icc a t, ∀ w ∈ Icc a t,
        IntervalIntegrable g volume u w := by
      intro g hg u hu w hw
      apply hg.mono_set
      rw [uIcc_of_le hat]
      exact uIcc_subset_Icc hu hw
    have hEi : IntervalIntegrable E volume a t :=
      ((hD.const_mul l).add ((hφc.const_mul c).intervalIntegrable a t)).sub hH
    have ha : a ∈ Icc a t := ⟨le_rfl, hat⟩
    have hz : ∀ u ∈ Icc a t, ∀ w ∈ Icc a t, z w - z u = ∫ s in u..w, E s := by
      intro u hu w hw
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hsub hD a ha u hu) (hsub hD u hu w hw)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hsub hH a ha u hu) (hsub hH u hu w hw)
      have h3 : ∫ s in u..w, c * φ s = -(φ w - φ u) := by
        have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => (hφd s).neg)
          (a := u) (b := w) (by
            have : Continuous fun s => -(-c * φ s) := by fun_prop
            exact this.intervalIntegrable u w)
        have h5 : (fun s => c * φ s) = fun s => -(-c * φ s) := by ext s; ring
        rw [h5, h4]
        simp only [Pi.neg_apply]
        ring
      unfold E
      rw [intervalIntegral.integral_sub
        (((hsub hD u hu w hw).const_mul l).add ((hφc.const_mul c).intervalIntegrable u w)) (hsub hH u hu w hw),
        intervalIntegral.integral_add ((hsub hD u hu w hw).const_mul l)
          ((hφc.const_mul c).intervalIntegrable u w), intervalIntegral.integral_const_mul, h3]
      unfold z
      rw [he u hu, he w hw]
      linear_combination h2 - l * h1
    have hzcont : ContinuousOn z (Icc a t) := by
      have h1 : ContinuousOn (fun s => z a + ∫ q in a..s, E q) (Icc a t) := by
        apply continuousOn_const.add
        have := intervalIntegral.continuousOn_primitive_interval' hEi (a := a) left_mem_uIcc
        rwa [uIcc_of_le hat] at this
      apply h1.congr
      intro s hs
      linarith [hz a ha s hs]
    have hza : z a ≤ 0 := by
      have h1 : l * y a ≤ A := by
        apply (le_abs_self _).trans
        rw [abs_mul, hl, one_mul]
        exact hstart
      simp only [z, φ, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same]
      linarith
    have hneg : ∀ᵐ s ∂volume.restrict (Ioc a t), 0 < z s → E s ≤ 0 := by
      filter_upwards [hd, ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae
        ((ae_restrict_iff' measurableSet_Ioc).1 hd)] with s hs hsI hall hzs
      obtain ⟨hr, hH0, hDs⟩ := hs
      have hJ : 0 ≤ ∫ q in a..s, H q := by
        rw [intervalIntegral.integral_of_le hsI.1.le]
        apply integral_nonneg_of_ae
        have h1 : ∀ᵐ q ∂volume.restrict (Ioc a t), 0 ≤ H q := by
          filter_upwards [hd] with q hq using hq.2.1
        exact ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right hsI.2) h1
      have h1 : l * (D s + r s * y s) ≤ r s * β + H s := by
        apply (le_abs_self _).trans
        rw [abs_mul, hl, one_mul]
        exact hDs
      have h2 : φ s ≤ l * y s - β := by
        have : 0 < l * y s - φ s - β - ∫ q in a..s, H q := hzs
        linarith
      have h3 : c * φ s ≤ r s * (l * y s - β) :=
        mul_le_mul hr h2 (hφ0 s) (hc.le.trans hr)
      change l * D s + c * φ s - H s ≤ 0
      linarith [h1, h3, mul_comm l (D s + r s * y s)]
    have hzt : z t ≤ 0 := by
      by_contra! hpos
      let S := {s | s ∈ Icc a t ∧ z s ≤ 0}
      have hSne : S.Nonempty := ⟨a, ha, hza⟩
      have hSbdd : BddAbove S := ⟨t, fun s hs => hs.1.2⟩
      have hSclosed : IsClosed S := by
        have : S = Icc a t ∩ z ⁻¹' Iic 0 := by ext s; simp [S]
        rw [this]
        exact hzcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      obtain ⟨hs0I, hs0⟩ := hSclosed.csSup_mem hSne hSbdd
      set s0 := sSup S
      have h1 := hz s0 hs0I t ⟨hat, le_rfl⟩
      have h2 : ∫ s in s0..t, E s ≤ 0 := by
        rw [intervalIntegral.integral_of_le hs0I.2]
        apply integral_nonpos_of_ae
        have h3 := ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_left hs0I.1) hneg
        filter_upwards [h3, ae_restrict_mem measurableSet_Ioc] with s hs hsI
        apply hs
        by_contra! hle
        have : s ≤ s0 := le_csSup hSbdd ⟨⟨hs0I.1.trans hsI.1.le, hsI.2⟩, hle⟩
        exact absurd hsI.1 (not_lt.2 this)
      linarith
    have : l * y t - φ t - β - ∫ q in a..t, H q ≤ 0 := hzt
    change l * y t ≤ φ t + β + _
    linarith
  rcases abs_cases (y t) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; simpa using main 1 (by simp)
  · rw [h]; simpa using main (-1) (by simp)

/-! ### Maxwellians with parameters in a box -/

theorem norm_sub_e1_sq (v : Vec3) (u : ℝ) : ‖v - u • e1‖ ^ 2 = ‖v‖ ^ 2 - 2 * u * v 0 + u ^ 2 := by
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, real_inner_comm]
  unfold e1
  rw [inner_stdBasis_left, stdBasis_norm, Real.norm_eq_abs, mul_one, sq_abs]
  ring

/-- The logarithm of a Maxwellian as a function of its parameters. -/
noncomputable def gasLog (ρ u θ : ℝ) (v : Vec3) : ℝ :=
  Real.log ρ - 3 / 2 * Real.log (2 * Real.pi * θ) - (‖v‖ ^ 2 - 2 * u * v 0 + u ^ 2) / (2 * θ)

theorem gas_eq_exp {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) (v : Vec3) :
    S.gas v = Real.exp (gasLog S.ρ S.u S.θ v) := by
  have h2 : 0 < 2 * Real.pi * S.θ := by positivity
  unfold State.gas maxwellian gasLog
  have e1 : Real.exp (Real.log (2 * Real.pi * S.θ) * (-(3 : ℝ) / 2)) =
      (Real.exp (3 / 2 * Real.log (2 * Real.pi * S.θ)))⁻¹ := by
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [norm_sub_e1_sq, Real.exp_sub, Real.exp_sub, Real.exp_log hρ, Real.rpow_def_of_pos h2, e1, neg_div,
    Real.exp_neg]
  simp only [div_eq_mul_inv]

theorem box_θ_pos {m B : ℝ} (hm : 0 < m) {S : State} (h : S.InBox m B) : 0 < S.θ := hm.trans_le h.2.2.2.1

theorem box_ρ_pos {m B : ℝ} (hm : 0 < m) {S : State} (h : S.InBox m B) : 0 < S.ρ := hm.trans_le h.1

theorem gas_meas (S : State) : Measurable S.gas := core_M_meas _ _ _

/-- A Maxwellian with parameters in a box lies between two fixed Gaussians. -/
theorem box_gas_between {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v,
      c * maxwellian 1 0 (m / 2) v ≤ S.gas v ∧ S.gas v ≤ C * maxwellian 1 0 (2 * B) v := by
  have hB0 : 0 < B := by linarith
  let N : ℝ → ℝ := fun θ => (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2)
  have hN : ∀ θ, 0 < θ → 0 < N θ := fun θ hθ => by unfold N; positivity
  have hNanti : ∀ a b, 0 < a → a ≤ b → N b ≤ N a := by
    intro a b ha hab
    unfold N
    apply Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by norm_num)
  have hcancel : ∀ a n e : ℝ, 0 < n → a / n * (n * e) = a * e := by
    intro a n e hn
    field_simp
  refine ⟨m * N B * Real.exp (-(B ^ 2 / m)) / N (m / 2), by
    have := hN B hB0; have := hN (m / 2) (by positivity); positivity,
    B * N m * Real.exp (B / 2) / N (2 * B), by
    have := hN m hm; have := hN (2 * B) (by positivity); positivity, ?_⟩
  intro S hS v
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  have hρ : 0 < S.ρ := hm.trans_le h1
  have hθ : 0 < S.θ := hm.trans_le h4
  have hv0 : |v 0| ≤ ‖v‖ := PiLp.norm_apply_le v 0
  have hu2 : S.u ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  have hsq := norm_sub_e1_sq v S.u
  have hcr : |2 * S.u * v 0| ≤ S.u ^ 2 * 2 + ‖v‖ ^ 2 / 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have h6 : |S.u| * |v 0| ≤ |S.u| * ‖v‖ := mul_le_mul_of_nonneg_left hv0 (abs_nonneg _)
    nlinarith [sq_nonneg (2 * |S.u| - ‖v‖), sq_abs S.u]
  have hcr2 : |2 * S.u * v 0| ≤ S.u ^ 2 + ‖v‖ ^ 2 := by
    rw [abs_mul, abs_mul, abs_two]
    have h6 : |S.u| * |v 0| ≤ |S.u| * ‖v‖ := mul_le_mul_of_nonneg_left hv0 (abs_nonneg _)
    nlinarith [sq_nonneg (|S.u| - ‖v‖), sq_abs S.u]
  have hlo : ‖v‖ ^ 2 / 2 - B ^ 2 ≤ ‖v - S.u • e1‖ ^ 2 := by
    rw [hsq]; nlinarith [abs_le.1 hcr]
  have hup : ‖v - S.u • e1‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * B ^ 2 := by
    rw [hsq]; nlinarith [abs_le.1 hcr2]
  have hx : 0 ≤ ‖v - S.u • e1‖ ^ 2 := sq_nonneg _
  have hgas : S.gas v = S.ρ * N S.θ * Real.exp (-‖v - S.u • e1‖ ^ 2 / (2 * S.θ)) := rfl
  have hG : ∀ θ, maxwellian 1 0 θ v = N θ * Real.exp (-‖v‖ ^ 2 / (2 * θ)) := by
    intro θ; unfold maxwellian N; rw [sub_zero, one_mul]
  have hNm := hN (m / 2) (by positivity)
  have hNB := hN (2 * B) (by positivity)
  rw [hgas, hG, hG]
  constructor
  · have h7 : m * N B * Real.exp (-(B ^ 2 / m)) / N (m / 2) *
        (N (m / 2) * Real.exp (-‖v‖ ^ 2 / (2 * (m / 2)))) =
        m * N B * Real.exp (-(B ^ 2 / m) + -‖v‖ ^ 2 / (2 * (m / 2))) := by
      rw [Real.exp_add, hcancel _ _ _ hNm]; ring
    rw [h7]
    have hNn := (hN B hB0).le
    have h8 : m * N B ≤ S.ρ * N S.θ := mul_le_mul h1 (hNanti _ _ hθ h5) hNn hρ.le
    apply mul_le_mul h8 _ (Real.exp_pos _).le (mul_nonneg hρ.le (hN _ hθ).le)
    apply Real.exp_le_exp.2
    have h9 : ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) ≤ (2 * ‖v‖ ^ 2 + 2 * B ^ 2) / (2 * m) := by
      apply div_le_div₀ (by positivity) hup (by positivity) (by linarith)
    have h10 : (2 * ‖v‖ ^ 2 + 2 * B ^ 2) / (2 * m) = B ^ 2 / m + ‖v‖ ^ 2 / (2 * (m / 2)) := by
      field_simp; ring
    rw [neg_div, neg_div]
    linarith
  · have h7 : B * N m * Real.exp (B / 2) / N (2 * B) * (N (2 * B) * Real.exp (-‖v‖ ^ 2 / (2 * (2 * B)))) =
        B * N m * Real.exp (B / 2 + -‖v‖ ^ 2 / (2 * (2 * B))) := by
      rw [Real.exp_add, hcancel _ _ _ hNB]; ring
    rw [h7]
    have h8 : S.ρ * N S.θ ≤ B * N m := mul_le_mul h2 (hNanti _ _ hm h4) (hN _ hθ).le hB0.le
    apply mul_le_mul h8 _ (Real.exp_pos _).le (mul_nonneg hB0.le (hN _ hm).le)
    apply Real.exp_le_exp.2
    have h9 : ‖v - S.u • e1‖ ^ 2 / (2 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * S.θ) := by
      apply div_le_div_of_nonneg_left hx (by positivity) (by linarith)
    have h10 : (‖v‖ ^ 2 / 2 - B ^ 2) / (2 * B) ≤ ‖v - S.u • e1‖ ^ 2 / (2 * B) := by
      apply div_le_div_of_nonneg_right hlo (by positivity)
    have h11 : (‖v‖ ^ 2 / 2 - B ^ 2) / (2 * B) = ‖v‖ ^ 2 / (2 * (2 * B)) - B / 2 := by
      field_simp
    rw [neg_div, neg_div]
    linarith

theorem box_gas_le {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (k : ℝ) (hk : 0 ≤ k) :
    ∃ A > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v, ang v ^ k * S.gas v ≤ A := by
  obtain ⟨_, _, C, hC, h⟩ := box_gas_between hm hB
  obtain ⟨K, hK, hb⟩ := maxwellian_weighted_bound k 1 (2 * B) 0 hk one_pos (by linarith)
  refine ⟨C * K, by positivity, ?_⟩
  intro S hS v
  have ha : 0 ≤ ang v ^ k := Real.rpow_nonneg (ang_pos v).le _
  calc ang v ^ k * S.gas v ≤ ang v ^ k * (C * maxwellian 1 0 (2 * B) v) := mul_le_mul_of_nonneg_left (h S hS v).2 ha
    _ = C * (ang v ^ k * maxwellian 1 0 (2 * B) v) := by ring
    _ ≤ C * K := mul_le_mul_of_nonneg_left (hb v) hC.le

theorem box_gas_pos {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) (v : Vec3) : 0 < S.gas v :=
  maxwellian_pos (box_ρ_pos hm hS) (box_θ_pos hm hS) _ _

theorem gauss_nu_lower {temp : ℝ} (ht : 0 < temp) :
    ∃ c > (0 : ℝ), ∀ v, Integrable (fun w : Vec3 => ‖v - w‖ * maxwellian 1 0 temp w) ∧
      c * ang v ≤ nu (maxwellian 1 0 temp) v := by
  obtain ⟨a, L, ha, hL, h⟩ := core_M_nu_lower 1 temp 0 one_pos ht
  let R := 1 + 2 * L / a
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨c, hc, hcR⟩ := core_planar_damping 1 temp 0 one_pos ht R hR
  refine ⟨min (a / 4) (c / (1 + R)), by positivity, fun v => ⟨(h v).1, ?_⟩⟩
  have hav := core_ang_le v
  have hap := ang_pos v
  by_cases hv : ‖v‖ ≤ R
  · calc min (a / 4) (c / (1 + R)) * ang v ≤ c / (1 + R) * (1 + R) :=
          mul_le_mul (min_le_right _ _) (hav.trans (by linarith)) hap.le (by positivity)
      _ = c := by field_simp
      _ ≤ _ := hcR v hv
  · push Not at hv
    have h1 : 1 ≤ R := by unfold R; linarith [show 0 ≤ 2 * L / a by positivity]
    have h2 : a * R = a + 2 * L := by unfold R; field_simp
    calc min (a / 4) (c / (1 + R)) * ang v ≤ a / 4 * (2 * ‖v‖) :=
          mul_le_mul (min_le_left _ _) (hav.trans (by linarith)) hap.le (by positivity)
      _ ≤ a * ‖v‖ - L := by nlinarith [mul_le_mul_of_nonneg_left hv.le ha.le]
      _ ≤ _ := (h v).2

theorem box_nu_lower {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ c > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v,
      Integrable (fun w : Vec3 => ‖v - w‖ * S.gas w) ∧ c * ang v ≤ nu S.gas v := by
  obtain ⟨c, hc, C, hC, h⟩ := box_gas_between hm hB
  obtain ⟨c', hc', h'⟩ := gauss_nu_lower (temp := m / 2) (by positivity)
  obtain ⟨_, _, h''⟩ := gauss_nu_lower (temp := 2 * B) (by linarith)
  refine ⟨c * c', by positivity, fun S hS v => ?_⟩
  have hm1 := gas_meas S
  have hi : Integrable (fun w : Vec3 => ‖v - w‖ * S.gas w) := by
    apply ((h'' v).1.const_mul C).mono' (by fun_prop)
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (box_gas_pos hm hS w).le)]
    calc _ ≤ ‖v - w‖ * (C * maxwellian 1 0 (2 * B) w) :=
          mul_le_mul_of_nonneg_left (h S hS w).2 (norm_nonneg _)
      _ = _ := by ring
  refine ⟨hi, ?_⟩
  calc c * c' * ang v = c * (c' * ang v) := by ring
    _ ≤ c * nu (maxwellian 1 0 (m / 2)) v := mul_le_mul_of_nonneg_left (h' v).2 hc.le
    _ = ∫ w, c * (‖v - w‖ * maxwellian 1 0 (m / 2) w) := by unfold nu; rw [integral_const_mul]
    _ ≤ nu S.gas v := by
      apply integral_mono ((h' v).1.const_mul c) hi
      intro w
      calc c * (‖v - w‖ * maxwellian 1 0 (m / 2) w) = ‖v - w‖ * (c * maxwellian 1 0 (m / 2) w) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (h S hS w).1 (norm_nonneg _)

theorem abs_exp_sub_le (x y : ℝ) : |Real.exp x - Real.exp y| ≤ |x - y| * (Real.exp x + Real.exp y) := by
  have key : ∀ a b : ℝ, b ≤ a → |Real.exp a - Real.exp b| ≤ |a - b| * (Real.exp a + Real.exp b) := by
    intro a b hab
    rw [abs_of_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hab)), abs_of_nonneg (sub_nonneg.2 hab)]
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
    have h3 := Real.exp_pos a
    have h4 := Real.exp_pos b
    nlinarith [mul_nonneg (sub_nonneg.2 hab) h4.le, mul_le_mul_of_nonneg_left h1 h3.le]
  rcases le_total y x with h | h
  · exact key x y h
  · rw [abs_sub_comm, abs_sub_comm x y, add_comm]; exact key y x h

theorem abs_log_sub_le {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / a := by
  have key : ∀ x y : ℝ, a ≤ x → a ≤ y → y ≤ x → |Real.log x - Real.log y| ≤ |x - y| / a := by
    intro x y hx hy hxy
    have hy0 := ha.trans_le hy
    have hx0 := ha.trans_le hx
    rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hy0 hxy)), abs_of_nonneg (sub_nonneg.2 hxy),
      ← Real.log_div hx0.ne' hy0.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx0 hy0)
    have h2 : x / y - 1 = (x - y) / y := by field_simp
    rw [h2] at h1
    exact h1.trans (div_le_div_of_nonneg_left (sub_nonneg.2 hxy) ha hy)
  rcases le_total y x with h | h
  · exact key x y hx hy h
  · rw [abs_sub_comm, abs_sub_comm x y]; exact key y x hy hx h

/-- Maxwellians with parameters in a box depend Lipschitz continuously on the parameters, in every weighted norm. -/
theorem box_gas_dist {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) (k : ℝ) (hk : 0 ≤ k) :
    ∃ C > (0 : ℝ), ∀ S S' : State, S.InBox m B → S'.InBox m B → ∀ v,
      ang v ^ k * |S.gas v - S'.gas v| ≤ C * stateDist S S' := by
  obtain ⟨A, hA, hAb⟩ := box_gas_le hm hB (k + 2) (by linarith)
  let D := 1 / m + 3 / 2 / m + 2 * B / m + 2 * B ^ 2 / m ^ 2
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D * (2 * A), by positivity, ?_⟩
  intro S S' hS hS' v
  have hρ := box_ρ_pos hm hS
  have hθ := box_θ_pos hm hS
  have hρ' := box_ρ_pos hm hS'
  have hθ' := box_θ_pos hm hS'
  have hav := ang_pos v
  have hav1 := one_le_ang v
  have hsq := ang_sq v
  have hv0 : |v 0| ≤ ang v := core_coord_le v
  have hvsq : ‖v‖ ^ 2 ≤ ang v ^ 2 := by rw [hsq]; linarith
  have h1 : |gasLog S.ρ S.u S.θ v - gasLog S'.ρ S'.u S'.θ v| ≤ D * stateDist S S' * ang v ^ 2 := by
    have e1 := abs_log_sub_le hm hS.1 hS'.1
    have e2 : |Real.log (2 * Real.pi * S.θ) - Real.log (2 * Real.pi * S'.θ)| ≤ |S.θ - S'.θ| / m := by
      rw [Real.log_mul (by positivity) hθ.ne', Real.log_mul (by positivity) hθ'.ne', add_sub_add_left_eq_sub]
      exact abs_log_sub_le hm hS.2.2.2.1 hS'.2.2.2.1
    have hu := hS.2.2.1
    have hu' := hS'.2.2.1
    have e3 : |(‖v‖ ^ 2 - 2 * S.u * v 0 + S.u ^ 2) / (2 * S.θ) - (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) / (2 * S'.θ)| ≤
        (2 * B / m * |S.u - S'.u| + 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ|) * ang v ^ 2 := by
      have g0 : (‖v‖ ^ 2 - 2 * S.u * v 0 + S.u ^ 2) / (2 * S.θ) - (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) / (2 * S'.θ) =
          (S.u - S'.u) * (S.u + S'.u - 2 * v 0) / (2 * S.θ) +
            (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) * (S'.θ - S.θ) / (2 * S.θ * S'.θ) := by
        field_simp
        ring
      rw [g0]
      refine (abs_add_le _ _).trans ?_
      have g1 : |(S.u - S'.u) * (S.u + S'.u - 2 * v 0) / (2 * S.θ)| ≤ 2 * B / m * |S.u - S'.u| * ang v ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * S.θ)]
        have g2 : |S.u + S'.u - 2 * v 0| ≤ 4 * B * ang v ^ 2 := by
          have : |S.u + S'.u - 2 * v 0| ≤ |S.u| + |S'.u| + 2 * |v 0| := by
            refine (abs_sub _ _).trans ?_
            rw [abs_mul, abs_two]
            linarith [abs_add_le S.u S'.u]
          nlinarith [mul_le_mul hB hav1 zero_le_one (by linarith)]
        rw [div_le_iff₀ (by positivity)]
        have g3 : 2 * B / m * |S.u - S'.u| * ang v ^ 2 * (2 * m) ≤ 2 * B / m * |S.u - S'.u| * ang v ^ 2 * (2 * S.θ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          linarith [hS.2.2.2.1]
        refine le_trans ?_ g3
        have g4 : 2 * B / m * |S.u - S'.u| * ang v ^ 2 * (2 * m) = |S.u - S'.u| * (4 * B * ang v ^ 2) := by
          field_simp; ring
        rw [g4]
        exact mul_le_mul_of_nonneg_left g2 (abs_nonneg _)
      have g5 : |(‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) * (S'.θ - S.θ) / (2 * S.θ * S'.θ)| ≤
          2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 := by
        rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * S.θ * S'.θ), ← norm_sub_e1_sq,
          abs_of_nonneg (sq_nonneg _), norm_sub_e1_sq, abs_sub_comm S'.θ]
        have g6 : ‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2 ≤ 4 * B ^ 2 * ang v ^ 2 := by
          have q1 : |2 * S'.u * v 0| ≤ 2 * B * ang v := by
            rw [abs_mul, abs_mul, abs_two]
            have := mul_le_mul hu' hv0 (abs_nonneg _) (by linarith)
            linarith
          have q2 : S'.u ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu' 2
          have q3 := abs_le.1 q1
          have q4 : 1 ≤ ang v ^ 2 := by nlinarith
          have q5 : 1 ≤ B ^ 2 := by nlinarith
          have q6 : ang v ^ 2 ≤ B ^ 2 * ang v ^ 2 := le_mul_of_one_le_left (by positivity) q5
          have q7 : B ^ 2 ≤ B ^ 2 * ang v ^ 2 := le_mul_of_one_le_right (by positivity) q4
          have q8 : 2 * B * ang v ≤ B ^ 2 + ang v ^ 2 := by nlinarith [sq_nonneg (B - ang v)]
          nlinarith
        rw [div_le_iff₀ (by positivity)]
        have g3 : 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 * (2 * m * m) ≤
            2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 * (2 * S.θ * S'.θ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply mul_le_mul _ hS'.2.2.2.1 hm.le (by positivity)
          linarith [hS.2.2.2.1]
        refine le_trans ?_ g3
        have g4 : 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ| * ang v ^ 2 * (2 * m * m) =
            (4 * B ^ 2 * ang v ^ 2) * |S.θ - S'.θ| := by
          field_simp; ring
        rw [g4]
        exact mul_le_mul_of_nonneg_right g6 (abs_nonneg _)
      calc _ ≤ _ := add_le_add g1 g5
        _ = _ := by ring
    have e4 : gasLog S.ρ S.u S.θ v - gasLog S'.ρ S'.u S'.θ v =
        (Real.log S.ρ - Real.log S'.ρ) - 3 / 2 * (Real.log (2 * Real.pi * S.θ) - Real.log (2 * Real.pi * S'.θ)) -
        ((‖v‖ ^ 2 - 2 * S.u * v 0 + S.u ^ 2) / (2 * S.θ) - (‖v‖ ^ 2 - 2 * S'.u * v 0 + S'.u ^ 2) / (2 * S'.θ)) := by
      unfold gasLog; ring
    rw [e4]
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have q4 : 1 ≤ ang v ^ 2 := by nlinarith
    have hd1 := abs_nonneg (S.ρ - S'.ρ)
    have hd2 := abs_nonneg (S.u - S'.u)
    have hd3 := abs_nonneg (S.θ - S'.θ)
    have f1 : |S.ρ - S'.ρ| / m ≤ 1 / m * stateDist S S' * ang v ^ 2 := by
      have : |S.ρ - S'.ρ| ≤ stateDist S S' * ang v ^ 2 := by
        unfold stateDist; nlinarith
      calc _ ≤ (stateDist S S' * ang v ^ 2) / m := div_le_div_of_nonneg_right this hm.le
        _ = _ := by ring
    have f2 : 3 / 2 * (|S.θ - S'.θ| / m) ≤ 3 / 2 / m * stateDist S S' * ang v ^ 2 := by
      have : |S.θ - S'.θ| ≤ stateDist S S' * ang v ^ 2 := by
        unfold stateDist; nlinarith
      calc _ ≤ 3 / 2 * ((stateDist S S' * ang v ^ 2) / m) := by gcongr
        _ = _ := by ring
    have f3 : (2 * B / m * |S.u - S'.u| + 2 * B ^ 2 / m ^ 2 * |S.θ - S'.θ|) * ang v ^ 2 ≤
        (2 * B / m + 2 * B ^ 2 / m ^ 2) * stateDist S S' * ang v ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have t1 : |S.u - S'.u| ≤ stateDist S S' := by unfold stateDist; linarith
      have t2 : |S.θ - S'.θ| ≤ stateDist S S' := by unfold stateDist; linarith
      rw [add_mul]
      gcongr
    have : D * stateDist S S' * ang v ^ 2 = 1 / m * stateDist S S' * ang v ^ 2 + 3 / 2 / m * stateDist S S' * ang v ^ 2 +
        (2 * B / m + 2 * B ^ 2 / m ^ 2) * stateDist S S' * ang v ^ 2 := by unfold D; ring
    rw [this]
    linarith
  have h2 := abs_exp_sub_le (gasLog S.ρ S.u S.θ v) (gasLog S'.ρ S'.u S'.θ v)
  rw [← gas_eq_exp hρ hθ, ← gas_eq_exp hρ' hθ'] at h2
  have hsd : 0 ≤ stateDist S S' := by unfold stateDist; positivity
  have ha : 0 ≤ ang v ^ k := Real.rpow_nonneg hav.le _
  have hs := (box_gas_pos hm hS v).le
  have hs' := (box_gas_pos hm hS' v).le
  have hak : ang v ^ (k + 2) = ang v ^ k * ang v ^ 2 := by
    rw [Real.rpow_add hav, Real.rpow_two]
  calc ang v ^ k * |S.gas v - S'.gas v|
      ≤ ang v ^ k * (D * stateDist S S' * ang v ^ 2 * (S.gas v + S'.gas v)) := by
        apply mul_le_mul_of_nonneg_left _ ha
        exact h2.trans (mul_le_mul_of_nonneg_right h1 (by linarith))
    _ = D * stateDist S S' * (ang v ^ (k + 2) * S.gas v + ang v ^ (k + 2) * S'.gas v) := by rw [hak]; ring
    _ ≤ D * stateDist S S' * (A + A) := by
        apply mul_le_mul_of_nonneg_left (add_le_add (hAb S hS v) (hAb S' hS' v)) (by positivity)
    _ = _ := by ring

theorem dens_gas {S : State} (hθ : 0 < S.θ) : dens S.gas = S.ρ := integral_maxwellian hθ _

theorem integrable_ang_mul_of_le {A : ℝ} {g : Vec3 → ℝ} (hg : Measurable g) {k : ℝ} (hk : k + 3 < 6)
    (h : ∀ᵐ v : Vec3, ang v ^ (6 : ℝ) * |g v| ≤ A) : Integrable (fun v => ang v ^ k * |g v|) := by
  have hi := (integrable_ang_rpow_neg (α := 6 - k) (by linarith)).const_mul A
  have hmeas : Measurable (fun v => ang v ^ k * |g v|) := (core_ang_meas.pow_const _).mul (core_meas_abs hg)
  apply hi.mono' hmeas.aestronglyMeasurable
  filter_upwards [h] with v hv
  have hav := ang_pos v
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hav.le _) (abs_nonneg _))]
  have h1 := core_weight_unwrap hv
  calc ang v ^ k * |g v| ≤ ang v ^ k * (A * ang v ^ (-6 : ℝ)) := by gcongr
    _ = A * (ang v ^ k * ang v ^ (-6 : ℝ)) := by ring
    _ = A * ang v ^ (-(6 - k)) := by rw [← Real.rpow_add hav]; congr 2; ring

theorem massFlux_gas {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) {S : State} (hS : S.InBox m B) :
    massFlux S.gas = S.ρ * S.u := by
  have hθ := box_θ_pos hm hS
  have h := integral_maxwellian_smul (ρ := S.ρ) hθ (S.u • e1)
  have h1 : (∫ v : Vec3, S.gas v • v) = S.ρ • (S.u • e1) := h
  obtain ⟨A, hA, hAb⟩ := box_gas_le hm hB 6 (by norm_num)
  have hm1 := gas_meas S
  have hi : Integrable (fun v : Vec3 => S.gas v • v) := by
    have h2 := integrable_ang_mul_of_le (k := 1) hm1 (by norm_num) (Eventually.of_forall fun v => by
      rw [abs_of_nonneg (box_gas_pos hm hS v).le]; exact hAb S hS v)
    apply h2.mono' (by fun_prop)
    filter_upwards with v
    rw [norm_smul, Real.norm_eq_abs, Real.rpow_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_le_ang v) (abs_nonneg _)
  have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).integral_comp_comm hi
  rw [h1] at h3
  have h4 : massFlux S.gas = ∫ v : Vec3, (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) (S.gas v • v) := by
    unfold massFlux
    apply integral_congr_ae
    filter_upwards with v
    simp [mul_comm]
  rw [h4, h3]
  simp [e1, stdBasis]

/-! ### The derivative of the reference along a path -/

/-- The derivative of `k(t, y)` in the direction `(1, β)`. -/
noncomputable def dirD (k : ℝ → ℝ → ℝ) (t y β : ℝ) : ℝ := fderiv ℝ (Function.uncurry k) (t, y) (1, β)

/-- The derivative of the Maxwellian of the reference in the direction `(1, β)`. -/
noncomputable def refD (F : Ref) (t y β : ℝ) (v : Vec3) : ℝ :=
  F.gas t y v * (-(dirD F.τ t y β / F.τ t y) - 3 / 2 * (dirD F.θ t y β / F.θ t y)
    + (v 0 - F.u t y) * dirD F.u t y β / F.θ t y
    + (‖v‖ ^ 2 - 2 * F.u t y * v 0 + F.u t y ^ 2) * dirD F.θ t y β / (2 * F.θ t y ^ 2))

theorem dirD_hasDerivAt {k : ℝ → ℝ → ℝ} {t y : ℝ} (hk : DifferentiableAt ℝ (Function.uncurry k) (t, y)) (β : ℝ) :
    HasDerivAt (fun s => k (t + s) (y + β * s)) (dirD k t y β) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => (t + s, y + β * s)) (1, β) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => t + s) 1 0 := (hasDerivAt_id 0).const_add t
    have h3 : HasDerivAt (fun s : ℝ => y + β * s) β 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul β).const_add y
    exact h2.prodMk h3
  have h4 : HasFDerivAt (Function.uncurry k) (fderiv ℝ (Function.uncurry k) (t, y)) (t + 0, y + β * 0) := by
    simpa using hk.hasFDerivAt
  exact h4.comp_hasDerivAt (0 : ℝ) h1

theorem dirD_eq {k : ℝ → ℝ → ℝ} {t y : ℝ} (hk : DifferentiableAt ℝ (Function.uncurry k) (t, y)) (β : ℝ) :
    dirD k t y β = deriv (fun s => k s y) t + β * deriv (k t) y := by
  have h1 : HasDerivAt (fun s => k s y) (fderiv ℝ (Function.uncurry k) (t, y) (1, 0)) t := by
    have h2 : HasDerivAt (fun s : ℝ => (s, y)) (1, 0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact HasFDerivAt.comp_hasDerivAt t (f := fun s : ℝ => (s, y)) hk.hasFDerivAt h2
  have h3 : HasDerivAt (k t) (fderiv ℝ (Function.uncurry k) (t, y) (0, 1)) y := by
    have h4 : HasDerivAt (fun s : ℝ => (t, s)) (0, 1) y := (hasDerivAt_const y t).prodMk (hasDerivAt_id y)
    exact HasFDerivAt.comp_hasDerivAt y (f := fun s : ℝ => (t, s)) hk.hasFDerivAt h4
  rw [h1.deriv, h3.deriv]
  unfold dirD
  have h5 : ((1 : ℝ), β) = (1, 0) + β • ((0 : ℝ), (1 : ℝ)) := by simp
  rw [h5, map_add, map_smul, smul_eq_mul]

/-- What we need of a reference at one point. -/
structure RefPoint (F : Ref) (t y : ℝ) : Prop where
  sτ : ContDiffAt ℝ 2 (Function.uncurry F.τ) (t, y)
  su : ContDiffAt ℝ 2 (Function.uncurry F.u) (t, y)
  sθ : ContDiffAt ℝ 2 (Function.uncurry F.θ) (t, y)
  τpos : 0 < F.τ t y
  θpos : 0 < F.θ t y

theorem RefPoint.gas_contDiffAt {F : Ref} {t y : ℝ} (h : RefPoint F t y) (v : Vec3) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.gas q.1 q.2 v) (t, y) := by
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by norm_num
  have h1 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.τ q.1 q.2) (t, y) := h.sτ.of_le h12
  have h2 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.u q.1 q.2) (t, y) := h.su.of_le h12
  have h3 : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => F.θ q.1 q.2) (t, y) := h.sθ.of_le h12
  have hθ := h.θpos
  unfold Ref.gas Ref.state State.gas maxwellian
  apply ContDiffAt.mul
  · apply (h1.inv h.τpos.ne').mul
    apply (contDiffAt_const.mul h3).rpow_const_of_ne
    positivity
  · apply ContDiffAt.exp
    apply ContDiffAt.div
    · exact ((contDiffAt_const.sub (h2.smul contDiffAt_const)).norm_sq ℝ).neg
    · exact contDiffAt_const.mul h3
    · positivity

theorem RefPoint.gas_fderiv {F : Ref} {t y : ℝ} (h : RefPoint F t y) (v : Vec3) (β : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => F.gas q.1 q.2 v) (t, y) (1, β) = refD F t y β v := by
  have h0 := dirD_hasDerivAt (k := fun a b => F.gas a b v) ((h.gas_contDiffAt v).differentiableAt one_ne_zero) β
  have d1 := dirD_hasDerivAt (h.sτ.differentiableAt two_ne_zero) β
  have d2 := dirD_hasDerivAt (h.su.differentiableAt two_ne_zero) β
  have d3 := dirD_hasDerivAt (h.sθ.differentiableAt two_ne_zero) β
  have hτ := h.τpos
  have hθ := h.θpos
  let T : ℝ → ℝ := fun s => F.τ (t + s) (y + β * s)
  let U : ℝ → ℝ := fun s => F.u (t + s) (y + β * s)
  let Θ : ℝ → ℝ := fun s => F.θ (t + s) (y + β * s)
  have hT0 : T 0 = F.τ t y := by simp [T]
  have hU0 : U 0 = F.u t y := by simp [U]
  have hΘ0 : Θ 0 = F.θ t y := by simp [Θ]
  have d1' : HasDerivAt T (dirD F.τ t y β) 0 := d1
  have d2' : HasDerivAt U (dirD F.u t y β) 0 := d2
  have d3' : HasDerivAt Θ (dirD F.θ t y β) 0 := d3
  have hTne : T 0 ≠ 0 := by rw [hT0]; exact hτ.ne'
  have hΘne : Θ 0 ≠ 0 := by rw [hΘ0]; exact hθ.ne'
  let G : ℝ → ℝ := fun s => -Real.log (T s) - 3 / 2 * Real.log (2 * Real.pi * Θ s) -
    (‖v‖ ^ 2 - 2 * U s * v 0 + U s ^ 2) / (2 * Θ s)
  have hG : HasDerivAt G (-(dirD F.τ t y β / F.τ t y) - 3 / 2 * (dirD F.θ t y β / F.θ t y)
    + (v 0 - F.u t y) * dirD F.u t y β / F.θ t y
    + (‖v‖ ^ 2 - 2 * F.u t y * v 0 + F.u t y ^ 2) * dirD F.θ t y β / (2 * F.θ t y ^ 2)) 0 := by
    have e1 := (d1'.log hTne).neg
    have e2 := ((d3'.const_mul (2 * Real.pi)).log (by positivity)).const_mul (3 / 2 : ℝ)
    have e3 := (((((d2'.const_mul 2).mul_const (v 0)).const_sub (‖v‖ ^ 2)).add (d2'.pow 2)).div
      (d3'.const_mul 2) (by positivity))
    have e4 := (e1.sub e2).sub e3
    convert e4 using 1
    simp only [Pi.add_apply, Pi.pow_apply]
    rw [hT0, hU0, hΘ0]
    have hpi := Real.pi_pos.ne'
    field_simp
    ring
  have hexp := hG.exp
  have hval : ∀ᶠ s in 𝓝 (0 : ℝ), F.gas (t + s) (y + β * s) v = Real.exp (G s) := by
    have hTc := d1'.continuousAt.eventually (lt_mem_nhds (by rw [hT0]; exact hτ))
    have hΘc := d3'.continuousAt.eventually (lt_mem_nhds (by rw [hΘ0]; exact hθ))
    filter_upwards [hTc, hΘc] with s hs1 hs2
    have h5 : (F.state (t + s) (y + β * s)).gas v = _ :=
      gas_eq_exp (S := F.state (t + s) (y + β * s)) (inv_pos.2 hs1) hs2 v
    change (F.state (t + s) (y + β * s)).gas v = _
    rw [h5]
    unfold gasLog Ref.state G
    simp only [Real.log_inv]
    rfl
  have hfin := hexp.congr_of_eventuallyEq hval
  have huniq := h0.unique hfin
  have h6 : fderiv ℝ (fun q : ℝ × ℝ => F.gas q.1 q.2 v) (t, y) (1, β) = dirD (fun a b => F.gas a b v) t y β := rfl
  rw [h6, huniq]
  have h7 := hval.self_of_nhds
  simp only [add_zero, mul_zero] at h7
  rw [← h7]
  rfl

/-- The numbers for the box of a reference. -/
theorem ref_box {c : RefConst} (hc : c.Good) :
    ∃ m > (0 : ℝ), ∃ B ≥ (1 : ℝ), ∀ (t₀ T : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), IsRef c t₀ T F A r →
      ∀ t ∈ Icc t₀ T, ∀ y, (F.state t y).InBox m B := by
  have h1 := hc.m_pos
  have h2 := hc.one_le_B
  refine ⟨min c.m c.B⁻¹, by positivity, max c.B c.m⁻¹, h2.trans (le_max_left _ _), ?_⟩
  intro t₀ T F A r hF t ht y
  obtain ⟨h3, h4⟩ := hF.box_τ t ht y
  have h5 := hF.box_u t ht y
  obtain ⟨h6, h7⟩ := hF.box_θ t ht y
  have h8 : 0 < F.τ t y := h1.trans_le h3
  exact ⟨(min_le_right _ _).trans (inv_anti₀ h8 h4), (inv_anti₀ h1 h3).trans (le_max_right _ _),
    h5.trans (le_max_left _ _), (min_le_left _ _).trans h6, h7.trans (le_max_left _ _)⟩

theorem ref_point {c : RefConst} (hc : c.Good) {t₀ T : ℝ} {F : Ref} {A r : ℝ → ℝ → ℝ} (hF : IsRef c t₀ T F A r)
    {t : ℝ} (ht : t ∈ Icc t₀ T) (y : ℝ) : RefPoint F t y :=
  ⟨hF.smooth_τ t ht y, hF.smooth_u t ht y, hF.smooth_θ t ht y, hc.m_pos.trans_le (hF.box_τ t ht y).1,
    hc.m_pos.trans_le (hF.box_θ t ht y).1⟩

/-- All first derivatives of the reference are at most a constant times `1 / t`. -/
theorem ref_slopes {c : RefConst} (hc : c.Good) :
    ∃ E ≥ (0 : ℝ), ∀ (t₀ T : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), 0 < t₀ → IsRef c t₀ T F A r →
      ∀ t ∈ Icc t₀ T, ∀ y β, |dirD F.τ t y β| ≤ E / t * (1 + |β|) ∧ |dirD F.u t y β| ≤ E / t * (1 + |β|) ∧
        |dirD F.θ t y β| ≤ E / t * (1 + |β|) := by
  have h1 := hc.m_pos
  have h2 := hc.one_le_B
  have h3 := hc.one_le_C
  let e := c.C ^ 2
  have he : 0 < e := by unfold e; positivity
  let E := e * (1 + 2 / 3 * (c.B / c.m) + (1 + 1 / c.m + c.B / c.m ^ 2))
  have hE1 : e ≤ E := by
    unfold E
    apply le_mul_of_one_le_right he.le
    have : 0 ≤ 2 / 3 * (c.B / c.m) + (1 + 1 / c.m + c.B / c.m ^ 2) := by positivity
    linarith
  refine ⟨E, he.le.trans hE1, ?_⟩
  intro t₀ T F A r ht₀ hF t ht y β
  have ht0 : 0 < t := ht₀.trans_le ht.1
  have hp := ref_point hc hF ht y
  have hA0 := hF.A_nonneg t ht y
  have hA : c.C * A t y ≤ e / t := by
    calc c.C * A t y ≤ c.C * (c.C / t) := mul_le_mul_of_nonneg_left (hF.A_le t ht y) (by linarith)
      _ = e / t := by unfold e; ring
  have hsl := hF.slopes t ht y
  have ha : |F.a t y| ≤ e / t := by linarith [abs_nonneg (deriv (F.τ t) y), abs_nonneg (F.b t y)]
  have hty : |deriv (F.τ t) y| ≤ e / t := by linarith [abs_nonneg (F.a t y), abs_nonneg (F.b t y)]
  have hb : |F.b t y| ≤ e / t := by linarith [abs_nonneg (F.a t y), abs_nonneg (deriv (F.τ t) y)]
  have hr := (hF.r₀_le t ht y).trans hA
  have het : 0 ≤ e / t := by positivity
  have hEt : e / t ≤ E / t := div_le_div_of_nonneg_right hE1 ht0.le
  obtain ⟨h4, h5⟩ := hF.box_τ t ht y
  obtain ⟨h6, h7⟩ := hF.box_θ t ht y
  have hτ : 0 < F.τ t y := h1.trans_le h4
  have hθ : 0 < F.θ t y := h1.trans_le h6
  have hpres : |F.pres t y| ≤ c.B / c.m := by
    unfold Ref.pres
    rw [abs_of_pos (by positivity)]
    exact div_le_div₀ (by linarith) h7 h1 h4
  have hgen : ∀ x z : ℝ, |x| ≤ E / t → |z| ≤ E / t → |x + β * z| ≤ E / t * (1 + |β|) := by
    intro x z hx hz
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith [mul_le_mul_of_nonneg_left hz (abs_nonneg β)]
  have hdτ : DifferentiableAt ℝ (F.τ t) y := by
    have h8 := (hp.sτ.differentiableAt two_ne_zero)
    exact DifferentiableAt.comp y (f := fun s : ℝ => (t, s)) (g := Function.uncurry F.τ) h8 (by fun_prop)
  have hdθ : DifferentiableAt ℝ (F.θ t) y := by
    have h8 := (hp.sθ.differentiableAt two_ne_zero)
    exact DifferentiableAt.comp y (f := fun s : ℝ => (t, s)) (g := Function.uncurry F.θ) h8 (by fun_prop)
  refine ⟨?_, ?_, ?_⟩
  · rw [dirD_eq (hp.sτ.differentiableAt two_ne_zero)]
    apply hgen
    · rw [hF.mass t ht y]; exact ha.trans hEt
    · exact hty.trans hEt
  · rw [dirD_eq (hp.su.differentiableAt two_ne_zero)]
    apply hgen
    · have h8 : deriv (fun s => F.u s y) t = F.r₀ t y - deriv (F.pres t) y := by unfold Ref.r₀; ring
      have h9 : deriv (F.pres t) y = (F.b t y * F.τ t y - F.θ t y * deriv (F.τ t) y) / F.τ t y ^ 2 :=
        deriv_fun_div hdθ hdτ hτ.ne'
      have h10 : |deriv (F.pres t) y| ≤ (1 / c.m + c.B / c.m ^ 2) * (e / t) := by
        have h11 : deriv (F.pres t) y = F.b t y / F.τ t y - F.θ t y / F.τ t y ^ 2 * deriv (F.τ t) y := by
          rw [h9]; field_simp
        rw [h11]
        refine (abs_sub _ _).trans ?_
        rw [abs_div, abs_mul, abs_of_pos hτ, abs_of_pos (by positivity : 0 < F.θ t y / F.τ t y ^ 2), add_mul]
        apply add_le_add
        · calc |F.b t y| / F.τ t y ≤ (e / t) / c.m := div_le_div₀ het hb h1 h4
            _ = _ := by ring
        · apply mul_le_mul _ hty (abs_nonneg _) (by positivity)
          exact div_le_div₀ (by linarith) h7 (by positivity) (pow_le_pow_left₀ h1.le h4 2)
      rw [h8]
      refine (abs_sub _ _).trans ((add_le_add hr h10).trans ?_)
      have h12 : E / t = (1 + 2 / 3 * (c.B / c.m) + (1 + 1 / c.m + c.B / c.m ^ 2)) * (e / t) := by unfold E; ring
      rw [h12]
      have h13 : 0 ≤ (1 + 2 / 3 * (c.B / c.m)) * (e / t) := by positivity
      linarith
    · exact ha.trans hEt
  · rw [dirD_eq (hp.sθ.differentiableAt two_ne_zero)]
    apply hgen
    · rw [hF.energy t ht y, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 3)]
      have h12 : E / t = (1 + 2 / 3 * (c.B / c.m) + (1 + 1 / c.m + c.B / c.m ^ 2)) * (e / t) := by unfold E; ring
      rw [h12]
      have h13 : 0 ≤ (1 + (1 + 1 / c.m + c.B / c.m ^ 2)) * (e / t) := by positivity
      have h14 : 2 / 3 * |F.pres t y| * |F.a t y| ≤ 2 / 3 * (c.B / c.m) * (e / t) := by gcongr
      linarith
    · exact hb.trans hEt

/-- The derivative of the reference along a path decays like `1 / t`. -/
theorem refD_bound {c : RefConst} (hc : c.Good) (k : ℝ) (hk : 0 ≤ k) :
    ∃ E ≥ (0 : ℝ), ∀ (t₀ T : ℝ) (F : Ref) (A r : ℝ → ℝ → ℝ), 0 < t₀ → IsRef c t₀ T F A r →
      ∀ t ∈ Icc t₀ T, ∀ y β v, ang v ^ k * |refD F t y β v| ≤ E / t * (1 + |β|) := by
  obtain ⟨m, hm, B, hB, hbox⟩ := ref_box hc
  obtain ⟨e, he, hslope⟩ := ref_slopes hc
  obtain ⟨A₀, hA₀, hgas⟩ := box_gas_le hm hB (k + 2) (by linarith)
  let D := B + 3 / 2 / m + 2 * B / m + 2 * B ^ 2 / m ^ 2
  have hB0 : 0 < B := by linarith
  have hD : 0 < D := by unfold D; positivity
  refine ⟨A₀ * D * e, by positivity, ?_⟩
  intro t₀ T F A r ht₀ hF t ht y β v
  have ht0 : 0 < t := ht₀.trans_le ht.1
  obtain ⟨s1, s2, s3⟩ := hslope t₀ T F A r ht₀ hF t ht y β
  have hS := hbox t₀ T F A r hF t ht y
  have hp := ref_point hc hF ht y
  have hτ := hp.τpos
  have hθ := hp.θpos
  obtain ⟨g1, g2, g3, g4, g5⟩ := hS
  have hu : |F.u t y| ≤ B := g3
  have hθm : m ≤ F.θ t y := g4
  have hτB : (F.τ t y)⁻¹ ≤ B := g2
  have hav := ang_pos v
  have hav1 := one_le_ang v
  have hq4 : 1 ≤ ang v ^ 2 := by nlinarith
  have hv0 : |v 0| ≤ ang v := core_coord_le v
  have hvsq : ‖v‖ ^ 2 ≤ ang v ^ 2 := by rw [ang_sq]; linarith
  set X := e / t * (1 + |β|) with hX
  have hX0 : 0 ≤ X := (abs_nonneg _).trans s1
  have b1 : |dirD F.τ t y β / F.τ t y| ≤ B * X * ang v ^ 2 := by
    rw [abs_div, abs_of_pos hτ, div_eq_mul_inv]
    calc _ ≤ X * B := mul_le_mul s1 hτB (inv_nonneg.2 hτ.le) hX0
      _ = B * X * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq4 (by positivity)
  have b2 : |3 / 2 * (dirD F.θ t y β / F.θ t y)| ≤ 3 / 2 / m * X * ang v ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2), abs_div, abs_of_pos hθ]
    calc _ ≤ 3 / 2 * (X / m) := by gcongr
      _ = 3 / 2 / m * X * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hq4 (by positivity)
  have b3 : |(v 0 - F.u t y) * dirD F.u t y β / F.θ t y| ≤ 2 * B / m * X * ang v ^ 2 := by
    rw [abs_div, abs_mul, abs_of_pos hθ]
    have q1 : |v 0 - F.u t y| ≤ 2 * B * ang v ^ 2 := by
      refine (abs_sub _ _).trans ?_
      nlinarith [mul_le_mul hB hav1 zero_le_one (by linarith)]
    calc _ ≤ 2 * B * ang v ^ 2 * X / m := by
          apply div_le_div₀ (by positivity) _ hm hθm
          exact mul_le_mul q1 s2 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have b4 : |(‖v‖ ^ 2 - 2 * F.u t y * v 0 + F.u t y ^ 2) * dirD F.θ t y β / (2 * F.θ t y ^ 2)| ≤
      2 * B ^ 2 / m ^ 2 * X * ang v ^ 2 := by
    rw [abs_div, abs_mul, ← norm_sub_e1_sq, abs_of_nonneg (sq_nonneg _), norm_sub_e1_sq,
      abs_of_pos (by positivity : 0 < 2 * F.θ t y ^ 2)]
    have q0 : ‖v‖ ^ 2 - 2 * F.u t y * v 0 + F.u t y ^ 2 ≤ 4 * B ^ 2 * ang v ^ 2 := by
      have q1 : |2 * F.u t y * v 0| ≤ 2 * B * ang v := by
        rw [abs_mul, abs_mul, abs_two]
        have := mul_le_mul hu hv0 (abs_nonneg _) (by linarith)
        linarith
      have q2 : F.u t y ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
      have q3 := abs_le.1 q1
      have q5 : 1 ≤ B ^ 2 := by nlinarith
      have q6 : ang v ^ 2 ≤ B ^ 2 * ang v ^ 2 := le_mul_of_one_le_left (by positivity) q5
      have q7 : B ^ 2 ≤ B ^ 2 * ang v ^ 2 := le_mul_of_one_le_right (by positivity) hq4
      have q8 : 2 * B * ang v ≤ B ^ 2 + ang v ^ 2 := by nlinarith [sq_nonneg (B - ang v)]
      nlinarith
    calc _ ≤ 4 * B ^ 2 * ang v ^ 2 * X / (2 * m ^ 2) := by
          apply div_le_div₀ (by positivity) _ (by positivity) (by gcongr)
          exact mul_le_mul q0 s3 (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hsum : |-(dirD F.τ t y β / F.τ t y) - 3 / 2 * (dirD F.θ t y β / F.θ t y)
      + (v 0 - F.u t y) * dirD F.u t y β / F.θ t y
      + (‖v‖ ^ 2 - 2 * F.u t y * v 0 + F.u t y ^ 2) * dirD F.θ t y β / (2 * F.θ t y ^ 2)| ≤ D * X * ang v ^ 2 := by
    have q1 := abs_add_le (-(dirD F.τ t y β / F.τ t y) - 3 / 2 * (dirD F.θ t y β / F.θ t y)
      + (v 0 - F.u t y) * dirD F.u t y β / F.θ t y)
      ((‖v‖ ^ 2 - 2 * F.u t y * v 0 + F.u t y ^ 2) * dirD F.θ t y β / (2 * F.θ t y ^ 2))
    have q2 := abs_add_le (-(dirD F.τ t y β / F.τ t y) - 3 / 2 * (dirD F.θ t y β / F.θ t y))
      ((v 0 - F.u t y) * dirD F.u t y β / F.θ t y)
    have q3 := abs_sub (-(dirD F.τ t y β / F.τ t y)) (3 / 2 * (dirD F.θ t y β / F.θ t y))
    rw [abs_neg] at q3
    have : D * X * ang v ^ 2 = B * X * ang v ^ 2 + 3 / 2 / m * X * ang v ^ 2 + 2 * B / m * X * ang v ^ 2 +
      2 * B ^ 2 / m ^ 2 * X * ang v ^ 2 := by unfold D; ring
    linarith
  have hgp : 0 < F.gas t y v := box_gas_pos hm ⟨g1, g2, g3, g4, g5⟩ v
  have hgb : ang v ^ (k + 2) * F.gas t y v ≤ A₀ := hgas (F.state t y) ⟨g1, g2, g3, g4, g5⟩ v
  have ha : 0 ≤ ang v ^ k := Real.rpow_nonneg hav.le _
  have hak : ang v ^ (k + 2) = ang v ^ k * ang v ^ 2 := by rw [Real.rpow_add hav, Real.rpow_two]
  unfold refD
  rw [abs_mul, abs_of_pos hgp]
  calc _ ≤ ang v ^ k * (F.gas t y v * (D * X * ang v ^ 2)) := by gcongr
    _ = (ang v ^ (k + 2) * F.gas t y v) * (D * X) := by rw [hak]; ring
    _ ≤ A₀ * (D * X) := by gcongr
    _ = _ := by rw [hX]; ring

/-! ### The difference between the gas and the reference along the free paths -/

/-- The point at the time `s` on the free path that starts in `z` at the time `t₀`. -/
noncomputable def linePath (t₀ s : ℝ) (z : Phase) : Phase := (z.1 + (s - t₀) * z.2 0, z.2)

theorem linePath_meas (t₀ : ℝ) : Measurable (fun q : ℝ × Phase => linePath t₀ q.1 q.2) := by
  unfold linePath
  fun_prop

theorem linePath_mp (t₀ s : ℝ) : MeasurePreserving (linePath t₀ s) volume volume := by
  have hm : Measurable (linePath t₀ s) := (linePath_meas t₀).comp (measurable_const.prodMk measurable_id)
  refine ⟨hm, ?_⟩
  ext S hS
  rw [Measure.map_apply hm hS]
  change (volume.prod volume) (linePath t₀ s ⁻¹' S) = (volume.prod volume) S
  rw [Measure.prod_apply_symm (hm hS), Measure.prod_apply_symm hS]
  apply lintegral_congr
  intro v
  have hslice : MeasurableSet ((fun x : ℝ => (x, v)) ⁻¹' S) := (measurable_id.prodMk measurable_const) hS
  exact (measurePreserving_add_right (volume : Measure ℝ) ((s - t₀) * v 0)).measure_preimage hslice.nullMeasurableSet

/-- A property that holds almost everywhere at each time holds along almost every path. -/
theorem ae_paths {t₀ : ℝ} {P : ℝ × Phase → Prop} (hm : MeasurableSet {z | P z})
    (hb : ∀ s ≥ t₀, ∀ᵐ z : Phase ∂volume, P (s, z)) :
    ∀ᵐ z : Phase ∂volume, ∀ᵐ s : ℝ ∂volume, t₀ ≤ s → P (s, linePath t₀ s z) := by
  have hs : MeasurableSet {q : ℝ × Phase | t₀ ≤ q.1 → P (q.1, linePath t₀ q.1 q.2)} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_le measurable_const measurable_fst).compl.union
      ((measurable_fst.prodMk (linePath_meas t₀)) hm)
  apply (Measure.ae_ae_comm hs).mp
  filter_upwards with s
  by_cases h : t₀ ≤ s
  · filter_upwards [(linePath_mp t₀ s).quasiMeasurePreserving.ae (hb s h)] with z hz
    exact fun _ => hz
  · exact Eventually.of_forall fun _ hs' => (h hs').elim

/-- The difference `d` between the gas `f` and the local Maxwellian with the states `S`, with its derivative `J` along the
free paths, and the bounds that we need. -/
structure LineData (p t₀ m B A K E : ℝ) (S : ℝ → ℝ → State) (f d J : ℝ × Phase → ℝ) : Prop where
  f_meas : Measurable f
  d_meas : Measurable d
  J_meas : Measurable J
  f_nonneg : ∀ q, 0 ≤ f q
  d_eq : ∀ q, d q = f q - (S q.1 q.2.1).gas q.2.2
  box : ∀ t x, (S t x).InBox m B
  f_bound : ∀ t, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * f (t, z) ≤ A
  gas_bound : ∀ t x v, ang v ^ p * (S t x).gas v ≤ A
  d_bound : ∀ t, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |d (t, z)| ≤ A
  J_bound : ∀ t ≥ t₀, ∀ᵐ z : Phase ∂volume, |J (t, z)| ≤ K
  J_eq : ∀ t ≥ t₀, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |J (t, z) - Q (fun w => f (t, z.1, w)) z.2| ≤ E / t
  mild : ∀ᵐ z : Phase ∂volume, ∀ t ≥ t₀,
    IntervalIntegrable (fun s => J (s, linePath t₀ s z)) volume t₀ t ∧
    d (t, linePath t₀ t z) = d (t₀, z) + ∫ s in t₀..t, J (s, linePath t₀ s z)
  mean : Tendsto (fun t => ⨆ a : ℝ, ∫⁻ z in Icc (a - 1) (a + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal |d (t, z)|)
    atTop (𝓝 0)

theorem cont_late {t₀ : ℝ} {k : ℝ → ℝ → ℝ} (hk : ∀ t ≥ t₀, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) :
    Continuous (fun q : ℝ × ℝ => k (max q.1 t₀) q.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  have h1 : ContinuousAt (Function.uncurry k) (max q.1 t₀, q.2) := (hk _ (le_max_right _ _) _).continuousAt
  have h2 : ContinuousAt (fun q : ℝ × ℝ => (max q.1 t₀, q.2)) q := by fun_prop
  exact ContinuousAt.comp (f := fun q : ℝ × ℝ => (max q.1 t₀, q.2)) h1 h2

theorem cont_late_dirD {t₀ : ℝ} {k : ℝ → ℝ → ℝ} (hk : ∀ t ≥ t₀, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) :
    Continuous (fun q : ℝ × ℝ × ℝ => dirD k (max q.1 t₀) q.2.1 q.2.2) := by
  unfold dirD
  have h0 : Continuous (fun q : ℝ × ℝ × ℝ => fderiv ℝ (Function.uncurry k) (max q.1 t₀, q.2.1)) := by
    rw [continuous_iff_continuousAt]
    intro q
    have h1 : ContinuousAt (fderiv ℝ (Function.uncurry k)) (max q.1 t₀, q.2.1) :=
      (hk _ (le_max_right _ _) _).continuousAt_fderiv two_ne_zero
    have h2 : ContinuousAt (fun q : ℝ × ℝ × ℝ => (max q.1 t₀, q.2.1)) q := by fun_prop
    exact ContinuousAt.comp (f := fun q : ℝ × ℝ × ℝ => (max q.1 t₀, q.2.1)) h1 h2
  exact h0.clm_apply (by fun_prop)

theorem sol_Icc_of_Ici {p t₀ T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f f₀) : IsSolution 1 p t₀ (Icc t₀ T) f f₀ where
  meas := hf.meas
  nonneg := fun t ht => hf.nonneg t ht.1
  bounded := fun T' hT' => hf.bounded T' hT'.1
  init := hf.init
  mild := by
    filter_upwards [hf.mild] with z hz
    exact fun t ht => hz t ht.1

theorem coord_Icc_of_Ici {t₀ x₀ T : ℝ} {f : ℝ → Phase → ℝ} {y : ℝ → ℝ → ℝ}
    (hy : IsMassCoord t₀ x₀ (Ici t₀) f y) : IsMassCoord t₀ x₀ (Icc t₀ T) f y where
  base := hy.base
  space := fun t ht => hy.space t ht.1
  time := by
    filter_upwards [hy.time] with x hx
    exact fun t ht => hx t ht.1
  cont := hy.cont.mono (prod_mono Icc_subset_Ici_self le_rfl)

/-- Bounds for the density and the flux of a function with a bound for the norm. -/
theorem slice_moments {p W : ℝ} (hp : 6 < p) {g : Vec3 → ℝ} (hg : Measurable g)
    (hb : ∀ᵐ v : Vec3, ang v ^ p * |g v| ≤ W) :
    Integrable g ∧ Integrable (fun v => v 0 * g v) ∧
      |dens g| ≤ W * (∫ w : Vec3, ang w ^ (-4 : ℝ)) ∧ |massFlux g| ≤ W * (∫ w : Vec3, ang w ^ (-4 : ℝ)) := by
  have hi := core_int_four.const_mul W
  have key : ∀ᵐ v : Vec3, |g v| ≤ W * ang v ^ (-4 : ℝ) ∧ |v 0 * g v| ≤ W * ang v ^ (-4 : ℝ) := by
    filter_upwards [hb] with v hv
    have hav := ang_pos v
    have hav1 := one_le_ang v
    have h1 := core_weight_unwrap hv
    have hW : 0 ≤ W := (mul_nonneg (Real.rpow_nonneg hav.le _) (abs_nonneg _)).trans hv
    have h2 : |v 0 * g v| ≤ W * ang v ^ (-4 : ℝ) := by
      rw [abs_mul]
      calc |v 0| * |g v| ≤ ang v * (W * ang v ^ (-p)) :=
            mul_le_mul (core_coord_le v) h1 (abs_nonneg _) hav.le
        _ = W * ang v ^ (1 + -p) := by rw [Real.rpow_add hav, Real.rpow_one]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hav1 (by linarith)) hW
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hav1 (by linarith)) hW), h2⟩
  have i1 : Integrable g := by
    apply hi.mono' hg.aestronglyMeasurable
    filter_upwards [key] with v hv
    exact hv.1
  have i2 : Integrable (fun v => v 0 * g v) := by
    apply hi.mono' (by fun_prop)
    filter_upwards [key] with v hv
    exact hv.2
  refine ⟨i1, i2, ?_, ?_⟩
  · unfold dens
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae i1.abs hi ?_)
    filter_upwards [key] with v hv
    exact hv.1
  · unfold massFlux
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae i2.abs hi ?_)
    filter_upwards [key] with v hv
    exact hv.2

/-- A bound for the norm is a bound almost everywhere. -/
theorem ae_of_phaseNorm {p W : ℝ} (hW : 0 ≤ W) {g : Phase → ℝ} (h : phaseNorm p g ≤ ENNReal.ofReal W) :
    ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |g z| ≤ W := core_ofReal_bound hW h

theorem phaseNorm_le_of_ae {p W : ℝ} {g : Phase → ℝ} (h : ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |g z| ≤ W) :
    phaseNorm p g ≤ ENNReal.ofReal W := by
  apply essSup_le_of_ae_le
  · filter_upwards [h] with z hz
    exact ENNReal.ofReal_le_ofReal hz
  · exact ⟨⊥, fun _ _ => bot_le⟩

/-- The speed of the mass coordinate along a path. -/
noncomputable def pathSpeed (f : ℝ → Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  z.2 0 * dens (fun w => f t (z.1, w)) - massFlux (fun w => f t (z.1, w))

theorem pathSpeed_meas {f : ℝ → Phase → ℝ} (hf : Measurable (Function.uncurry f)) (t₀ : ℝ) :
    Measurable (fun q : ℝ × Phase => pathSpeed f (max q.1 t₀) q.2) := by
  have h1 : Measurable (fun q : (ℝ × Phase) × Vec3 => f (max q.1.1 t₀) (q.1.2.1, q.2)) :=
    hf.comp (f := fun q : (ℝ × Phase) × Vec3 => (max q.1.1 t₀, (q.1.2.1, q.2))) (by fun_prop)
  have h2 : Measurable (fun q : ℝ × Phase => dens (fun w => f (max q.1 t₀) (q.2.1, w))) :=
    core_meas_integral (fun (q : ℝ × Phase) (w : Vec3) => f (max q.1 t₀) (q.2.1, w)) h1
  have h3 : Measurable (fun q : ℝ × Phase => massFlux (fun w => f (max q.1 t₀) (q.2.1, w))) := by
    apply core_meas_integral (fun (q : ℝ × Phase) (w : Vec3) => w 0 * f (max q.1 t₀) (q.2.1, w))
    exact (show Measurable (fun q : (ℝ × Phase) × Vec3 => q.2 0) by fun_prop).mul h1
  unfold pathSpeed
  exact ((show Measurable (fun q : ℝ × Phase => q.2.2 0) by fun_prop).mul h2).sub h3

theorem refD_meas {F : Ref} {y : ℝ → ℝ → ℝ} {t₀ : ℝ} (hF : ∀ t ≥ t₀, ∀ y', RefPoint F t y')
    (hy : ContinuousOn (Function.uncurry y) (Ici t₀ ×ˢ univ)) {β : ℝ × Phase → ℝ} (hβ : Measurable β) :
    Measurable (fun q : ℝ × Phase => refGas F y (max q.1 t₀) q.2) ∧
    Measurable (fun q : ℝ × Phase => refD F (max q.1 t₀) (y (max q.1 t₀) q.2.1) (β q) q.2.2) := by
  have hyc : Continuous (fun q : ℝ × ℝ => y (max q.1 t₀) q.2) :=
    hy.comp_continuous (f := fun q : ℝ × ℝ => (max q.1 t₀, q.2)) (by fun_prop)
      (fun q => ⟨le_max_right _ _, mem_univ _⟩)
  have hY : Measurable (fun q : ℝ × Phase => y (max q.1 t₀) q.2.1) :=
    hyc.measurable.comp (f := fun q : ℝ × Phase => (q.1, q.2.1)) (by fun_prop)
  have m1 : ∀ k : ℝ → ℝ → ℝ, (∀ t ≥ t₀, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) →
      Measurable (fun q : ℝ × Phase => k (max q.1 t₀) (y (max q.1 t₀) q.2.1)) := fun k hk =>
    (cont_late hk).measurable.comp (measurable_fst.prodMk hY)
  have m2 : ∀ k : ℝ → ℝ → ℝ, (∀ t ≥ t₀, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) →
      Measurable (fun q : ℝ × Phase => dirD k (max q.1 t₀) (y (max q.1 t₀) q.2.1) (β q)) := fun k hk =>
    (cont_late_dirD hk).measurable.comp (measurable_fst.prodMk (hY.prodMk hβ))
  have a1 := m1 F.τ (fun t ht y => (hF t ht y).sτ)
  have a2 := m1 F.u (fun t ht y => (hF t ht y).su)
  have a3 := m1 F.θ (fun t ht y => (hF t ht y).sθ)
  have b1 := m2 F.τ (fun t ht y => (hF t ht y).sτ)
  have b2 := m2 F.u (fun t ht y => (hF t ht y).su)
  have b3 := m2 F.θ (fun t ht y => (hF t ht y).sθ)
  have hgas : Measurable (fun q : ℝ × Phase => F.gas (max q.1 t₀) (y (max q.1 t₀) q.2.1) q.2.2) := by
    unfold Ref.gas Ref.state State.gas maxwellian
    fun_prop
  refine ⟨hgas, ?_⟩
  unfold refD
  apply hgas.mul
  fun_prop

/-- Along almost every path the Maxwellian of the reference is the integral of its derivative. -/
theorem ref_mild {c : RefConst} (hc : c.Good) {p t₀ x₀ W : ℝ} (hp : 6 < p) (ht₀ : 0 < t₀) {F : Ref} {r : ℝ → ℝ → ℝ}
    (hF : ∀ T ≥ t₀, IsRef c t₀ T F F.a r) {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f f₀) (hy : IsMassCoord t₀ x₀ (Ici t₀) f y)
    (hW : ∀ t ≥ t₀, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |f t z| ≤ W) :
    ∀ᵐ z : Phase ∂volume, ∀ t ≥ t₀,
      IntervalIntegrable (fun s => refD F s (y s (linePath t₀ s z).1) (pathSpeed f s (linePath t₀ s z)) z.2) volume t₀ t ∧
      refGas F y t (linePath t₀ t z) = refGas F y t₀ z +
        ∫ s in t₀..t, refD F s (y s (linePath t₀ s z).1) (pathSpeed f s (linePath t₀ s z)) z.2 := by
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  -- the mass coordinate along the paths
  have h1 : ∀ᵐ z : Phase ∂volume, ∀ n : ℕ, ∀ t ∈ Icc t₀ (t₀ + n),
      IntervalIntegrable (fun s => pathSpeed f s (linePath t₀ s z)) volume t₀ t ∧
      y t (linePath t₀ t z).1 = y t₀ z.1 + ∫ s in t₀..t, pathSpeed f s (linePath t₀ s z) := by
    rw [ae_all_iff]
    intro n
    have hT : t₀ ≤ t₀ + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 := massCoord_transport (k := fun _ y' => y') hp hT (sol_Icc_of_Ici hf) (coord_Icc_of_Ici hy)
      (fun t _ y' => contDiffAt_snd)
    filter_upwards [h2] with z hz
    intro t ht
    have h3 := hz t ht
    simp only [deriv_const', deriv_id'', mul_one, zero_add] at h3
    exact h3
  -- the speed is bounded
  have h2 : ∀ᵐ z : Phase ∂volume, ∀ᵐ s : ℝ ∂volume, t₀ ≤ s →
      |pathSpeed f (max s t₀) (linePath t₀ s z)| ≤ 2 * (W * I) * ang z.2 := by
    have hm : MeasurableSet {q : ℝ × Phase | |pathSpeed f (max q.1 t₀) q.2| ≤ 2 * (W * I) * ang q.2.2} := by
      apply measurableSet_le (core_meas_abs (pathSpeed_meas hf.meas t₀))
      exact measurable_const.mul (core_ang_meas.comp measurable_snd.snd)
    apply ae_paths hm
    intro s hs
    have hset : MeasurableSet {z : Phase | |pathSpeed f (max s t₀) z| ≤ 2 * (W * I) * ang z.2} :=
      (measurable_const.prodMk measurable_id) hm
    apply (Measure.ae_prod_iff_ae_ae hset).2
    have h3 : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, ang v ^ p * |f s (x, v)| ≤ W := Measure.ae_ae_of_ae_prod (hW s hs)
    filter_upwards [h3] with x hx
    have hg : Measurable (fun w => f s (x, w)) :=
      hf.meas.comp (f := fun w : Vec3 => (s, (x, w))) (by fun_prop)
    obtain ⟨_, _, h4, h5⟩ := slice_moments hp hg hx
    refine Eventually.of_forall fun v => ?_
    have hv := core_coord_le v
    have hv1 := one_le_ang v
    change |v 0 * dens (fun w => f (max s t₀) (x, w)) - massFlux (fun w => f (max s t₀) (x, w))| ≤ _
    rw [max_eq_left hs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have h6 : 0 ≤ W * I := (abs_nonneg _).trans h4
    have h7 : |v 0| * |dens fun w => f s (x, w)| ≤ ang v * (W * I) := mul_le_mul hv h4 (abs_nonneg _) (by linarith)
    have h8 : W * I ≤ W * I * ang v := le_mul_of_one_le_right h6 hv1
    have h5' : |massFlux fun w => f s (x, w)| ≤ W * I := h5
    linarith
  filter_upwards [h1, h2] with z hz1 hz2
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_ge (t - t₀)
  have htn : ∀ s ∈ Icc t₀ t, s ∈ Icc t₀ (t₀ + n) := fun s hs => ⟨hs.1, hs.2.trans (by linarith)⟩
  have hpt := fun s (hs : s ∈ Icc t₀ t) y' => ref_point hc (hF t ht) hs y'
  have h3 := path_chain (K := fun q : ℝ × ℝ => F.gas q.1 q.2 z.2) (Y := fun s => y s (linePath t₀ s z).1)
    (β := fun s => pathSpeed f s (linePath t₀ s z)) (Λ := 2 * (W * I) * ang z.2) ht
    (fun s hs y' => (hpt s hs y').gas_contDiffAt z.2) (hz1 n t (htn t ⟨ht, le_rfl⟩)).1
    (by
      filter_upwards [ae_restrict_of_ae hz2, ae_restrict_mem measurableSet_Ioc] with s hs hsI
      have := hs hsI.1.le
      rwa [max_eq_left hsI.1.le] at this)
    (by
      intro s hs
      have h4 := (hz1 n s (htn s hs)).2
      have h5 : (linePath t₀ t₀ z).1 = z.1 := by simp [linePath]
      simp only [h5]
      exact h4)
  have hcongr : ∀ s ∈ Icc t₀ t, fderiv ℝ (fun q : ℝ × ℝ => F.gas q.1 q.2 z.2) (s, y s (linePath t₀ s z).1)
      (1, pathSpeed f s (linePath t₀ s z)) =
      refD F s (y s (linePath t₀ s z).1) (pathSpeed f s (linePath t₀ s z)) z.2 :=
    fun s hs => (hpt s hs _).gas_fderiv z.2 _
  obtain ⟨h4, h5⟩ := h3
  constructor
  · apply h4.congr
    intro s hs
    rw [uIoc_of_le ht] at hs
    exact hcongr s (Ioc_subset_Icc_self hs)
  · have h6 : (linePath t₀ t₀ z).1 = z.1 := by simp [linePath]
    have h7 : ∫ s in t₀..t, fderiv ℝ (fun q : ℝ × ℝ => F.gas q.1 q.2 z.2) (s, y s (linePath t₀ s z).1)
        (1, pathSpeed f s (linePath t₀ s z)) =
        ∫ s in t₀..t, refD F s (y s (linePath t₀ s z).1) (pathSpeed f s (linePath t₀ s z)) z.2 := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      exact hcongr s hs
    rw [h7] at h5
    simp only [h6] at h5
    exact h5

theorem intervalIntegrable_congr_Icc {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, f s = g s)
    (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable g volume a b ∧ ∫ s in a..b, g s = ∫ s in a..b, f s := by
  constructor
  · apply hf.congr
    intro s hs
    rw [uIoc_of_le hab] at hs
    exact h s (Ioc_subset_Icc_self hs)
  · apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le hab] at hs
    exact (h s hs).symm

set_option maxHeartbeats 1600000 in
/-- A solution that tracks a wave gives the data for the convergence along the paths. -/
theorem tracks_lineData (H : CitedInputs) {c : RefConst} {m B K p W H₂ t₀ : ℝ} {L R : State} {F : Ref}
    {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B)
    (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) :
    ∃ (m' B' A K' E : ℝ) (S : ℝ → ℝ → State) (g d J : ℝ × Phase → ℝ), 0 < m' ∧ 1 ≤ B' ∧ 0 ≤ A ∧ 0 ≤ K' ∧ 0 ≤ E ∧
      LineData p t₀ m' B' A K' E S g d J ∧ ∀ t ≥ t₀, ∀ z, d (t, z) = f t z - refGas F y t z := by
  have ht₀ : 0 < t₀ := lt_of_lt_of_le one_pos hf.t₀_ge
  have hc := hf.good
  obtain ⟨r, hF⟩ := hf.ref
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨m', hm', B', hB', hbox⟩ := ref_box hc
  obtain ⟨A₀, hA₀, hgas⟩ := box_gas_le hm' hB' p hp0
  obtain ⟨E, hE, hrefD⟩ := refD_bound hc (p + 1) (by linarith)
  let W' := max W 0
  have hW' : 0 ≤ W' := le_max_right _ _
  obtain ⟨K₀, hK₀, hsingle⟩ := core_stab_single H.gainLoss hp hW'
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  let E₁ := E * (1 + 2 * (W' * I))
  have hE₁ : 0 ≤ E₁ := by unfold E₁; positivity
  -- the bound for the norm, almost everywhere
  have hfW : ∀ t ≥ t₀, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |f t z| ≤ W' := fun t ht =>
    ae_of_phaseNorm hW' ((hf.norm t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  have hbox' : ∀ t ≥ t₀, ∀ y', (F.state t y').InBox m' B' := fun t ht y' =>
    hbox t₀ t F F.a r (hF t ht) t ⟨ht, le_rfl⟩ y'
  have hpoint : ∀ t ≥ t₀, ∀ y', RefPoint F t y' := fun t ht y' => ref_point hc (hF t ht) ⟨ht, le_rfl⟩ y'
  let S : ℝ → ℝ → State := fun t x => F.state (max t t₀) (y (max t t₀) x)
  let g : ℝ × Phase → ℝ := fun q => f (max q.1 t₀) q.2
  let d : ℝ × Phase → ℝ := fun q => g q - refGas F y (max q.1 t₀) q.2
  let β : ℝ × Phase → ℝ := fun q => pathSpeed f (max q.1 t₀) q.2
  let M : ℝ × Phase → ℝ := fun q => refD F (max q.1 t₀) (y (max q.1 t₀) q.2.1) (β q) q.2.2
  let J : ℝ × Phase → ℝ := fun q => Q (fun w => g (q.1, q.2.1, w)) q.2.2 - M q
  have hgm : Measurable g := hf.sol.meas.comp (f := fun q : ℝ × Phase => (max q.1 t₀, q.2)) (by fun_prop)
  have hβm : Measurable β := pathSpeed_meas hf.sol.meas t₀
  obtain ⟨hrm, hMm⟩ := refD_meas hpoint hf.coord.cont hβm
  have hdm : Measurable d := hgm.sub hrm
  have hQm : Measurable (fun q : ℝ × Phase => Q (fun w => g (q.1, q.2.1, w)) q.2.2) :=
    core_Q_meas (fun z : (ℝ × Phase) × Vec3 => g (z.1.1, z.1.2.1, z.2)) (fun q => q.2.2)
      (hgm.comp (f := fun z : (ℝ × Phase) × Vec3 => (z.1.1, z.1.2.1, z.2)) (by fun_prop)) (by fun_prop)
  have hJm : Measurable J := hQm.sub hMm
  have hlate : ∀ t : ℝ, max t t₀ ≥ t₀ := fun t => le_max_right _ _
  have hrefb : ∀ t : ℝ, ∀ z : Phase, 0 < refGas F y (max t t₀) z ∧ ang z.2 ^ p * refGas F y (max t t₀) z ≤ A₀ :=
    fun t z => ⟨box_gas_pos hm' (hbox' _ (hlate t) _) _, hgas _ (hbox' _ (hlate t) _) _⟩
  have hgb : ∀ t, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |g (t, z)| ≤ W' := fun t => hfW _ (hlate t)
  have hslice : ∀ t, ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, ang v ^ p * |g (t, x, v)| ≤ W' :=
    fun t => Measure.ae_ae_of_ae_prod (hgb t)
  have hgmx : ∀ t x, Measurable (fun w : Vec3 => g (t, x, w)) := fun t x =>
    hgm.comp (f := fun w : Vec3 => (t, x, w)) (by fun_prop)
  -- the derivative of the reference
  have hMb : ∀ t ≥ t₀, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |M (t, z)| ≤ E₁ / t := by
    intro t ht
    have ht0 : 0 < t := ht₀.trans_le ht
    have hset : MeasurableSet {z : Phase | ang z.2 ^ p * |M (t, z)| ≤ E₁ / t} := by
      apply measurableSet_le _ measurable_const
      exact ((core_ang_meas.comp measurable_snd).pow_const _).mul
        ((core_meas_abs hMm).comp (measurable_const.prodMk measurable_id))
    apply (Measure.ae_prod_iff_ae_ae hset).2
    filter_upwards [hslice t] with x hx
    obtain ⟨_, _, h4, h5⟩ := slice_moments hp (hgmx t x) hx
    refine Eventually.of_forall fun v => ?_
    have hv := core_coord_le v
    have hv1 := one_le_ang v
    have hv0 := ang_pos v
    have h6 : 0 ≤ W' * I := (abs_nonneg _).trans h4
    have hβ : |β (t, x, v)| ≤ 2 * (W' * I) * ang v := by
      change |v 0 * dens (fun w => g (t, x, w)) - massFlux (fun w => g (t, x, w))| ≤ _
      refine (abs_sub _ _).trans ?_
      rw [abs_mul]
      have h7 : |v 0| * |dens fun w => g (t, x, w)| ≤ ang v * (W' * I) := mul_le_mul hv h4 (abs_nonneg _) (by linarith)
      have h8 : W' * I ≤ W' * I * ang v := le_mul_of_one_le_right h6 hv1
      have h5' : |massFlux fun w => g (t, x, w)| ≤ W' * I := h5
      linarith
    have h9 := hrefD t₀ t F F.a r ht₀ (hF t ht) t ⟨ht, le_rfl⟩ (y t x) (β (t, x, v)) v
    have hMe : M (t, x, v) = refD F t (y t x) (β (t, x, v)) v := by
      change refD F (max t t₀) (y (max t t₀) x) (β (t, x, v)) v = _
      rw [max_eq_left ht]
    rw [← hMe, Real.rpow_add hv0, Real.rpow_one] at h9
    have h10 : E / t * (1 + |β (t, x, v)|) ≤ E₁ / t * ang v := by
      have h11 : 1 + |β (t, x, v)| ≤ (1 + 2 * (W' * I)) * ang v := by linarith
      calc _ ≤ E / t * ((1 + 2 * (W' * I)) * ang v) := mul_le_mul_of_nonneg_left h11 (by positivity)
        _ = _ := by unfold E₁; ring
    have h12 : (ang v ^ p * |M (t, x, v)|) * ang v ≤ E₁ / t * ang v := by
      calc _ = ang v ^ p * ang v * |M (t, x, v)| := by ring
        _ ≤ _ := h9.trans h10
    exact le_of_mul_le_mul_right h12 hv0
  refine ⟨m', B', W' + A₀, K₀ + E₁ / t₀, E₁, S, g, d, J, hm', hB', by positivity, by positivity, hE₁, ?_, ?_⟩
  · refine
      { f_meas := hgm, d_meas := hdm, J_meas := hJm, f_nonneg := fun q => hf.sol.nonneg _ (hlate _) _,
        d_eq := fun q => rfl, box := fun t x => hbox' _ (hlate t) _, f_bound := ?_, gas_bound := ?_, d_bound := ?_,
        J_bound := ?_, J_eq := ?_, mild := ?_, mean := ?_ }
    · intro t
      filter_upwards [hgb t] with z hz
      rw [abs_of_nonneg (hf.sol.nonneg _ (hlate _) _)] at hz
      linarith
    · intro t x v
      have := hgas _ (hbox' _ (hlate t) (y (max t t₀) x)) v
      change ang v ^ p * (F.state (max t t₀) (y (max t t₀) x)).gas v ≤ _
      linarith
    · intro t
      filter_upwards [hgb t] with z hz
      apply core_difference_bound z.2 hz
      rw [abs_of_pos (hrefb t z).1]
      exact (hrefb t z).2
    · intro t ht
      have ht0 : 0 < t := ht₀.trans_le ht
      have hQt : Measurable (fun z : Phase => Q (fun w => g (t, z.1, w)) z.2) :=
        hQm.comp (f := fun z : Phase => (t, z)) (by fun_prop)
      have hset : MeasurableSet {z : Phase | |Q (fun w => g (t, z.1, w)) z.2| ≤ K₀} :=
        measurableSet_le (core_meas_abs hQt) measurable_const
      have hQb : ∀ᵐ z : Phase ∂volume, |Q (fun w => g (t, z.1, w)) z.2| ≤ K₀ := by
        apply (Measure.ae_prod_iff_ae_ae hset).2
        filter_upwards [hslice t] with x hx
        filter_upwards [hsingle _ (hgmx t x) (fun v => hf.sol.nonneg _ (hlate _) _) hx] with v hv
        have hpow : ang v ^ (3 - p) ≤ 1 := by
          simpa using Real.rpow_le_rpow_of_exponent_le (one_le_ang v) (show 3 - p ≤ (0 : ℝ) by linarith)
        have hsq : 1 ≤ ang v ^ 2 := by
          rw [ang_sq]
          linarith [sq_nonneg ‖v‖]
        exact (le_mul_of_one_le_left (abs_nonneg _) hsq).trans
          (hv.2.2.1.trans (mul_le_of_le_one_right hK₀ hpow))
      filter_upwards [hQb, hMb t ht] with z hz1 hz2
      have h1 : |M (t, z)| ≤ E₁ / t₀ := by
        have h2 : 1 ≤ ang z.2 ^ p := Real.one_le_rpow (one_le_ang _) hp0
        exact (le_mul_of_one_le_left (abs_nonneg _) h2).trans (hz2.trans (div_le_div_of_nonneg_left hE₁ ht₀ ht))
      change |Q (fun w => g (t, z.1, w)) z.2 - M (t, z)| ≤ _
      exact (abs_sub _ _).trans (add_le_add hz1 h1)
    · intro t ht
      filter_upwards [hMb t ht] with z hz
      have h1 : J (t, z) - Q (fun w => g (t, z.1, w)) z.2 = -M (t, z) := by
        change Q (fun w => g (t, z.1, w)) z.2 - M (t, z) - _ = _
        ring
      rw [h1, abs_neg]
      exact hz
    · have h1 := ref_mild hc hp ht₀ hF hf.sol hf.coord hfW
      filter_upwards [h1, hf.sol.mild] with z hz1 hz2
      intro t ht
      obtain ⟨a1, a2⟩ := hz1 t ht
      obtain ⟨b1, b2⟩ := hz2 t ht
      obtain ⟨a3, a4⟩ := intervalIntegrable_congr_Icc (g := fun s => M (s, linePath t₀ s z)) ht (by
        intro s hs
        change _ = refD F (max s t₀) (y (max s t₀) (linePath t₀ s z).1) (pathSpeed f (max s t₀) (linePath t₀ s z)) z.2
        rw [max_eq_left hs.1]) a1
      obtain ⟨b6, b7⟩ := intervalIntegrable_congr_Icc
        (g := fun s => Q (fun w => g (s, (linePath t₀ s z).1, w)) (linePath t₀ s z).2) ht (by
        intro s hs
        change _ = Q (fun w => f (max s t₀) (z.1 + (s - t₀) * z.2 0, w)) z.2
        rw [max_eq_left hs.1]) b1
      refine ⟨b6.sub a3, ?_⟩
      have e1 : ∫ s in t₀..t, J (s, linePath t₀ s z) =
          (∫ s in t₀..t, Q (fun w => g (s, (linePath t₀ s z).1, w)) (linePath t₀ s z).2) -
            ∫ s in t₀..t, M (s, linePath t₀ s z) := intervalIntegral.integral_sub b6 a3
      rw [e1, a4, b7]
      have e2 : linePath t₀ t₀ z = z := by simp [linePath]
      change f (max t t₀) (linePath t₀ t z) - refGas F y (max t t₀) (linePath t₀ t z) =
        f (max t₀ t₀) z - refGas F y (max t₀ t₀) z + _
      rw [max_eq_left ht, max_self, a2]
      have b8 : f t (linePath t₀ t z) = f t₀ z + ∫ s in t₀..t, Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2 := by
        have := b2
        rw [inv_one, one_mul] at this
        exact this
      rw [b8]
      ring
    · have h1 := means_converge H hp hm hB hf 1 le_rfl
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      · exact Eventually.of_forall fun t => bot_le
      · filter_upwards [eventually_ge_atTop t₀] with t ht
        apply iSup_mono
        intro a
        apply lintegral_mono
        intro z
        apply ENNReal.ofReal_le_ofReal
        change |f (max t t₀) z - refGas F y (max t t₀) z| ≤ _
        rw [max_eq_left ht]
        apply le_mul_of_one_le_left (abs_nonneg _)
        have := one_le_ang z.2
        nlinarith
  · intro t ht z
    change f (max t t₀) z - refGas F y (max t t₀) z = _
    rw [max_eq_left ht]

/-! ### The flux through the free paths tends to zero -/

/-- The flux of `d²` through a path with the velocity `v`. -/
noncomputable def fluxLine (d : ℝ × Phase → ℝ) (q : ℝ × Phase) : ℝ :=
  ∫ w : Vec3, |w 0 - q.2.2 0| * d (q.1, q.2.1, w) ^ 2

theorem fluxLine_meas {d : ℝ × Phase → ℝ} (hd : Measurable d) : Measurable (fluxLine d) := by
  unfold fluxLine
  apply core_meas_integral (fun (q : ℝ × Phase) (w : Vec3) => |w 0 - q.2.2 0| * d (q.1, q.2.1, w) ^ 2)
  have h1 : Measurable (fun z : (ℝ × Phase) × Vec3 => d (z.1.1, z.1.2.1, z.2)) :=
    hd.comp (f := fun z : (ℝ × Phase) × Vec3 => (z.1.1, z.1.2.1, z.2)) (by fun_prop)
  exact (core_meas_abs (by fun_prop)).mul (h1.pow_const 2)

theorem fluxLine_nonneg (d : ℝ × Phase → ℝ) (q : ℝ × Phase) : 0 ≤ fluxLine d q :=
  integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem restrict_strip (s : Set ℝ) :
    (volume : Measure Phase).restrict (s ×ˢ (univ : Set Vec3)) = (volume.restrict s).prod volume := by
  change (volume.prod volume).restrict (s ×ˢ (univ : Set Vec3)) = _
  rw [← Measure.prod_restrict, Measure.restrict_univ]

theorem lintegral_strip_vel (a b : ℝ) {g : Vec3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z in Icc a b ×ˢ (univ : Set Vec3), g z.2 = ENNReal.ofReal (b - a) * ∫⁻ v, g v := by
  rw [restrict_strip, lintegral_prod (fun z : ℝ × Vec3 => g z.2) (hg.comp measurable_snd).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  rw [mul_comm]

/-- The square of `d` along a path. -/
theorem square_mild {p t₀ m B A K E : ℝ} {S : ℝ → ℝ → State} {f d J : ℝ × Phase → ℝ}
    (hD : LineData p t₀ m B A K E S f d J) :
    ∀ᵐ z : Phase ∂volume, ∀ t ≥ t₀,
      IntervalIntegrable (fun s => 2 * d (s, linePath t₀ s z) * J (s, linePath t₀ s z)) volume t₀ t ∧
      d (t, linePath t₀ t z) ^ 2 = d (t₀, z) ^ 2 +
        ∫ s in t₀..t, 2 * d (s, linePath t₀ s z) * J (s, linePath t₀ s z) := by
  have hm : MeasurableSet {q : ℝ × Phase | |J q| ≤ K} := measurableSet_le (core_meas_abs hD.J_meas) measurable_const
  filter_upwards [hD.mild, ae_paths hm hD.J_bound] with z hz hJ
  intro t ht
  have h0 : linePath t₀ t₀ z = z := by simp [linePath]
  have h1 := path_chain (K := fun q : ℝ × ℝ => q.2 ^ 2) (Y := fun s => d (s, linePath t₀ s z))
    (β := fun s => J (s, linePath t₀ s z)) (Λ := K) ht (fun s _ y => by fun_prop) (hz t ht).1
    (by
      filter_upwards [ae_restrict_of_ae hJ, ae_restrict_mem measurableSet_Ioc] with s hs hsI
      exact hs hsI.1.le)
    (by
      intro s hs
      simp only [h0]
      exact (hz s hs.1).2)
  have h2 : ∀ s : ℝ, fderiv ℝ (fun q : ℝ × ℝ => q.2 ^ 2) (s, d (s, linePath t₀ s z)) (1, J (s, linePath t₀ s z)) =
      2 * d (s, linePath t₀ s z) * J (s, linePath t₀ s z) := by
    intro s
    have h3 : HasFDerivAt (fun q : ℝ × ℝ => q.2 ^ 2)
        ((2 * d (s, linePath t₀ s z)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (s, d (s, linePath t₀ s z)) := by
      have h4 := (hasFDerivAt_snd (𝕜 := ℝ) (p := ((s, d (s, linePath t₀ s z)) : ℝ × ℝ))).pow 2
      simpa using h4
    rw [h3.fderiv]
    simp
  simp only [h2, h0] at h1
  exact h1

/-- Bounds at almost every point for the difference. -/
theorem point_bounds {p A : ℝ} (hp : 6 < p) (hA : 0 ≤ A) {x : ℝ} (w : Vec3) (h : ang w ^ p * |x| ≤ A) :
    ang w * |x| ≤ A ∧ |x| ≤ A * ang w ^ (-4 : ℝ) ∧ |x| ≤ A ∧ ang w * x ^ 2 ≤ A * A * ang w ^ (-4 : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := core_planar_weights hp hA w (abs_nonneg x) h
  refine ⟨h1, h2, h3, ?_⟩
  calc _ = (ang w * |x|) * |x| := by rw [mul_assoc, ← sq, sq_abs]
    _ ≤ A * (A * ang w ^ (-4 : ℝ)) := mul_le_mul h1 h2 (abs_nonneg _) hA
    _ = _ := by ring

set_option maxHeartbeats 1600000 in
/-- For late times the flux through the free paths is small. -/
theorem flux_small {p t₀ m B A K E : ℝ} {S : ℝ → ℝ → State} {f d J : ℝ × Phase → ℝ} (hp : 6 < p) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hD : LineData p t₀ m B A K E S f d J) {R T ε : ℝ} (hR : 0 < R) (hT : 0 < T) (hε : 0 < ε) :
    ∃ a₀ ≥ t₀, ∀ t, a₀ + T ≤ t → ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R →
      ∫ s in Icc (t - T) t, fluxLine d (s, linePath t₀ s z) ≤ ε := by
  let C := T * ((1 + R) * A) + 2 * A + T * (2 * K) + 1
  have hC : 0 < C := by unfold C; positivity
  let η := ε / C
  have hη : 0 < η := by unfold η; positivity
  have hev := hD.mean.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 ((eventually_ge_atTop t₀).and hev)
  refine ⟨a₀, (ha₀ a₀ le_rfl).1, ?_⟩
  intro t ht
  have hdm := hD.d_meas
  have hJm := hD.J_meas
  have hd2 : ∀ r, Measurable (fun z : Phase => d (r, z)) := fun r => hdm.comp (measurable_const.prodMk measurable_id)
  have hJ2 : ∀ r, Measurable (fun z : Phase => J (r, z)) := fun r => hJm.comp (measurable_const.prodMk measurable_id)
  have hang : Measurable (fun z : Phase => ang z.2) := core_ang_meas.comp measurable_snd
  have haa : t₀ ≤ a₀ := (ha₀ a₀ le_rfl).1
  have hta : a₀ ≤ t - T := by linarith
  have htt : t₀ ≤ t := by linarith
  let I := ∫⁻ v : Vec3, ENNReal.ofReal (ang v ^ (-4 : ℝ))
  have hIfin : I < ⊤ := by
    have h1 := core_int_four.lintegral_lt_top
    exact h1
  have hwm : Measurable (fun v : Vec3 => ENNReal.ofReal (ang v ^ (-4 : ℝ))) :=
    (core_ang_meas.pow_const _).ennreal_ofReal
  have hpt : ∀ r, ∀ᵐ z : Phase ∂volume, ang z.2 * |d (r, z)| ≤ A ∧ |d (r, z)| ≤ A * ang z.2 ^ (-4 : ℝ) ∧
      |d (r, z)| ≤ A ∧ ang z.2 * d (r, z) ^ 2 ≤ A * A * ang z.2 ^ (-4 : ℝ) := by
    intro r
    filter_upwards [hD.d_bound r] with z hz
    exact point_bounds hp hA z.2 hz
  let A' := A * A * (I.toReal)
  have hflux := flux_along_free_paths (T := t) (ℓ := 1) htt le_rfl (F := fun _ r z => d (r, z) ^ 2)
    (q := fun _ r z => 2 * d (r, z) * J (r, z))
    ((hdm.comp measurable_snd).pow_const 2)
    (((hdm.comp measurable_snd).const_mul 2).mul (hJm.comp measurable_snd))
    (fun _ _ _ => sq_nonneg _) (A := fun _ => A')
    (by
      intro _ r _ a
      calc ∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (ang z.2 * d (r, z) ^ 2)
          ≤ ∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (A * A) * ENNReal.ofReal (ang z.2 ^ (-4 : ℝ)) := by
            apply lintegral_mono_ae
            filter_upwards [ae_restrict_of_ae (hpt r)] with z hz
            rw [← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal hz.2.2.2
        _ = ENNReal.ofReal A' := by
            rw [lintegral_strip_vel a (a + 1) (hwm.const_mul _), lintegral_const_mul _ hwm]
            have h1 : ENNReal.ofReal (a + 1 - a) = 1 := by simp
            rw [h1, one_mul]
            have h2 : ENNReal.ofReal A' = ENNReal.ofReal (A * A) * I := by
              unfold A'
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hIfin.ne]
            exact h2.symm)
    (by
      intro _ a
      have h1 : ∀ r ∈ Icc t₀ t, ∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3),
          ENNReal.ofReal |2 * d (r, z) * J (r, z)| ≤ ENNReal.ofReal (2 * K * A) * I := by
        intro r hr
        calc _ ≤ ∫⁻ z in Icc a (a + 1) ×ˢ (univ : Set Vec3),
              ENNReal.ofReal (2 * K * A) * ENNReal.ofReal (ang z.2 ^ (-4 : ℝ)) := by
              apply lintegral_mono_ae
              filter_upwards [ae_restrict_of_ae (hpt r), ae_restrict_of_ae (hD.J_bound r hr.1)] with z hz hz'
              rw [← ENNReal.ofReal_mul (by positivity)]
              apply ENNReal.ofReal_le_ofReal
              rw [abs_mul, abs_mul, abs_two]
              calc 2 * |d (r, z)| * |J (r, z)| ≤ 2 * (A * ang z.2 ^ (-4 : ℝ)) * K := by
                    apply mul_le_mul _ hz' (abs_nonneg _)
                      (mul_nonneg two_pos.le (mul_nonneg hA (Real.rpow_nonneg (ang_pos _).le _)))
                    linarith [hz.2.1]
                _ = _ := by ring
          _ = _ := by
              rw [lintegral_strip_vel a (a + 1) (hwm.const_mul _), lintegral_const_mul _ hwm]
              have h1 : ENNReal.ofReal (a + 1 - a) = 1 := by simp
              rw [h1, one_mul]
      calc _ ≤ ∫⁻ _r in Icc t₀ t, ENNReal.ofReal (2 * K * A) * I := setLIntegral_mono measurable_const h1
        _ < ⊤ := by
          rw [setLIntegral_const, Real.volume_Icc]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIfin) ENNReal.ofReal_lt_top)
    (by
      intro _
      filter_upwards [square_mild hD] with z hz
      exact fun r hr => hz r hr.1)
  filter_upwards [hflux] with z hz hzR
  have h1 := (hz (t - T) t (haa.trans hta) (by linarith) le_rfl).1
  -- the means over the strips
  have hv0 : |z.2 0| ≤ R := (PiLp.norm_apply_le z.2 0).trans hzR
  have hmean : ∀ r ∈ Icc (t - T) t, ∀ c' : ℝ,
      ∫⁻ z' in Icc c' (c' + 2 * 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal |d (r, z')| ≤ ENNReal.ofReal η := by
    intro r hr c'
    have h2 := (ha₀ r (hta.trans hr.1)).2.le
    have h3 := (le_iSup (fun a : ℝ => ∫⁻ z in Icc (a - 1) (a + 1) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal |d (r, z)|) (c' + 1)).trans h2
    have h4 : c' + 1 - 1 = c' := by ring
    have h5 : c' + 1 + 1 = c' + 2 * 1 := by ring
    rwa [h4, h5] at h3
  have hcomp : ∀ r ∈ Icc (t - T) t, ∀ (c' D : ℝ) (G : Phase → ℝ), 0 ≤ D →
      (∀ᵐ z' : Phase ∂volume, G z' ≤ D * |d (r, z')|) →
      ∫⁻ z' in Icc c' (c' + 2 * 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal (G z') ≤ ENNReal.ofReal (D * η) := by
    intro r hr c' D G hD0 hG
    calc _ ≤ ∫⁻ z' in Icc c' (c' + 2 * 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal D * ENNReal.ofReal |d (r, z')| := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_of_ae hG] with z' hz'
          rw [← ENNReal.ofReal_mul hD0]
          exact ENNReal.ofReal_le_ofReal hz'
      _ = ENNReal.ofReal D * ∫⁻ z' in Icc c' (c' + 2 * 1) ×ˢ (univ : Set Vec3), ENNReal.ofReal |d (r, z')| :=
          lintegral_const_mul _ (core_meas_abs (hd2 r)).ennreal_ofReal
      _ ≤ ENNReal.ofReal D * ENNReal.ofReal η := by gcongr; exact hmean r hr c'
      _ = _ := (ENNReal.ofReal_mul hD0).symm
  have htime : ∀ (G : ℝ → ℝ≥0∞) (b : ℝ), 0 ≤ b → (∀ r ∈ Icc (t - T) t, G r ≤ ENNReal.ofReal b) →
      ∫⁻ r in Icc (t - T) t, G r ≤ ENNReal.ofReal (T * b) := by
    intro G b hb hG
    calc _ ≤ ∫⁻ _r in Icc (t - T) t, ENNReal.ofReal b := setLIntegral_mono measurable_const hG
      _ = _ := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul hb]
        congr 1; ring
  have e1 : ENNReal.ofReal (1 / (2 * 1)) * (∫⁻ r in Icc (t - T) t,
      ∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ (univ : Set Vec3),
        ENNReal.ofReal (|z'.2 0 - z.2 0| * d (r, z') ^ 2)) ≤ ENNReal.ofReal (T * ((1 + R) * A * η)) := by
    refine le_trans (mul_le_of_le_one_left bot_le (ENNReal.ofReal_le_one.2 (by norm_num))) ?_
    apply htime _ _ (by positivity)
    intro r hr
    apply hcomp r hr _ _ _ (by positivity)
    filter_upwards [hpt r] with z' hz'
    apply (core_planar_flux_point z'.2 (z.2 0) hz'.1).trans
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hA
    linarith
  have e2 : (⨆ r ∈ Icc (t - T) t, ∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ
      (univ : Set Vec3), ENNReal.ofReal (d (r, z') ^ 2)) ≤ ENNReal.ofReal (A * η) := by
    apply iSup₂_le
    intro r hr
    apply hcomp r hr _ _ _ hA
    filter_upwards [hpt r] with z' hz'
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hz'.2.2.1 (abs_nonneg _)
  have e3 : (∫⁻ r in Icc (t - T) t, ∫⁻ z' in Icc (z.1 + z.2 0 * (r - t₀)) (z.1 + z.2 0 * (r - t₀) + 2 * 1) ×ˢ
      (univ : Set Vec3), ENNReal.ofReal |2 * d (r, z') * J (r, z')|) ≤ ENNReal.ofReal (T * (2 * K * η)) := by
    apply htime _ _ (by positivity)
    intro r hr
    apply hcomp r hr _ _ _ (by positivity)
    filter_upwards [hD.J_bound r (haa.trans (hta.trans hr.1))] with z' hz'
    rw [abs_mul, abs_mul, abs_two]
    calc 2 * |d (r, z')| * |J (r, z')| ≤ 2 * |d (r, z')| * K := by gcongr
      _ = _ := by ring
  have h2 : (∫⁻ r in Icc (t - T) t, ∫⁻ w : Vec3, ENNReal.ofReal (|w 0 - z.2 0| *
      d (r, z.1 + z.2 0 * (r - t₀), w) ^ 2)) ≤ ENNReal.ofReal ε := by
    refine h1.trans ?_
    have h3 := add_le_add e1 (add_le_add (mul_le_mul_right e2 2) e3)
    refine h3.trans ?_
    have h4 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    rw [h4, ← ENNReal.ofReal_mul two_pos.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h5 : η * C = ε := div_mul_cancel₀ _ hC.ne'
    have h6 : η * C = T * ((1 + R) * A * η) + (2 * (A * η) + T * (2 * K * η)) + η := by unfold C; ring
    linarith
  apply (ENNReal.ofReal_le_ofReal_iff hε.le).1
  refine le_trans ?_ h2
  refine (core_ofReal_integral_le _ fun s => fluxLine_nonneg d _).trans ?_
  apply lintegral_mono
  intro r
  refine (core_ofReal_integral_le _ fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _)).trans ?_
  apply lintegral_mono
  intro w
  change ENNReal.ofReal (|w 0 - z.2 0| * d (r, z.1 + (r - t₀) * z.2 0, w) ^ 2) ≤ _
  rw [mul_comm (r - t₀)]

/-! ### The collisions near Maxwellians with parameters in a box -/

set_option maxHeartbeats 1600000 in
/-- For bounded velocities the collisions are small if the flux of `(f - M)²` is small, uniformly in the box. -/
theorem remainder_uniform (hZ5 : ZhuCarlemanZ5) {p A m B R δ : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hm : 0 < m)
    (hR : 0 < R) (hδ : 0 < δ) :
    ∃ N > (0 : ℝ), ∀ S : State, S.InBox m B → (∀ w, ang w ^ p * S.gas w ≤ A) →
      ∀ f : Vec3 → ℝ, Measurable f → (∀ w, 0 ≤ f w) → (∀ᵐ w : Vec3 ∂volume, ang w ^ p * |f w - S.gas w| ≤ A) →
      ∀ v : Vec3, ‖v‖ ≤ R → ang v ^ p * |f v - S.gas v| ≤ A →
      |Q f v + nu S.gas v * (f v - S.gas v)| ≤ δ + N * ∫ w : Vec3, |w 0 - v 0| * (f w - S.gas w) ^ 2 := by
  let C := A * (2 / (p - 2))
  have hC : 0 ≤ C := mul_nonneg hA (div_nonneg (by norm_num) (by linarith))
  obtain ⟨N, hN, hconv⟩ := core_planar_convolution hp hA hC hR hδ
  refine ⟨N, hN, ?_⟩
  intro S hS hMA f hf hfn hb v hv hv'
  let M := S.gas
  have hm' : Measurable M := gas_meas S
  have hn : ∀ w, 0 ≤ M w := fun w => (box_gas_pos hm hS w).le
  have hM : ∀ w, ang w ^ p * |M w| ≤ A := fun w => by rw [abs_of_nonneg (hn w)]; exact hMA w
  have hMb : ∀ᵐ w : Vec3 ∂volume, M w ≤ A * ang w ^ (-p) := by
    filter_upwards with w
    exact (le_abs_self _).trans (core_weight_unwrap (hM w))
  let g := fun w => |f w - M w|
  let I := ∫⁻ w : Vec3, ENNReal.ofReal (g w) / ENNReal.ofReal ‖v - w‖
  let L := ∫ w : Vec3, |w 0 - v 0| * g w ^ 2
  have hg : Measurable g := core_meas_abs (hf.sub hm')
  have hgn : ∀ w, 0 ≤ g w := fun w => abs_nonneg _
  have hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p) := by
    filter_upwards [hb] with w hw
    exact core_weight_unwrap hw
  have hgv : g v ≤ A := (core_planar_weights hp hA v (hgn v) hv').2.2
  have hmv : M v ≤ A := (le_abs_self _).trans ((core_planar_weights hp hA v (abs_nonneg _) (hM v)).2.2)
  have hν : 0 ≤ nu g v := integral_nonneg (fun w => mul_nonneg (norm_nonneg _) (hgn w))
  have hL : 0 ≤ L := integral_nonneg (fun w => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  have hplus : ∀ a : Vec3 → ℝ, (∀ w, 0 ≤ a w) → 0 ≤ Qplus a g v := by
    intro a ha
    apply integral_nonneg
    intro w
    apply integral_nonneg
    intro σ
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (ha _) (hgn _))
  let X := max (Qplus M g v) (Qplus g g v)
  have hX : 0 ≤ X := (hplus M hn).trans (le_max_left _ _)
  have hXb : ENNReal.ofReal X ≤ ENNReal.ofReal C * I := by
    rcases le_total (Qplus M g v) (Qplus g g v) with h | h
    · unfold X
      rw [max_eq_right h]
      exact core_planar_gain_potential hZ5 hp hA hg hg hgn hgn hgb v
    · unfold X
      rw [max_eq_left h]
      exact core_planar_gain_potential hZ5 hp hA hm' hg hn hgn hMb v
  have hmain : 3 * X + 2 * A * nu g v ≤ δ + N * L := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ δ + N * L)).mp
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
      ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * A)]
    apply le_trans _ (hconv g hg hgn hb v hv)
    apply add_le_add
    · rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), mul_assoc]
      exact mul_le_mul_right hXb _
    · apply mul_le_mul_right
      exact core_ofReal_integral_le _ (fun w => mul_nonneg (norm_nonneg _) (hgn w))
  have herr := core_collision_remainder hZ5 hp hA (box_ρ_pos hm hS) (box_θ_pos hm hS) (u := S.u • e1) hf hfn hb v
  have hL' : L = ∫ w : Vec3, |w 0 - v 0| * (f w - M w) ^ 2 := by
    unfold L g
    simp only [sq_abs]
  change |Q f v + nu M v * (f v - M v)| ≤ δ + N * ∫ w : Vec3, |w 0 - v 0| * (f w - M w) ^ 2
  rw [← hL']
  apply le_trans herr
  apply le_trans _ hmain
  change 2 * Qplus M g v + M v * nu g v + (Qplus g g v + g v * nu g v) ≤ 3 * X + 2 * A * nu g v
  have h1 : Qplus M g v ≤ X := le_max_left _ _
  have h2 : Qplus g g v ≤ X := le_max_right _ _
  linarith only [h1, h2, mul_le_mul_of_nonneg_right hmv hν, mul_le_mul_of_nonneg_right hgv hν]

/-- The gain terms with a Maxwellian and a small function are at most one gain term of a weighted sum. -/
theorem gain_le_square (hZ5 : ZhuCarlemanZ5) {p A lam : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hl : 0 < lam) (hl1 : lam ≤ 1)
    {M g : Vec3 → ℝ} (hM : Measurable M) (hg : Measurable g) (hMn : ∀ w, 0 ≤ M w) (hgn : ∀ w, 0 ≤ g w)
    (hMb : ∀ᵐ w : Vec3 ∂volume, M w ≤ A * ang w ^ (-p)) (hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p))
    (v : Vec3) :
    2 * Qplus M g v + Qplus g g v ≤ Qplus (fun w => lam * M w + lam⁻¹ * g w) (fun w => lam * M w + lam⁻¹ * g w) v := by
  let F : Vec3 → ℝ := fun w => lam * M w + lam⁻¹ * g w
  let A' := lam * A + lam⁻¹ * A
  have hA' : 0 ≤ A' := by unfold A'; positivity
  have hF : Measurable F := (hM.const_mul _).add (hg.const_mul _)
  have hFn : ∀ w, 0 ≤ F w := fun w => add_nonneg (mul_nonneg hl.le (hMn w)) (mul_nonneg (inv_nonneg.2 hl.le) (hgn w))
  have hFb : ∀ᵐ w : Vec3 ∂volume, F w ≤ A' * ang w ^ (-p) := by
    filter_upwards [hMb, hgb] with w h1 h2
    calc F w ≤ lam * (A * ang w ^ (-p)) + lam⁻¹ * (A * ang w ^ (-p)) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 hl.le) (mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hl.le))
      _ = _ := by unfold A'; ring
  have hMg := core_kernel_integrable hZ5 hp hA hM hg hMn hgn hMb hgb v
  have hgM := core_kernel_integrable hZ5 hp hA hg hM hgn hMn hgb hMb v
  have hgg := core_kernel_integrable hZ5 hp hA hg hg hgn hgn hgb hgb v
  have hFF := core_kernel_integrable hZ5 hp hA' hF hF hFn hFn hFb hFb v
  have he := core_Qplus_swap hZ5 hg hM hgn hMn hgM hMg
  change 2 * Qplus M g v + Qplus g g v ≤ Qplus F F v
  have h1 : 2 * Qplus M g v + Qplus g g v =
      ∫ z, (core_kernel M g v z + core_kernel g M v z) + core_kernel g g v z ∂(volume.prod sphereProb) := by
    have hadd := integral_add (hMg.add hgM) hgg
    simp only [Pi.add_apply] at hadd
    rw [hadd, integral_add hMg hgM, core_kernel_integral hMg, core_kernel_integral hgM, core_kernel_integral hgg, he]
    ring
  rw [h1, ← core_kernel_integral hFF]
  apply integral_mono ((hMg.add hgM).add hgg) hFF
  intro z
  simp only [Pi.add_apply, core_kernel, F]
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have a1 := hMn (vPost v z.1 z.2.1)
  have a2 := hMn (wPost v z.1 z.2.1)
  have b1 := hgn (vPost v z.1 z.2.1)
  have b2 := hgn (wPost v z.1 z.2.1)
  set x1 := M (vPost v z.1 z.2.1)
  set x2 := M (wPost v z.1 z.2.1)
  set y1 := g (vPost v z.1 z.2.1)
  set y2 := g (wPost v z.1 z.2.1)
  have h2 : (lam * x1 + lam⁻¹ * y1) * (lam * x2 + lam⁻¹ * y2) =
      lam ^ 2 * (x1 * x2) + x1 * y2 + y1 * x2 + (lam⁻¹) ^ 2 * (y1 * y2) := by
    field_simp
    ring
  rw [h2]
  have h3 : 1 ≤ (lam⁻¹) ^ 2 := one_le_pow₀ ((one_le_inv₀ hl).2 hl1)
  have h4 : y1 * y2 ≤ (lam⁻¹) ^ 2 * (y1 * y2) := le_mul_of_one_le_left (mul_nonneg b1 b2) h3
  have h5 : 0 ≤ lam ^ 2 * (x1 * x2) := by positivity
  linarith

/-- The first moment bounds the collision frequency. -/
theorem nu_le_moment {g : Vec3 → ℝ} (hg : Measurable g) (hgn : ∀ w, 0 ≤ g w)
    (hi : Integrable (fun w => ang w * g w)) (v : Vec3) :
    Integrable (fun w => ‖v - w‖ * g w) ∧ nu g v ≤ 2 * ang v * ∫ w, ang w * g w := by
  have hle : ∀ w, ‖v - w‖ * g w ≤ 2 * ang v * (ang w * g w) := by
    intro w
    calc _ ≤ (2 * ang v * ang w) * g w := mul_le_mul_of_nonneg_right (norm_sub_le_two_ang_mul v w) (hgn w)
      _ = _ := by ring
  have h1 : Integrable (fun w => ‖v - w‖ * g w) := by
    apply (hi.const_mul (2 * ang v)).mono' (by fun_prop)
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (hgn w))]
    exact hle w
  refine ⟨h1, ?_⟩
  unfold nu
  rw [← integral_const_mul]
  exact integral_mono h1 (hi.const_mul _) hle

set_option maxHeartbeats 3200000 in
/-- For large velocities the collisions are at most a part of the loss, uniformly in the box. -/
theorem gain_uniform (hZ4 : ZhuGainLossZ4) (hZ5 : ZhuCarlemanZ5) {p A m B : ℝ} (hp : 6 < p) (hA : 0 ≤ A) (hm : 0 < m)
    (hB : 1 ≤ B) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∃ R ≥ (1 : ℝ), ∃ n₀ > (0 : ℝ),
      ∀ S : State, S.InBox m B → (∀ w, ang w ^ p * S.gas w ≤ A) →
      ∀ f : Vec3 → ℝ, Measurable f → (∀ w, 0 ≤ f w) → ∀ b, 0 ≤ b → b ≤ A →
      (∀ᵐ w : Vec3 ∂volume, ang w ^ p * |f w - S.gas w| ≤ b) → (∫ w, ang w * |f w - S.gas w|) ≤ n₀ →
      ∀ v : Vec3, R ≤ ‖v‖ → ang v ^ p * |f v - S.gas v| ≤ b →
      |Q f v + nu S.gas v * (f v - S.gas v)| ≤ nu S.gas v * (ang v ^ (-p) * ((1 - η) * b + ε)) := by
  obtain ⟨η, Cp, hη, hη2, hCp, hgain⟩ := hZ4 p hp
  obtain ⟨c₀, hc₀, hnu⟩ := box_nu_lower hm hB
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  refine ⟨η, ⟨hη, by linarith⟩, ?_⟩
  intro ε hε
  -- the choice of the numbers
  obtain ⟨lam, hl, hl1, hlA⟩ : ∃ lam : ℝ, 0 < lam ∧ lam ≤ 1 ∧ lam ^ 2 * A ≤ ε / 4 := by
    refine ⟨min 1 (ε / (4 * (A + 1))), by positivity, min_le_left _ _, ?_⟩
    have h1 : 0 < min 1 (ε / (4 * (A + 1))) := by positivity
    calc _ ≤ (1 * (ε / (4 * (A + 1)))) * A := by
          rw [sq]
          apply mul_le_mul_of_nonneg_right _ hA
          exact mul_le_mul (min_le_left _ _) (min_le_right _ _) h1.le zero_le_one
      _ ≤ (1 * (ε / (4 * (A + 1)))) * (A + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε / 4 := by field_simp
  let X := 2 * A * (Cp * (2 / η * (A * I)))
  have hX : 0 ≤ X := by unfold X; positivity
  let Y := (A + A * (lam⁻¹) ^ 2) * ((1 + Cp) * 2)
  have hY : 0 ≤ Y := by unfold Y; positivity
  let R := 1 + X / (ε / 4 * c₀)
  have hR1 : 1 ≤ R := by unfold R; have : 0 ≤ X / (ε / 4 * c₀) := by positivity
                         linarith
  have hRX : X ≤ ε / 4 * c₀ * R := by
    unfold R
    have h1 : ε / 4 * c₀ * (1 + X / (ε / 4 * c₀)) = ε / 4 * c₀ + X := by field_simp
    rw [h1]
    have : 0 ≤ ε / 4 * c₀ := by positivity
    linarith
  let Z := Y + 4 * A + 1
  have hZ : 0 < Z := by unfold Z; positivity
  let n₀ := ε / 4 * c₀ / Z
  have hn₀ : 0 < n₀ := by unfold n₀; positivity
  have hnZ : n₀ * Z = ε / 4 * c₀ := div_mul_cancel₀ _ hZ.ne'
  have hnY : Y * n₀ + 4 * A * n₀ ≤ ε / 4 * c₀ := by
    have : n₀ * Z = Y * n₀ + 4 * A * n₀ + n₀ := by unfold Z; ring
    linarith
  refine ⟨R, hR1, n₀, hn₀, ?_⟩
  intro S hS hMA f hf hfn b hb0 hbA hb hn v hv hvb
  let M := S.gas
  have hM : Measurable M := gas_meas S
  have hMn : ∀ w, 0 ≤ M w := fun w => (box_gas_pos hm hS w).le
  let g := fun w => |f w - M w|
  have hg : Measurable g := core_meas_abs (hf.sub hM)
  have hgn : ∀ w, 0 ≤ g w := fun w => abs_nonneg _
  have hap := ang_pos v
  have hwp : 0 < ang v ^ p := Real.rpow_pos_of_pos hap _
  have hbA' : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |f w - S.gas w| ≤ A := by
    filter_upwards [hb] with w hw using hw.trans hbA
  have hMb : ∀ w : Vec3, M w ≤ A * ang w ^ (-p) := by
    intro w
    have := core_weight_unwrap (q := p) (W := A) (v := w) (x := M w) (by rw [abs_of_nonneg (hMn w)]; exact hMA w)
    exact (le_abs_self _).trans this
  have hgb : ∀ᵐ w : Vec3 ∂volume, g w ≤ A * ang w ^ (-p) := by
    filter_upwards [hbA'] with w hw
    exact core_weight_unwrap hw
  have hrem := core_collision_remainder hZ5 hp hA (box_ρ_pos hm hS) (box_θ_pos hm hS) (u := S.u • e1) hf hfn hbA' v
  change |Q f v + nu M v * (f v - M v)| ≤ 2 * Qplus M g v + M v * nu g v + (Qplus g g v + g v * nu g v) at hrem
  change |Q f v + nu M v * (f v - M v)| ≤ nu M v * (ang v ^ (-p) * ((1 - η) * b + ε))
  have hsq := gain_le_square hZ5 hp hA hl hl1 hM hg hMn hgn (Eventually.of_forall hMb) hgb v
  set F : Vec3 → ℝ := fun w => lam * M w + lam⁻¹ * g w with hFdef
  have hF : Measurable F := (hM.const_mul _).add (hg.const_mul _)
  have hli : 0 < lam⁻¹ := inv_pos.2 hl
  have hFn : ∀ w, 0 ≤ F w := fun w => add_nonneg (mul_nonneg hl.le (hMn w)) (mul_nonneg hli.le (hgn w))
  -- the norm of F
  have hFb : ∀ᵐ w : Vec3 ∂volume, ang w ^ p * |F w| ≤ lam * A + lam⁻¹ * b := by
    filter_upwards [hb] with w hw
    rw [abs_of_nonneg (hFn w)]
    calc _ = lam * (ang w ^ p * M w) + lam⁻¹ * (ang w ^ p * g w) := by rw [hFdef]; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hMA w) hl.le) (mul_le_mul_of_nonneg_left hw hli.le)
  have hBF : 0 ≤ lam * A + lam⁻¹ * b := by positivity
  obtain ⟨hFfin, hFnorm⟩ := core_slice_sup hBF hFb
  have hg1 := hgain F hF hFn hFfin v
  -- the moments
  have hig : Integrable (fun w => ang w * g w) := by
    have h1 := integrable_ang_mul_of_le (k := 1) (hf.sub hM) (by norm_num) (A := A) (by
      filter_upwards [hbA'] with w hw
      exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (one_le_ang w) hp.le)
        (abs_nonneg _)).trans hw)
    simpa only [Real.rpow_one, Pi.sub_apply] using h1
  obtain ⟨hνgi, hνg⟩ := nu_le_moment hg hgn hig v
  have hνg' : nu g v ≤ 2 * ang v * n₀ := hνg.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  obtain ⟨hνMi, hνM⟩ := hnu S hS v
  have hνM' : c₀ * ang v ≤ nu M v := hνM
  have hνMi' : Integrable (fun w : Vec3 => ‖v - w‖ * M w) := hνMi
  have hνM0 : 0 < nu M v := lt_of_lt_of_le (by positivity) hνM'
  have hνg0 : 0 ≤ nu g v := integral_nonneg fun w => mul_nonneg (norm_nonneg _) (hgn w)
  have hνF : nu F v = lam * nu M v + lam⁻¹ * nu g v := by
    unfold nu
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hνMi'.const_mul _) (hνgi.const_mul _)]
    apply integral_congr_ae
    filter_upwards with w
    rw [hFdef]
    ring
  -- the tail
  let D := {w : Vec3 | η * ang v ≤ ang w}
  have hDm : MeasurableSet D := measurableSet_le measurable_const core_ang_meas
  have hcoord : ∀ w : Vec3, |w 0 - v 0| ≤ ‖v - w‖ := by
    intro w
    calc |w 0 - v 0| = |(w - v) 0| := rfl
      _ ≤ ‖w - v‖ := PiLp.norm_apply_le (w - v) 0
      _ = ‖v - w‖ := norm_sub_rev _ _
  have hi4 := core_int_four
  have htail : (∫ w in D, |w 0 - v 0| * F w) ≤ lam * (2 / η * (A * I)) + lam⁻¹ * nu g v := by
    have hmaj : Integrable (fun w => lam * (2 / η * (A * ang w ^ (-4 : ℝ))) + lam⁻¹ * (‖v - w‖ * g w)) :=
      (((hi4.const_mul A).const_mul (2 / η)).const_mul lam).add (hνgi.const_mul _)
    have hnn : ∀ w, 0 ≤ lam * (2 / η * (A * ang w ^ (-4 : ℝ))) + lam⁻¹ * (‖v - w‖ * g w) := by
      intro w
      have h1 := Real.rpow_nonneg (ang_pos w).le (-4 : ℝ)
      have h2 := hgn w
      positivity
    calc (∫ w in D, |w 0 - v 0| * F w)
        ≤ ∫ w in D, (lam * (2 / η * (A * ang w ^ (-4 : ℝ))) + lam⁻¹ * (‖v - w‖ * g w)) := by
          apply integral_mono_of_nonneg (Eventually.of_forall fun w => mul_nonneg (abs_nonneg _) (hFn w))
            hmaj.integrableOn
          filter_upwards [ae_restrict_mem hDm] with w hw
          have hw' : η * ang v ≤ ang w := hw
          have haw := ang_pos w
          have h1 : |w 0 - v 0| * M w ≤ 2 / η * (A * ang w ^ (-4 : ℝ)) := by
            have h2 : |w 0 - v 0| ≤ 2 / η * ang w ^ 2 := by
              refine (hcoord w).trans ((norm_sub_le_two_ang_mul v w).trans ?_)
              have h3 : ang v ≤ ang w / η := (le_div_iff₀ hη).2 (by linarith)
              calc 2 * ang v * ang w ≤ 2 * (ang w / η) * ang w := by gcongr
                _ = _ := by ring
            calc _ ≤ (2 / η * ang w ^ 2) * (A * ang w ^ (-p)) := mul_le_mul h2 (hMb w) (hMn w) (by positivity)
              _ = 2 / η * (A * ang w ^ (2 + -p)) := by rw [Real.rpow_add haw, Real.rpow_two]; ring
              _ ≤ _ := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply mul_le_mul_of_nonneg_left _ hA
                exact Real.rpow_le_rpow_of_exponent_le (one_le_ang w) (by linarith)
          calc |w 0 - v 0| * F w = lam * (|w 0 - v 0| * M w) + lam⁻¹ * (|w 0 - v 0| * g w) := by rw [hFdef]; ring
            _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 hl.le)
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hcoord w) (hgn w)) hli.le)
      _ ≤ ∫ w, (lam * (2 / η * (A * ang w ^ (-4 : ℝ))) + lam⁻¹ * (‖v - w‖ * g w)) :=
          setIntegral_le_integral hmaj (Eventually.of_forall hnn)
      _ = _ := by
          rw [integral_add (((hi4.const_mul A).const_mul (2 / η)).const_mul lam) (hνgi.const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
          rfl
  have hav1 := one_le_ang v
  have hRv : R ≤ ang v := hv.trans (norm_le_ang v)
  -- the gain
  have hgainb : ang v ^ p * Qplus F F v ≤ (1 - η) * b * nu M v + 3 * (ε / 4) * nu M v - 4 * A * n₀ * ang v := by
    have h1 : (1 - η) * nu F v + Cp * (∫ w in D, |w 0 - v 0| * F w) ≤
        (1 - η) * (lam * nu M v) + Cp * (lam * (2 / η * (A * I))) + lam⁻¹ * ((1 + Cp) * (2 * ang v * n₀)) := by
      rw [hνF]
      have h2 := mul_le_mul_of_nonneg_left htail hCp.le
      have h3 : (1 - η) * (lam⁻¹ * nu g v) + Cp * (lam⁻¹ * nu g v) ≤ lam⁻¹ * ((1 + Cp) * (2 * ang v * n₀)) := by
        have h4 : (1 - η) * (lam⁻¹ * nu g v) + Cp * (lam⁻¹ * nu g v) = lam⁻¹ * ((1 - η + Cp) * nu g v) := by ring
        rw [h4]
        apply mul_le_mul_of_nonneg_left _ hli.le
        exact mul_le_mul (by linarith) hνg' hνg0 (by linarith)
      linarith
    have h0 : 0 ≤ (1 - η) * (lam * nu M v) + Cp * (lam * (2 / η * (A * I))) + lam⁻¹ * ((1 + Cp) * (2 * ang v * n₀)) := by
      have : 0 ≤ 1 - η := by linarith
      positivity
    have h5 : ang v ^ p * Qplus F F v ≤ (lam * A + lam⁻¹ * b) *
        ((1 - η) * (lam * nu M v) + Cp * (lam * (2 / η * (A * I))) + lam⁻¹ * ((1 + Cp) * (2 * ang v * n₀))) := by
      refine hg1.trans ((mul_le_mul_of_nonneg_left h1 ENNReal.toReal_nonneg).trans ?_)
      exact mul_le_mul_of_nonneg_right hFnorm h0
    have hll : lam⁻¹ * lam = 1 := inv_mul_cancel₀ hl.ne'
    have h6 : (lam * A + lam⁻¹ * b) *
        ((1 - η) * (lam * nu M v) + Cp * (lam * (2 / η * (A * I))) + lam⁻¹ * ((1 + Cp) * (2 * ang v * n₀))) =
        (1 - η) * b * nu M v + (1 - η) * (lam ^ 2 * A) * nu M v + (lam ^ 2 * A + b) * (Cp * (2 / η * (A * I))) +
          (A + b * (lam⁻¹) ^ 2) * ((1 + Cp) * 2) * n₀ * ang v := by
      field_simp
      ring
    rw [h6] at h5
    have h7 : (1 - η) * (lam ^ 2 * A) * nu M v ≤ ε / 4 * nu M v := by
      apply mul_le_mul_of_nonneg_right _ hνM0.le
      have : 0 ≤ lam ^ 2 * A := by positivity
      nlinarith
    have h8 : (lam ^ 2 * A + b) * (Cp * (2 / η * (A * I))) ≤ ε / 4 * nu M v := by
      calc _ ≤ 2 * A * (Cp * (2 / η * (A * I))) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have : lam ^ 2 * A ≤ 1 * A := mul_le_mul_of_nonneg_right (pow_le_one₀ hl.le hl1) hA
            linarith
        _ ≤ ε / 4 * c₀ * R := hRX
        _ ≤ ε / 4 * (c₀ * ang v) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRv hc₀.le) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hνM' (by positivity)
    have h9 : (A + b * (lam⁻¹) ^ 2) * ((1 + Cp) * 2) * n₀ * ang v ≤ ε / 4 * nu M v - 4 * A * n₀ * ang v := by
      have h10 : (A + b * (lam⁻¹) ^ 2) * ((1 + Cp) * 2) * n₀ ≤ Y * n₀ := by
        apply mul_le_mul_of_nonneg_right _ hn₀.le
        unfold Y
        gcongr
      have h11 : (Y * n₀ + 4 * A * n₀) * ang v ≤ ε / 4 * c₀ * ang v := mul_le_mul_of_nonneg_right hnY hap.le
      have h12 : ε / 4 * c₀ * ang v ≤ ε / 4 * nu M v := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hνM' (by positivity)
      have h13 := mul_le_mul_of_nonneg_right h10 hap.le
      linarith
    linarith
  -- the loss
  have hloss : ang v ^ p * ((M v + g v) * nu g v) ≤ 4 * A * n₀ * ang v := by
    have h1 : ang v ^ p * (M v + g v) ≤ 2 * A := by
      have h2 := hMA v
      have h3 : ang v ^ p * g v ≤ b := hvb
      change ang v ^ p * M v ≤ A at h2
      linarith
    calc _ = (ang v ^ p * (M v + g v)) * nu g v := by ring
      _ ≤ 2 * A * (2 * ang v * n₀) := mul_le_mul h1 hνg' hνg0 (by positivity)
      _ = _ := by ring
  have hall : ang v ^ p * |Q f v + nu M v * (f v - M v)| ≤ nu M v * ((1 - η) * b + ε) := by
    calc _ ≤ ang v ^ p * (Qplus F F v + (M v + g v) * nu g v) := by
          apply mul_le_mul_of_nonneg_left _ hwp.le
          refine hrem.trans ?_
          linarith [hsq]
      _ = ang v ^ p * Qplus F F v + ang v ^ p * ((M v + g v) * nu g v) := by ring
      _ ≤ (1 - η) * b * nu M v + 3 * (ε / 4) * nu M v := by linarith
      _ ≤ _ := by
          have : 0 ≤ ε / 4 * nu M v := by positivity
          linarith
  have hfin := core_weight_unwrap (q := p) (v := v) hall
  calc _ ≤ nu M v * ((1 - η) * b + ε) * ang v ^ (-p) := hfin
    _ = _ := by ring

/-! ### The difference tends to zero in the norm of the solution -/

theorem ae_of_path {t₀ t : ℝ} {P : Phase → Prop} (hP : MeasurableSet {z | P z})
    (h : ∀ᵐ z : Phase ∂volume, P (linePath t₀ t z)) : ∀ᵐ z : Phase ∂volume, P z := by
  rw [← (linePath_mp t₀ t).map_eq]
  exact (ae_map_iff (linePath_mp t₀ t).measurable.aemeasurable hP).mpr h

theorem mild_window {y D : ℝ → ℝ} {t₀ a t y₀ : ℝ} (hta : t₀ ≤ a) (hat : a ≤ t)
    (h : ∀ s ≥ t₀, IntervalIntegrable D volume t₀ s ∧ y s = y₀ + ∫ r in t₀..s, D r) :
    IntervalIntegrable D volume a t ∧ ∀ b ∈ Icc a t, y b = y a + ∫ r in a..b, D r := by
  have ha := h a hta
  refine ⟨ha.1.symm.trans (h t (hta.trans hat)).1, ?_⟩
  intro b hb
  have hb' := h b (hta.trans hb.1)
  have h1 := intervalIntegral.integral_add_adjacent_intervals ha.1 (ha.1.symm.trans hb'.1)
  linarith [ha.2, hb'.2]

theorem exp_small {c A e T : ℝ} (hc : 0 < c) (he : 0 < e) (hT : T = A / (e * c) + 1) :
    Real.exp (-(c * T)) * A ≤ e := by
  rw [Real.exp_neg, inv_mul_eq_div]
  apply (div_le_iff₀ (Real.exp_pos _)).2
  have h1 : A / e ≤ c * T + 1 := by
    have h2 : c * T = A / e + c := by rw [hT]; field_simp
    linarith
  have h3 := h1.trans (Real.add_one_le_exp (c * T))
  rw [mul_comm]
  exact (div_le_iff₀ he).mp h3

/-- The collision frequency of the Maxwellian at a point. -/
theorem gasNu_meas {p t₀ m B A K E : ℝ} {S : ℝ → ℝ → State} {f d J : ℝ × Phase → ℝ}
    (hD : LineData p t₀ m B A K E S f d J) :
    Measurable (fun q : ℝ × Phase => nu (S q.1 q.2.1).gas q.2.2) := by
  have h1 : (fun q : ℝ × Phase => nu (S q.1 q.2.1).gas q.2.2) =
      fun q => ∫ w : Vec3, ‖q.2.2 - w‖ * (f (q.1, q.2.1, w) - d (q.1, q.2.1, w)) := by
    ext q
    unfold nu
    apply integral_congr_ae
    filter_upwards with w
    rw [hD.d_eq (q.1, q.2.1, w)]
    ring
  rw [h1]
  apply core_meas_integral (fun (q : ℝ × Phase) (w : Vec3) => ‖q.2.2 - w‖ * (f (q.1, q.2.1, w) - d (q.1, q.2.1, w)))
  have hc : Measurable (fun z : (ℝ × Phase) × Vec3 => ((z.1.1, z.1.2.1, z.2) : ℝ × Phase)) := by fun_prop
  exact (show Measurable (fun z : (ℝ × Phase) × Vec3 => ‖z.1.2.2 - z.2‖) by fun_prop).mul
    ((hD.f_meas.comp hc).sub (hD.d_meas.comp hc))

theorem slice_meas {g : ℝ × Phase → ℝ} (hg : Measurable g) (t x : ℝ) : Measurable (fun w : Vec3 => g (t, x, w)) :=
  hg.comp (f := fun w : Vec3 => (t, x, w)) (by fun_prop)

set_option maxHeartbeats 1600000 in
/-- The convergence for bounded velocities. -/
theorem local_decay (H : CitedInputs) {p t₀ m B A K E : ℝ} {S : ℝ → ℝ → State} {f d J : ℝ × Phase → ℝ} (hp : 6 < p)
    (hm : 0 < m) (hB : 1 ≤ B) (hA : 0 ≤ A) (hK : 0 ≤ K) (hE : 0 ≤ E) (ht₀ : 0 < t₀)
    (hD : LineData p t₀ m B A K E S f d J) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε) :
    ∃ a₀ ≥ t₀, ∀ t ≥ a₀, ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → |d (t, z)| ≤ ε := by
  obtain ⟨c₀, hc₀, hnu⟩ := box_nu_lower hm hB
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  let e := ε / 4
  have he : 0 < e := by unfold e; positivity
  let T := A / (e * c₀) + 1
  have hT : 0 < T := by unfold T; positivity
  have hexp : Real.exp (-(c₀ * T)) * A ≤ e := exp_small hc₀ he rfl
  let δ := e / T
  have hδ : 0 < δ := by unfold δ; positivity
  have hδT : T * δ = e := by unfold δ; field_simp
  obtain ⟨N, hN, hrem⟩ := remainder_uniform H.carleman (B := B) hp hA hm hR hδ
  obtain ⟨a₁, ha₁, hflux⟩ := flux_small hp hA hK hD hR hT (div_pos he hN)
  let L := ((1 + R) * A) * A * I
  let P : ℝ × Phase → Prop := fun q => ‖q.2.2‖ ≤ R →
    |J q + nu (S q.1 q.2.1).gas q.2.2 * d q| ≤ δ + N * fluxLine d q + E / q.1 ∧ fluxLine d q ≤ L
  have hνm := gasNu_meas hD
  have hflm := fluxLine_meas hD.d_meas
  have hPm : MeasurableSet {q | P q} := by
    simp only [P, imp_iff_not_or]
    have a1 : MeasurableSet {q : ℝ × Phase | ‖q.2.2‖ ≤ R} :=
      measurableSet_le (show Measurable fun q : ℝ × Phase => ‖q.2.2‖ by fun_prop) measurable_const
    have a2 : MeasurableSet {q : ℝ × Phase |
        |J q + nu (S q.1 q.2.1).gas q.2.2 * d q| ≤ δ + N * fluxLine d q + E / q.1} :=
      measurableSet_le (core_meas_abs (hD.J_meas.add (hνm.mul hD.d_meas)))
        ((measurable_const.add (hflm.const_mul N)).add (measurable_const.div measurable_fst))
    have a3 : MeasurableSet {q : ℝ × Phase | fluxLine d q ≤ L} := measurableSet_le hflm measurable_const
    exact a1.compl.union (a2.inter a3)
  have hPae : ∀ s ≥ t₀, ∀ᵐ z : Phase ∂volume, P (s, z) := by
    intro s hs
    have hset : MeasurableSet {z : Phase | P (s, z)} := (measurable_const.prodMk measurable_id) hPm
    apply (Measure.ae_prod_iff_ae_ae hset).2
    have h1 : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, ang v ^ p * |d (s, x, v)| ≤ A := Measure.ae_ae_of_ae_prod (hD.d_bound s)
    have h2 : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, ang v ^ p * |J (s, x, v) - Q (fun w => f (s, x, w)) v| ≤ E / s :=
      Measure.ae_ae_of_ae_prod (hD.J_eq s hs)
    filter_upwards [h1, h2] with x hx1 hx2
    have hde : ∀ w : Vec3, f (s, x, w) - (S s x).gas w = d (s, x, w) := fun w => (hD.d_eq (s, x, w)).symm
    filter_upwards [hx1, hx2] with v hv1 hv2
    intro hvR
    have hvR' : ‖v‖ ≤ R := hvR
    have h3 := hrem (S s x) (hD.box s x) (hD.gas_bound s x) (fun w => f (s, x, w)) (slice_meas hD.f_meas s x)
      (fun w => hD.f_nonneg _) (by simpa only [hde] using hx1) v hvR' (by simpa only [hde] using hv1)
    simp only [hde] at h3
    constructor
    · change |J (s, x, v) + nu (S s x).gas v * d (s, x, v)| ≤ δ + N * fluxLine d (s, x, v) + E / s
      have h4 : J (s, x, v) + nu (S s x).gas v * d (s, x, v) =
          (Q (fun w => f (s, x, w)) v + nu (S s x).gas v * d (s, x, v)) + (J (s, x, v) - Q (fun w => f (s, x, w)) v) := by
        ring
      rw [h4]
      refine (abs_add_le _ _).trans (add_le_add h3 ?_)
      exact (le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_rpow (one_le_ang v) (by linarith))).trans hv2
    · have h5 := (core_planar_flux_slice hp hA (g := fun w => |d (s, x, w)|) (core_meas_abs (slice_meas hD.d_meas s x))
        (fun w => abs_nonneg _) hx1 (v 0)).2
      simp only [sq_abs] at h5
      refine h5.trans ?_
      have h6 : |v 0| ≤ R := (PiLp.norm_apply_le v 0).trans hvR'
      unfold L
      gcongr
  have hpaths := ae_paths hPm hPae
  refine ⟨max (a₁ + T) (t₀ + T + E / δ), ?_, ?_⟩
  · refine le_trans ?_ (le_max_right _ _)
    have : 0 ≤ E / δ := by positivity
    linarith
  intro t ht
  have ht1 : a₁ + T ≤ t := (le_max_left _ _).trans ht
  have ht2 : t₀ + T + E / δ ≤ t := (le_max_right _ _).trans ht
  have hEδ : 0 ≤ E / δ := by positivity
  have hset : MeasurableSet {z : Phase | ‖z.2‖ ≤ R → |d (t, z)| ≤ ε} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_le (show Measurable fun z : Phase => ‖z.2‖ by fun_prop) measurable_const).compl.union
      (measurableSet_le ((core_meas_abs hD.d_meas).comp (measurable_const.prodMk measurable_id)) measurable_const)
  apply ae_of_path (t₀ := t₀) (t := t) hset
  have hstart : ∀ᵐ z : Phase ∂volume, |d (t - T, linePath t₀ (t - T) z)| ≤ A := by
    filter_upwards [(linePath_mp t₀ (t - T)).quasiMeasurePreserving.ae (hD.d_bound (t - T))] with z hz
    exact (point_bounds hp hA _ hz).2.2.1
  filter_upwards [hpaths, hflux t ht1, hstart, hD.mild] with z hz1 hz2 hz3 hz4
  intro hzR
  have hzR' : ‖z.2‖ ≤ R := hzR
  have hcurve : Measurable (fun s : ℝ => ((s, linePath t₀ s z) : ℝ × Phase)) := by
    unfold linePath
    fun_prop
  have hat : t - T ≤ t := by linarith
  have hta : t₀ ≤ t - T := by linarith
  obtain ⟨hw1, hw2⟩ := mild_window (y := fun s => d (s, linePath t₀ s z)) (D := fun s => J (s, linePath t₀ s z))
    (y₀ := d (t₀, z)) hta hat hz4
  have hfli : IntervalIntegrable (fun s => fluxLine d (s, linePath t₀ s z)) volume (t - T) t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hat]
    have hc : IntegrableOn (fun _ : ℝ => L) (Ioc (t - T) t) volume := integrableOn_const (by simp) (by simp)
    have hcm : Measurable (fun s => fluxLine d (s, linePath t₀ s z)) := hflm.comp hcurve
    apply hc.mono' hcm.aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae hz1, ae_restrict_mem measurableSet_Ioc] with s hs hsI
    rw [Real.norm_eq_abs, abs_of_nonneg (fluxLine_nonneg d _)]
    exact (hs (hta.trans hsI.1.le) hzR').2
  have hHi : IntervalIntegrable (fun s => 2 * δ + N * fluxLine d (s, linePath t₀ s z)) volume (t - T) t :=
    (continuous_const.intervalIntegrable _ _).add (hfli.const_mul N)
  have hfinal := damped_path (y := fun s => d (s, linePath t₀ s z)) (D := fun s => J (s, linePath t₀ s z))
    (r := fun s => nu (S s (linePath t₀ s z).1).gas z.2) (c := c₀) (A := A) (β := 0) hat hc₀ hA le_rfl hz3 hw1 hw2 hHi
    (by
      filter_upwards [ae_restrict_of_ae hz1, ae_restrict_mem measurableSet_Ioc] with s hs hsI
      have hs0 : t₀ ≤ s := hta.trans hsI.1.le
      have hspos : 0 < s := ht₀.trans_le hs0
      refine ⟨?_, ?_, ?_⟩
      · refine le_trans ?_ (hnu _ (hD.box s _) z.2).2
        exact le_mul_of_one_le_right hc₀.le (one_le_ang _)
      · have := fluxLine_nonneg d (s, linePath t₀ s z)
        positivity
      · have h1 := (hs hs0 hzR').1
        have h2 : E / s ≤ δ := by
          rw [div_le_iff₀ hspos]
          have h3 : E / δ ≤ s := by linarith [hsI.1]
          have h4 := (div_le_iff₀ hδ).1 h3
          linarith
        rw [mul_zero, zero_add]
        change |J (s, linePath t₀ s z) + nu (S s (linePath t₀ s z).1).gas z.2 * d (s, linePath t₀ s z)| ≤ _
        refine h1.trans ?_
        change δ + N * fluxLine d (s, linePath t₀ s z) + E / s ≤ _
        linarith)
  refine hfinal.trans ?_
  have h1 : t - (t - T) = T := by ring
  rw [h1, add_zero, intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hfli.const_mul N),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, h1, smul_eq_mul]
  have h2 : ∫ s in (t - T)..t, fluxLine d (s, linePath t₀ s z) ≤ e / N := by
    rw [intervalIntegral.integral_of_le hat, ← integral_Icc_eq_integral_Ioc]
    exact hz2 hzR'
  have h3 : N * ∫ s in (t - T)..t, fluxLine d (s, linePath t₀ s z) ≤ e := by
    calc _ ≤ N * (e / N) := mul_le_mul_of_nonneg_left h2 hN.le
      _ = e := by field_simp
  have h4 : T * (2 * δ) = 2 * e := by linarith
  have h5 : 4 * e = ε := by unfold e; ring
  linarith

/-- The first moment of the difference tends to zero. -/
theorem moment_decay (H : CitedInputs) {p t₀ m B A K E : ℝ} {S : ℝ → ℝ → State} {f d J : ℝ × Phase → ℝ} (hp : 6 < p)
    (hm : 0 < m) (hB : 1 ≤ B) (hA : 0 ≤ A) (hK : 0 ≤ K) (hE : 0 ≤ E) (ht₀ : 0 < t₀)
    (hD : LineData p t₀ m B A K E S f d J) {n₀ : ℝ} (hn : 0 < n₀) :
    ∃ a₀ ≥ t₀, ∀ t ≥ a₀, ∀ᵐ x : ℝ, ∫ w : Vec3, ang w * |d (t, x, w)| ≤ n₀ := by
  let I := ∫ w : Vec3, ang w ^ (-4 : ℝ)
  have hI : 0 ≤ I := integral_nonneg fun w => Real.rpow_nonneg (ang_pos w).le _
  let η := n₀ / (I + 1)
  have hη : 0 < η := by unfold η; positivity
  let R := A / η + 1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨a₀, ha₀, h⟩ := local_decay H hp hm hB hA hK hE ht₀ hD hR (ε := η / (1 + R) ^ 5) (by positivity)
  refine ⟨a₀, ha₀, ?_⟩
  intro t ht
  have h1 : ∀ᵐ z : Phase ∂volume, ang z.2 * |d (t, z)| ≤ η * ang z.2 ^ (-4 : ℝ) := by
    filter_upwards [h t ht, hD.d_bound t] with z hz1 hz2
    have hav := ang_pos z.2
    have hav1 := one_le_ang z.2
    have h6 : ang z.2 ^ (6 : ℕ) * |d (t, z)| ≤ A := by
      refine le_trans ?_ hz2
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hav1 (by norm_num; linarith)
    have h7 : ang z.2 ^ (4 : ℝ) * abs (ang z.2 * |d (t, z)|) ≤ η := by
      rw [abs_of_nonneg (by positivity)]
      have h8 : ang z.2 ^ (4 : ℝ) = ang z.2 ^ (4 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
      rw [h8]
      by_cases hzR : ‖z.2‖ ≤ R
      · have h9 : ang z.2 ≤ 1 + R := (core_ang_le _).trans (by linarith)
        calc _ = ang z.2 ^ 5 * |d (t, z)| := by ring
          _ ≤ (1 + R) ^ 5 * (η / (1 + R) ^ 5) := by
              apply mul_le_mul (pow_le_pow_left₀ hav.le h9 5) (hz1 hzR) (abs_nonneg _) (by positivity)
          _ = η := by field_simp
      · push Not at hzR
        have h9 : R ≤ ang z.2 := hzR.le.trans (norm_le_ang _)
        have h10 : A ≤ η * ang z.2 := by
          have : A / η ≤ ang z.2 := by unfold R at h9; linarith
          have := (div_le_iff₀ hη).1 this
          linarith
        have h11 : (ang z.2 ^ 4 * (ang z.2 * |d (t, z)|)) * ang z.2 ≤ η * ang z.2 := by
          calc _ = ang z.2 ^ 6 * |d (t, z)| := by ring
            _ ≤ _ := h6.trans h10
        exact le_of_mul_le_mul_right h11 hav
    have h12 := core_weight_unwrap h7
    rwa [abs_of_nonneg (by positivity)] at h12
  have h2 : ∀ᵐ x : ℝ, ∀ᵐ w : Vec3, ang w * |d (t, x, w)| ≤ η * ang w ^ (-4 : ℝ) := Measure.ae_ae_of_ae_prod h1
  filter_upwards [h2] with x hx
  calc _ ≤ ∫ w : Vec3, η * ang w ^ (-4 : ℝ) := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun w => mul_nonneg (ang_pos w).le (abs_nonneg _))
          (core_int_four.const_mul η) hx
    _ = η * I := integral_const_mul _ _
    _ ≤ η * (I + 1) := mul_le_mul_of_nonneg_left (by linarith) hη.le
    _ = n₀ := by unfold η; field_simp

/-- From a time on the weighted difference is at most `b`. -/
def DecayTo (p t₀ : ℝ) (d : ℝ × Phase → ℝ) (b : ℝ) : Prop :=
  ∃ a₀ ≥ t₀, ∀ t ≥ a₀, ∀ᵐ z : Phase ∂volume, ang z.2 ^ p * |d (t, z)| ≤ b

set_option maxHeartbeats 1600000 in
/-- The bound gets smaller by a fixed factor. -/
theorem decay_step (H : CitedInputs) {p t₀ m B A K E : ℝ} {S : ℝ → ℝ → State} {f d J : ℝ × Phase → ℝ} (hp : 6 < p)
    (hm : 0 < m) (hB : 1 ≤ B) (hA : 0 ≤ A) (hK : 0 ≤ K) (hE : 0 ≤ E) (ht₀ : 0 < t₀)
    (hD : LineData p t₀ m B A K E S f d J) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ ε > (0 : ℝ), ∀ b, 0 ≤ b → b ≤ A → DecayTo p t₀ d b → DecayTo p t₀ d ((1 - η) * b + ε) := by
  obtain ⟨c₀, hc₀, hnu⟩ := box_nu_lower hm hB
  obtain ⟨η, hη, hgain⟩ := gain_uniform H.gainLoss H.carleman hp hA hm hB
  refine ⟨η, hη, ?_⟩
  intro ε hε b hb0 hbA hdec
  let e := ε / 4
  have he : 0 < e := by unfold e; positivity
  obtain ⟨R, hR, n₀, hn₀, hG⟩ := hgain e he
  have hR0 : 0 < R := by linarith
  obtain ⟨a₁, ha₁, h1⟩ := hdec
  obtain ⟨a₂, ha₂, h2⟩ := moment_decay H hp hm hB hA hK hE ht₀ hD hn₀
  obtain ⟨a₃, ha₃, h3⟩ := local_decay H hp hm hB hA hK hE ht₀ hD hR0 (ε := ε / (1 + R) ^ p) (by positivity)
  let T := A / (e * c₀) + 1
  have hT : 0 < T := by unfold T; positivity
  have hexp : Real.exp (-(c₀ * T)) * A ≤ e := exp_small hc₀ he rfl
  let a' := max a₁ a₂
  have ha' : t₀ ≤ a' := ha₁.trans (le_max_left _ _)
  have hp0 : 0 ≤ p := by linarith
  have hη1 : 0 ≤ 1 - η := by linarith [hη.2]
  let P : ℝ × Phase → Prop := fun q => a' ≤ q.1 → R ≤ ‖q.2.2‖ →
    |J q + nu (S q.1 q.2.1).gas q.2.2 * d q| ≤
      nu (S q.1 q.2.1).gas q.2.2 * (ang q.2.2 ^ (-p) * ((1 - η) * b + e)) + E / q.1 * ang q.2.2 ^ (-p)
  have hνm := gasNu_meas hD
  have hangm : Measurable (fun q : ℝ × Phase => ang q.2.2 ^ (-p)) :=
    (core_ang_meas.comp measurable_snd.snd).pow_const _
  have hPm : MeasurableSet {q | P q} := by
    simp only [P, imp_iff_not_or]
    have b1 : MeasurableSet {q : ℝ × Phase | a' ≤ q.1} := measurableSet_le measurable_const measurable_fst
    have b2 : MeasurableSet {q : ℝ × Phase | R ≤ ‖q.2.2‖} :=
      measurableSet_le measurable_const (show Measurable fun q : ℝ × Phase => ‖q.2.2‖ by fun_prop)
    have b3 : MeasurableSet {q : ℝ × Phase | |J q + nu (S q.1 q.2.1).gas q.2.2 * d q| ≤
        nu (S q.1 q.2.1).gas q.2.2 * (ang q.2.2 ^ (-p) * ((1 - η) * b + e)) + E / q.1 * ang q.2.2 ^ (-p)} :=
      measurableSet_le (core_meas_abs (hD.J_meas.add (hνm.mul hD.d_meas)))
        ((hνm.mul (hangm.mul_const _)).add ((measurable_const.div measurable_fst).mul hangm))
    exact b1.compl.union (b2.compl.union b3)
  have hPae : ∀ s ≥ t₀, ∀ᵐ z : Phase ∂volume, P (s, z) := by
    intro s hs
    by_cases hsa : a' ≤ s
    swap
    · exact Eventually.of_forall fun z h => absurd h hsa
    have hset : MeasurableSet {z : Phase | P (s, z)} := (measurable_const.prodMk measurable_id) hPm
    apply (Measure.ae_prod_iff_ae_ae hset).2
    have g1 : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, ang v ^ p * |d (s, x, v)| ≤ b :=
      Measure.ae_ae_of_ae_prod (h1 s ((le_max_left _ _).trans hsa))
    have g2 : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, ang v ^ p * |J (s, x, v) - Q (fun w => f (s, x, w)) v| ≤ E / s :=
      Measure.ae_ae_of_ae_prod (hD.J_eq s hs)
    filter_upwards [g1, g2, h2 s ((le_max_right _ _).trans hsa)] with x hx1 hx2 hx3
    have hde : ∀ w : Vec3, f (s, x, w) - (S s x).gas w = d (s, x, w) := fun w => (hD.d_eq (s, x, w)).symm
    filter_upwards [hx1, hx2] with v hv1 hv2
    intro _ hvR
    have hvR' : R ≤ ‖v‖ := hvR
    have g3 := hG (S s x) (hD.box s x) (hD.gas_bound s x) (fun w => f (s, x, w)) (slice_meas hD.f_meas s x)
      (fun w => hD.f_nonneg _) b hb0 hbA (by simpa only [hde] using hx1) (by simpa only [hde] using hx3) v hvR'
      (by simpa only [hde] using hv1)
    simp only [hde] at g3
    change |J (s, x, v) + nu (S s x).gas v * d (s, x, v)| ≤
      nu (S s x).gas v * (ang v ^ (-p) * ((1 - η) * b + e)) + E / s * ang v ^ (-p)
    have g4 : J (s, x, v) + nu (S s x).gas v * d (s, x, v) =
        (Q (fun w => f (s, x, w)) v + nu (S s x).gas v * d (s, x, v)) + (J (s, x, v) - Q (fun w => f (s, x, w)) v) := by
      ring
    rw [g4]
    exact (abs_add_le _ _).trans (add_le_add g3 (core_weight_unwrap hv2))
  have hpaths := ae_paths hPm hPae
  have hEc : 0 ≤ E / (e * c₀) := by positivity
  refine ⟨max a₃ (a' + T + E / (e * c₀)), ha₃.trans (le_max_left _ _), ?_⟩
  intro t ht
  have ht1 : a₃ ≤ t := (le_max_left _ _).trans ht
  have ht2 : a' + T + E / (e * c₀) ≤ t := (le_max_right _ _).trans ht
  have hsmall : ∀ᵐ z : Phase ∂volume, ‖z.2‖ ≤ R → ang z.2 ^ p * |d (t, z)| ≤ (1 - η) * b + ε := by
    filter_upwards [h3 t ht1] with z hz hzR
    have g1 : ang z.2 ^ p ≤ (1 + R) ^ p :=
      Real.rpow_le_rpow (ang_pos _).le ((core_ang_le _).trans (by linarith)) hp0
    calc _ ≤ (1 + R) ^ p * (ε / (1 + R) ^ p) := mul_le_mul g1 (hz hzR) (abs_nonneg _) (by positivity)
      _ = ε := by field_simp
      _ ≤ _ := by linarith [mul_nonneg hη1 hb0]
  have hset : MeasurableSet {z : Phase | R ≤ ‖z.2‖ → ang z.2 ^ p * |d (t, z)| ≤ (1 - η) * b + ε} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_le measurable_const (show Measurable fun z : Phase => ‖z.2‖ by fun_prop)).compl.union
      (measurableSet_le (((core_ang_meas.comp measurable_snd).pow_const p).mul
        ((core_meas_abs hD.d_meas).comp (measurable_const.prodMk measurable_id))) measurable_const)
  have hlarge : ∀ᵐ z : Phase ∂volume, R ≤ ‖z.2‖ → ang z.2 ^ p * |d (t, z)| ≤ (1 - η) * b + ε := by
    apply ae_of_path (t₀ := t₀) (t := t) hset
    have hstart := (linePath_mp t₀ (t - T)).quasiMeasurePreserving.ae (hD.d_bound (t - T))
    filter_upwards [hpaths, hstart, hD.mild] with z hz1 hz3 hz4
    intro hzR
    have hzR' : R ≤ ‖z.2‖ := hzR
    have hat : t - T ≤ t := by linarith
    have hta' : a' ≤ t - T := by linarith
    have hta : t₀ ≤ t - T := ha'.trans hta'
    obtain ⟨hw1, hw2⟩ := mild_window (y := fun s => d (s, linePath t₀ s z)) (D := fun s => J (s, linePath t₀ s z))
      (y₀ := d (t₀, z)) hta hat hz4
    have hap : 0 < ang z.2 ^ (-p) := Real.rpow_pos_of_pos (ang_pos _) _
    have hstart' : |d (t - T, linePath t₀ (t - T) z)| ≤ A * ang z.2 ^ (-p) :=
      core_weight_unwrap (q := p) (v := z.2) hz3
    have hfinal := damped_path (y := fun s => d (s, linePath t₀ s z)) (D := fun s => J (s, linePath t₀ s z))
      (r := fun s => nu (S s (linePath t₀ s z).1).gas z.2) (c := c₀) (A := A * ang z.2 ^ (-p))
      (β := ang z.2 ^ (-p) * ((1 - η) * b + 2 * e)) (H := fun _ => 0) hat hc₀ (by positivity) (by positivity)
      hstart' hw1 hw2 (continuous_const.intervalIntegrable _ _)
      (by
        filter_upwards [ae_restrict_of_ae hz1, ae_restrict_mem measurableSet_Ioc] with s hs hsI
        have hs1 : a' ≤ s := hta'.trans hsI.1.le
        have hs0 : t₀ ≤ s := ha'.trans hs1
        have hspos : 0 < s := ht₀.trans_le hs0
        have hr : c₀ ≤ nu (S s (linePath t₀ s z).1).gas z.2 := by
          refine le_trans ?_ (hnu _ (hD.box s _) z.2).2
          exact le_mul_of_one_le_right hc₀.le (one_le_ang _)
        refine ⟨hr, le_rfl, ?_⟩
        have g1 := hs hs0 hs1 hzR'
        have g2 : E / s ≤ e * c₀ := by
          rw [div_le_iff₀ hspos]
          have g3 : E / (e * c₀) ≤ s := by linarith [hsI.1]
          have g4 := (div_le_iff₀ (by positivity)).1 g3
          linarith
        have g5 : E / s ≤ e * nu (S s (linePath t₀ s z).1).gas z.2 :=
          g2.trans (mul_le_mul_of_nonneg_left hr he.le)
        rw [add_zero]
        change |J (s, linePath t₀ s z) + nu (S s (linePath t₀ s z).1).gas z.2 * d (s, linePath t₀ s z)| ≤ _
        refine g1.trans ?_
        change nu (S s (linePath t₀ s z).1).gas z.2 * (ang z.2 ^ (-p) * ((1 - η) * b + e)) +
          E / s * ang z.2 ^ (-p) ≤ _
        have g6 := mul_le_mul_of_nonneg_right g5 hap.le
        linarith)
    have g1 : t - (t - T) = T := by ring
    rw [g1, intervalIntegral.integral_zero, add_zero] at hfinal
    have g2 : |d (t, linePath t₀ t z)| ≤ ang z.2 ^ (-p) * ((1 - η) * b + 3 * e) := by
      refine hfinal.trans ?_
      have g3 := mul_le_mul_of_nonneg_right hexp hap.le
      linarith
    have g4 : ang z.2 ^ p * ang z.2 ^ (-p) = 1 := by
      rw [← Real.rpow_add (ang_pos _)]; simp
    change ang z.2 ^ p * |d (t, linePath t₀ t z)| ≤ _
    calc _ ≤ ang z.2 ^ p * (ang z.2 ^ (-p) * ((1 - η) * b + 3 * e)) :=
          mul_le_mul_of_nonneg_left g2 (Real.rpow_nonneg (ang_pos _).le _)
      _ = (1 - η) * b + 3 * e := by rw [← mul_assoc, g4, one_mul]
      _ ≤ _ := by unfold e; linarith
  filter_upwards [hsmall, hlarge] with z hz1 hz2
  rcases le_total ‖z.2‖ R with h | h
  · exact hz1 h
  · exact hz2 h

/-- The weighted difference tends to zero. -/
theorem decay_all (H : CitedInputs) {p t₀ m B A K E : ℝ} {S : ℝ → ℝ → State} {f d J : ℝ × Phase → ℝ} (hp : 6 < p)
    (hm : 0 < m) (hB : 1 ≤ B) (hA : 0 ≤ A) (hK : 0 ≤ K) (hE : 0 ≤ E) (ht₀ : 0 < t₀)
    (hD : LineData p t₀ m B A K E S f d J) {ε : ℝ} (hε : 0 < ε) : DecayTo p t₀ d ε := by
  obtain ⟨η, hη, hstep⟩ := decay_step H hp hm hB hA hK hE ht₀ hD
  by_contra hcon
  have hmono : ∀ b b', b ≤ b' → DecayTo p t₀ d b → DecayTo p t₀ d b' := by
    rintro b b' hbb ⟨a, ha, h⟩
    refine ⟨a, ha, fun t ht => ?_⟩
    filter_upwards [h t ht] with z hz using hz.trans hbb
  let G : Set ℝ := {b | 0 ≤ b ∧ b ≤ A ∧ DecayTo p t₀ d b}
  have hGA : A ∈ G := ⟨hA, le_rfl, t₀, le_rfl, fun t _ => hD.d_bound t⟩
  have hGbdd : BddBelow G := ⟨0, fun b hb => hb.1⟩
  have hGε : ∀ b ∈ G, ε ≤ b := by
    intro b hb
    by_contra! hlt
    exact hcon (hmono b ε hlt.le hb.2.2)
  let β := sInf G
  have hβ : ε ≤ β := le_csInf ⟨A, hGA⟩ hGε
  have hβ0 : 0 < β := hε.trans_le hβ
  have hη0 := hη.1
  have hη1 := hη.2
  obtain ⟨b, hbG, hb⟩ := exists_lt_of_csInf_lt ⟨A, hGA⟩ (show sInf G < β + η * β / 4 by
    have : 0 < η * β / 4 := by positivity
    change β < _
    linarith)
  have h1 := hstep (η * β / 2) (by positivity) b hbG.1 hbG.2.1 hbG.2.2
  have h2 : (1 - η) * b + η * β / 2 < β := by
    have h3 : (1 - η) * b < (1 - η) * (β + η * β / 4) := mul_lt_mul_of_pos_left hb (by linarith)
    have h4 : (1 - η) * (β + η * β / 4) + η * β / 2 = β - (η * β / 4 + η * (η * β) / 4) := by ring
    have h5 : 0 < η * β / 4 + η * (η * β) / 4 := by positivity
    linarith
  have hbβ : β ≤ b := csInf_le hGbdd hbG
  have h6 : (1 - η) * b + η * β / 2 ∈ G := by
    refine ⟨?_, ?_, h1⟩
    · have : 0 ≤ (1 - η) * b := mul_nonneg (by linarith) hbG.1
      positivity
    · linarith [hbG.2.1]
  exact absurd (csInf_le hGbdd h6) (not_le.2 h2)

end GasFollowsEuler.ConvergeAux
