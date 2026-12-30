-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import Mathlib

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The datum of the smooth wave. -/
noncomputable def burgersDatum (wm wp ε y : ℝ) : ℝ := (wm + wp) / 2 + (wp - wm) / Real.pi * Real.arctan (ε * y)

private structure BurgersData (d : ℝ → ℝ) (wm wp ε a : ℝ) : Prop where
  ha : 0 ≤ a
  he : 0 < ε
  smooth : ContDiff ℝ 3 d
  bounds : ∀ x, wm ≤ d x ∧ d x ≤ wp
  slope : ∀ x, HasDerivAt d (a / (1 + (ε * x) ^ 2)) x

private lemma burgers_contDiff_three {f : ℝ → ℝ} :
    ContDiff ℝ 3 f ↔ Differentiable ℝ f ∧ ContDiff ℝ 2 (deriv f) := by
  change ContDiff ℝ (2 + 1) f ↔ _
  rw [contDiff_succ_iff_deriv]
  <;> simp [show (2 : WithTop (WithTop ℕ)) ≠ ⊤ by decide]

private lemma burgers_data {wm wp ε : ℝ} (hw : wm ≤ wp) (he : 0 < ε) :
    BurgersData (burgersDatum wm wp ε) wm wp ε ((wp - wm) / Real.pi * ε) := by
  have hb : 0 ≤ (wp - wm) / Real.pi :=
    div_nonneg (sub_nonneg.mpr hw) Real.pi_pos.le
  have hs : ∀ x, HasDerivAt (burgersDatum wm wp ε)
      ((wp - wm) / Real.pi * ε / (1 + (ε * x) ^ 2)) x := by
    intro x
    have hx : HasDerivAt (fun y : ℝ => ε * y) ε x := by
      simpa using (hasDerivAt_id' x).const_mul ε
    have hd := (((Real.hasDerivAt_arctan (ε * x)).comp x hx).const_mul
      ((wp - wm) / Real.pi)).const_add ((wm + wp) / 2)
    unfold burgersDatum
    convert hd using 1 <;> first | rfl | ring
  refine ⟨mul_nonneg hb he.le, he, ?_, ?_, hs⟩
  · apply burgers_contDiff_three.mpr
    refine ⟨fun x => (hs x).differentiableAt, ?_⟩
    have hd : deriv (burgersDatum wm wp ε) =
        fun x => (wp - wm) / Real.pi * ε / (1 + (ε * x) ^ 2) :=
      funext fun x => (hs x).deriv
    rw [hd]
    have hc : ContDiff ℝ 2 (fun x : ℝ => 1 + (ε * x) ^ 2) := by fun_prop
    exact contDiff_const.div hc (fun x => by positivity)
  · intro x
    have hp : (wp - wm) / Real.pi * (Real.pi / 2) = (wp - wm) / 2 := by
      field_simp [Real.pi_ne_zero]
    have hl := mul_le_mul_of_nonneg_left
      (Real.neg_pi_div_two_lt_arctan (ε * x)).le hb
    have hu := mul_le_mul_of_nonneg_left
      (Real.arctan_lt_pi_div_two (ε * x)).le hb
    unfold burgersDatum
    constructor <;> linarith

private noncomputable def burgersShift (d : ℝ → ℝ) (t x : ℝ) : ℝ :=
  x + t * d x

private noncomputable def burgersFoot (d : ℝ → ℝ) (t : ℝ) : ℝ → ℝ :=
  Function.invFun (burgersShift d t)

private noncomputable def burgersSol (d : ℝ → ℝ) (t y : ℝ) : ℝ :=
  d (burgersFoot d t y)

private noncomputable def burgersMap (d : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, burgersShift d p.1 p.2)

private noncomputable def burgersInv (d : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, burgersFoot d p.1 p.2)

variable {d : ℝ → ℝ} {wm wp ε a t : ℝ}

private lemma burgers_den_pos (ht : 0 < 1 + t * a) (u : ℝ) :
    0 < 1 + u ^ 2 + t * a := by
  linarith [sq_nonneg u]

private lemma burgers_jac_pos (ht : 0 < 1 + t * a) (u : ℝ) :
    0 < 1 + t * (a / (1 + u ^ 2)) := by
  have hu : 0 < 1 + u ^ 2 := by positivity
  have heq : 1 + t * (a / (1 + u ^ 2)) =
      (1 + u ^ 2 + t * a) / (1 + u ^ 2) := by
    field_simp [hu.ne']
    <;> ring
  rw [heq]
  exact div_pos (burgers_den_pos ht u) hu

private lemma burgers_shift_deriv (h : BurgersData d wm wp ε a) (t x : ℝ) :
    HasDerivAt (burgersShift d t) (1 + t * (a / (1 + (ε * x) ^ 2))) x := by
  exact (hasDerivAt_id' x).add ((h.slope x).const_mul t)

private lemma burgers_shift_strict (h : BurgersData d wm wp ε a)
    (ht : 0 < 1 + t * a) : StrictMono (burgersShift d t) := by
  apply strictMono_of_deriv_pos
  intro x
  rw [(burgers_shift_deriv h t x).deriv]
  exact burgers_jac_pos ht _

private lemma burgers_shift_surj (h : BurgersData d wm wp ε a) (t : ℝ) :
    Function.Surjective (burgersShift d t) := by
  intro y
  let K := |wm| + |wp|
  have hK : 0 ≤ K := by unfold K; positivity
  have hd : ∀ x, |d x| ≤ K := by
    intro x
    obtain ⟨hl, hu⟩ := h.bounds x
    unfold K
    rw [abs_le]
    constructor <;> linarith [le_abs_self wp, neg_le_abs wm, abs_nonneg wm, abs_nonneg wp]
  have hb : ∀ x, |t * d x| ≤ |t| * K := by
    intro x
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd x) (abs_nonneg t)
  let L := y - |t| * K
  let R := y + |t| * K
  have hLR : L ≤ R := by
    unfold L R
    linarith [mul_nonneg (abs_nonneg t) hK]
  have hl : burgersShift d t L ≤ y := by
    unfold burgersShift
    have hh := (abs_le.mp (hb L)).2
    unfold L at *
    linarith
  have hr : y ≤ burgersShift d t R := by
    unfold burgersShift
    have hh := (abs_le.mp (hb R)).1
    unfold R at *
    linarith
  have hc : Continuous (burgersShift d t) := by
    have hd' := h.smooth.continuous
    unfold burgersShift
    fun_prop
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hLR hc.continuousOn
    (show y ∈ Icc (burgersShift d t L) (burgersShift d t R) from ⟨hl, hr⟩)
  exact ⟨x, hx⟩

private lemma burgers_shift_foot (h : BurgersData d wm wp ε a) (t y : ℝ) :
    burgersShift d t (burgersFoot d t y) = y := by
  exact Function.rightInverse_invFun (burgers_shift_surj h t) y

private lemma burgers_foot_shift (h : BurgersData d wm wp ε a)
    (ht : 0 < 1 + t * a) (x : ℝ) :
    burgersFoot d t (burgersShift d t x) = x := by
  exact Function.leftInverse_invFun (burgers_shift_strict h ht).injective x

private noncomputable def burgersShear (u v : ℝ) (hv : v ≠ 0) :
    (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) where
  toFun := fun p => (p.1, p.1 * u + v * p.2)
  invFun := fun p => (p.1, (p.2 - p.1 * u) / v)
  left_inv := by
    intro p
    apply Prod.ext
    · rfl
    · change (p.1 * u + v * p.2 - p.1 * u) / v = p.2
      field_simp
      <;> ring
  right_inv := by
    intro p
    apply Prod.ext
    · rfl
    · change p.1 * u + v * ((p.2 - p.1 * u) / v) = p.2
      field_simp
      <;> ring
  map_add' := by
    intro p q
    apply Prod.ext <;> simp <;> ring
  map_smul' := by
    intro c p
    apply Prod.ext <;> simp [smul_eq_mul] <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma burgers_map_deriv (h : BurgersData d wm wp ε a)
    (ht : 0 < 1 + t * a) (x : ℝ) :
    HasFDerivAt (burgersMap d)
      (burgersShear (d x) (1 + t * (a / (1 + (ε * x) ^ 2)))
        (burgers_jac_pos ht (ε * x)).ne' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (t, x) := by
  have h₁ : HasFDerivAt (fun p : ℝ × ℝ => p.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (t, x) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have h₂ : HasFDerivAt (fun p : ℝ × ℝ => p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hd := (h.slope x).hasFDerivAt.comp (t, x) h₂
  have hf := h₁.prodMk (h₂.add (h₁.mul hd))
  unfold burgersMap burgersShift
  convert hf using 1 <;> try rfl
  apply ContinuousLinearMap.ext
  intro p
  apply Prod.ext
  · rfl
  · change p.1 * d x + (1 + t * (a / (1 + (ε * x) ^ 2))) * p.2 =
      p.2 + (t * (p.2 * (a / (1 + (ε * x) ^ 2))) + d x * p.1)
    ring

private lemma burgers_inverse_smooth_aux
    {f g : ℝ × ℝ → ℝ × ℝ} {p : ℝ × ℝ}
    {A : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ)}
    (hf : ContDiffAt ℝ 3 f p)
    (hf' : HasFDerivAt f (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) p)
    (hu : ∀ᶠ q in 𝓝 (f p), ∀ r, f r = q → g q = r) :
    ContDiffAt ℝ 3 g (f p) := by
  have hs := hf.hasStrictFDerivAt' hf' (by norm_num)
  have hi := hf.to_localInverse hf' (by norm_num)
  apply hi.congr_of_eventuallyEq
  filter_upwards [hu, hs.eventually_right_inverse] with q hq heq
  exact hq _ heq

private lemma burgers_inv_smooth (h : BurgersData d wm wp ε a)
    (ht : 0 < 1 + t * a) (y : ℝ) :
    ContDiffAt ℝ 3 (burgersInv d) (t, y) := by
  let x := burgersFoot d t y
  have heq : burgersMap d (t, x) = (t, y) := by
    exact Prod.ext rfl (burgers_shift_foot h t y)
  have hf : ContDiff ℝ 3 (burgersMap d) := by
    have hd := h.smooth
    unfold burgersMap burgersShift
    fun_prop
  have hu : ∀ᶠ q in 𝓝 (t, y), ∀ r, burgersMap d r = q → burgersInv d q = r := by
    have hc : Continuous (fun q : ℝ × ℝ => 1 + q.1 * a) := by fun_prop
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds ht)] with q hq
    intro r hr
    subst q
    exact Prod.ext rfl (burgers_foot_shift h hq r.2)
  rw [← heq] at hu ⊢
  exact burgers_inverse_smooth_aux hf.contDiffAt (burgers_map_deriv h ht x) hu

private lemma burgers_foot_smooth (h : BurgersData d wm wp ε a)
    (ht : 0 < 1 + t * a) (y : ℝ) :
    ContDiffAt ℝ 3 (Function.uncurry (burgersFoot d)) (t, y) := by
  exact contDiffAt_snd.comp (t, y) (burgers_inv_smooth h ht y)

private lemma burgers_sol_smooth (h : BurgersData d wm wp ε a)
    (ht : 0 < 1 + t * a) (y : ℝ) :
    ContDiffAt ℝ 3 (Function.uncurry (burgersSol d)) (t, y) := by
  exact h.smooth.contDiffAt.comp (t, y) (burgers_foot_smooth h ht y)

private lemma burgers_slice_smooth (h : BurgersData d wm wp ε a)
    (ht : 0 < 1 + t * a) :
    ContDiff ℝ 3 (burgersSol d t) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  exact (burgers_sol_smooth h ht y).comp y
    (show ContDiffAt ℝ 3 (fun x : ℝ => (t, x)) y by fun_prop)

set_option maxHeartbeats 800000 in
private lemma burgers_foot_along (h : BurgersData d wm wp ε a)
    {T Y : ℝ → ℝ} {T' Y' s : ℝ}
    (hT : HasDerivAt T T' s) (hY : HasDerivAt Y Y' s)
    (ht : 0 < 1 + T s * a) :
    HasDerivAt (fun r => burgersFoot d (T r) (Y r))
      ((Y' - T' * d (burgersFoot d (T s) (Y s))) *
        ((1 + (ε * burgersFoot d (T s) (Y s)) ^ 2) /
          (1 + (ε * burgersFoot d (T s) (Y s)) ^ 2 + T s * a))) s := by
  let Z := fun r => burgersFoot d (T r) (Y r)
  let A := 1 + (ε * Z s) ^ 2
  have hA : 0 < A := by unfold A; positivity
  have hD : 0 < A + T s * a := burgers_den_pos ht _
  have hz : DifferentiableAt ℝ Z s := by
    exact ((burgers_foot_smooth h ht (Y s)).differentiableAt
      (by norm_num)).comp s (hT.differentiableAt.prodMk hY.differentiableAt)
  have he : (fun r => Z r + T r * d (Z r)) = Y := by
    funext r
    exact burgers_shift_foot h (T r) (Y r)
  have hy : HasDerivAt (fun r => Z r + T r * d (Z r)) Y' s := by
    rw [he]
    exact hY
  have heq : deriv Z s + (T' * d (Z s) + T s * (a / A * deriv Z s)) = Y' :=
    (hz.hasDerivAt.add (hT.mul ((h.slope (Z s)).comp s hz.hasDerivAt))).unique hy
  have hval : deriv Z s = (Y' - T' * d (Z s)) * (A / (A + T s * a)) := by
    rw [← mul_div_assoc, eq_div_iff hD.ne']
    field_simp [hA.ne'] at heq
    linarith only [heq]
  rw [← show deriv Z s = (Y' - T' * d (burgersFoot d (T s) (Y s))) *
      ((1 + (ε * burgersFoot d (T s) (Y s)) ^ 2) /
      (1 + (ε * burgersFoot d (T s) (Y s)) ^ 2 + T s * a)) from hval]
  exact hz.hasDerivAt

private lemma burgers_foot_y (h : BurgersData d wm wp ε a)
    (ht : 0 < 1 + t * a) (y : ℝ) :
    HasDerivAt (burgersFoot d t)
      ((1 + (ε * burgersFoot d t y) ^ 2) /
        (1 + (ε * burgersFoot d t y) ^ 2 + t * a)) y := by
  simpa only [zero_mul, sub_zero, one_mul] using
    burgers_foot_along h (hasDerivAt_const y t) (hasDerivAt_id' y) ht

private lemma burgers_sol_y (h : BurgersData d wm wp ε a)
    (ht : 0 < 1 + t * a) (y : ℝ) :
    HasDerivAt (burgersSol d t)
      (a / (1 + (ε * burgersFoot d t y) ^ 2 + t * a)) y := by
  have hA : 0 < 1 + (ε * burgersFoot d t y) ^ 2 := by positivity
  have hd := (h.slope (burgersFoot d t y)).comp y (burgers_foot_y h ht y)
  rw [← mul_div_assoc, div_mul_cancel₀ _ hA.ne'] at hd
  exact hd

private lemma burgers_pde (h : BurgersData d wm wp ε a)
    (ht : 0 < 1 + t * a) (y : ℝ) :
    deriv (fun s => burgersSol d s y) t +
      burgersSol d t y * deriv (burgersSol d t) y = 0 := by
  have hz := burgers_foot_along h (hasDerivAt_id' t) (hasDerivAt_const t y) ht
  have hd := (h.slope (burgersFoot d t y)).comp t hz
  have hA : 0 < 1 + (ε * burgersFoot d t y) ^ 2 := by positivity
  have hD := burgers_den_pos ht (ε * burgersFoot d t y)
  rw [(burgers_sol_y h ht y).deriv]
  change deriv (d ∘ fun s => burgersFoot d s y) t + _ = 0
  rw [hd.deriv]
  unfold burgersSol
  field_simp [hA.ne', hD.ne']
  <;> ring

set_option maxHeartbeats 600000 in
private lemma burgers_sol_yy (h : BurgersData d wm wp ε a)
    (ht : 0 < 1 + t * a) (y : ℝ) :
    HasDerivAt (deriv (burgersSol d t))
      (-(2 * ε * (ε * burgersFoot d t y) * a *
        (1 + (ε * burgersFoot d t y) ^ 2)) /
        (1 + (ε * burgersFoot d t y) ^ 2 + t * a) ^ 3) y := by
  have heq : deriv (burgersSol d t) =
      fun x => a / (1 + (ε * burgersFoot d t x) ^ 2 + t * a) :=
    funext fun x => (burgers_sol_y h ht x).deriv
  rw [heq]
  have hz := burgers_foot_y h ht y
  have hD := burgers_den_pos ht (ε * burgersFoot d t y)
  have hd := ((((hz.const_mul ε).pow 2).const_add 1).add_const (t * a))
  have hh := (hasDerivAt_const y a).div hd hD.ne'
  simp only [Pi.pow_apply] at hh
  convert hh using 1 <;> try rfl
  field_simp [hD.ne']
  <;> ring

private lemma burgers_time_pos (ha : 0 ≤ a) (ht : 0 ≤ t) :
    0 < 1 + t * a := by
  positivity

private lemma burgers_slope_bounds (h : BurgersData d wm wp ε a)
    (ht : 0 ≤ t) (y : ℝ) :
    0 ≤ deriv (burgersSol d t) y ∧
      deriv (burgersSol d t) y ≤ a / (1 + t * a) := by
  have hp := burgers_time_pos h.ha ht
  rw [(burgers_sol_y h hp y).deriv]
  constructor
  · exact div_nonneg h.ha (burgers_den_pos hp _).le
  · exact div_le_div_of_nonneg_left h.ha hp
      (by linarith [sq_nonneg (ε * burgersFoot d t y)])

private lemma burgers_slope_decay (h : BurgersData d wm wp ε a)
    (ht : 0 < t) (y : ℝ) :
    deriv (burgersSol d t) y ≤ 1 / t := by
  refine (burgers_slope_bounds h ht.le y).2.trans ?_
  rw [div_le_div_iff₀ (burgers_time_pos h.ha ht.le) ht]
  nlinarith

set_option maxHeartbeats 800000 in
private lemma burgers_curvature_algebra (ha : 0 ≤ a) (he : 0 < ε)
    (ht : 0 ≤ t) (u : ℝ) :
    |-(2 * ε * u * a * (1 + u ^ 2)) / (1 + u ^ 2 + t * a) ^ 3| ≤
        ε * (a / (1 + u ^ 2 + t * a)) ∧
    |-(2 * ε * u * a * (1 + u ^ 2)) / (1 + u ^ 2 + t * a) ^ 3| ≤
        2 * ε * a * (1 + t * a) ^ (-(1 / 2 : ℝ) - 1) := by
  let A := 1 + u ^ 2
  let D := 1 + u ^ 2 + t * a
  have hA : 0 < A := by unfold A; positivity
  have hH := burgers_time_pos ha ht
  have hD : 0 < D := burgers_den_pos hH u
  have hAD : A ≤ D := by
    unfold A D
    linarith [mul_nonneg ht ha]
  have hHD : 1 + t * a ≤ D := by
    unfold D
    linarith [sq_nonneg u]
  have hu : 2 * |u| ≤ A := by
    unfold A
    nlinarith [sq_nonneg (|u| - 1), sq_abs u]
  have hs : |u| ≤ D ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    apply (Real.le_sqrt (abs_nonneg u) hD.le).mpr
    rw [sq_abs]
    unfold D
    linarith [mul_nonneg ht ha]
  change |-(2 * ε * u * a * A) / D ^ 3| ≤ ε * (a / D) ∧
    |-(2 * ε * u * a * A) / D ^ 3| ≤
      2 * ε * a * (1 + t * a) ^ (-(1 / 2 : ℝ) - 1)
  rw [abs_div, abs_neg, abs_of_pos (pow_pos hD 3),
    abs_mul, abs_mul, abs_mul, abs_of_pos (show 0 < 2 * ε by positivity),
    abs_of_nonneg ha, abs_of_pos hA]
  constructor
  · calc
      2 * ε * |u| * a * A / D ^ 3 =
          ε * (2 * |u|) * a * A / D ^ 3 := by ring
      _ ≤ ε * D * a * D / D ^ 3 := by
        have huD := hu.trans hAD
        gcongr
      _ = ε * (a / D) := by
        field_simp [hD.ne']
        <;> ring
  · calc
      2 * ε * |u| * a * A / D ^ 3 ≤
          2 * ε * D ^ (1 / 2 : ℝ) * a * D / D ^ 3 := by
        gcongr
      _ = 2 * ε * a * D ^ (-(1 / 2 : ℝ) - 1) := by
        rw [div_eq_iff (pow_pos hD 3).ne']
        have hid : D ^ (-(1 / 2 : ℝ) - 1) * D ^ 3 =
            D ^ (1 / 2 : ℝ) * D := by
          rw [← Real.rpow_natCast, ← Real.rpow_add hD,
            show -(1 / 2 : ℝ) - 1 + (↑(3 : ℕ) : ℝ) = 1 / 2 + 1 by norm_num,
            Real.rpow_add hD, Real.rpow_one]
        rw [mul_assoc (2 * ε * a) _ (D ^ 3), hid]
        ring
      _ ≤ 2 * ε * a * (1 + t * a) ^ (-(1 / 2 : ℝ) - 1) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hH hHD (by norm_num)) (by positivity)

private lemma burgers_curvature_bounds (h : BurgersData d wm wp ε a)
    (ht : 0 ≤ t) (y : ℝ) :
    |deriv (deriv (burgersSol d t)) y| ≤ ε * deriv (burgersSol d t) y ∧
    |deriv (deriv (burgersSol d t)) y| ≤
      2 * ε * a * (1 + t * a) ^ (-(1 / 2 : ℝ) - 1) := by
  have hp := burgers_time_pos h.ha ht
  rw [(burgers_sol_yy h hp y).deriv, (burgers_sol_y h hp y).deriv]
  exact burgers_curvature_algebra h.ha h.he ht _

private lemma burgers_curvature_sign (h : BurgersData d wm wp ε a)
    (ht : 0 ≤ t) (y : ℝ) :
    (y ≤ burgersShift d t 0 → 0 ≤ deriv (deriv (burgersSol d t)) y) ∧
    (burgersShift d t 0 ≤ y → deriv (deriv (burgersSol d t)) y ≤ 0) := by
  have hp := burgers_time_pos h.ha ht
  have hm := burgers_shift_strict h hp
  have hD := burgers_den_pos hp (ε * burgersFoot d t y)
  have ha := h.ha
  have he := h.he
  rw [(burgers_sol_yy h hp y).deriv]
  constructor
  · intro hy
    have hx : burgersFoot d t y ≤ 0 := by
      rw [← hm.le_iff_le, burgers_shift_foot h]
      exact hy
    apply div_nonneg _ (pow_nonneg hD.le 3)
    apply neg_nonneg.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (mul_nonpos_of_nonneg_of_nonpos he.le hx)) ha) (by positivity)
  · intro hy
    have hx : 0 ≤ burgersFoot d t y := by
      rw [← hm.le_iff_le, burgers_shift_foot h]
      exact hy
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
      (pow_nonneg hD.le 3)

set_option maxHeartbeats 800000 in
private lemma burgers_primitive_bound
    {s : Set ℝ} (hs : MeasurableSet s)
    {f F : ℝ → ℝ} {K : ℝ}
    (hm : Measurable f) (hc : ContinuousOn f s)
    (hn : ∀ x ∈ s, 0 ≤ f x)
    (hd : ∀ x ∈ s, HasDerivAt F (f x) x)
    (A B : ℕ → ℝ)
    (hab : ∀ n, A n ≤ B n)
    (hmono : Monotone (fun n => Icc (A n) (B n)))
    (hsub : ∀ n, Icc (A n) (B n) ⊆ s)
    (hcover : ∀ x ∈ s, ∃ n, x ∈ Icc (A n) (B n))
    (hbound : ∀ n, F (B n) - F (A n) ≤ K) :
    (∫⁻ x in s, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal K := by
  let g := fun n : ℕ =>
    (Icc (A n) (B n)).indicator (fun x => ENNReal.ofReal (f x))
  have gm : ∀ n, Measurable (g n) :=
    fun n => hm.ennreal_ofReal.indicator measurableSet_Icc
  have gmono : Monotone g := by
    intro i j hij x
    by_cases hx : x ∈ Icc (A i) (B i)
    · have hy := hmono hij hx
      simp [g, hx, hy]
    · simp [g, hx]
  rw [← lintegral_indicator hs]
  calc
    _ ≤ ∫⁻ x, ⨆ n, g n x := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ s
      · obtain ⟨n, hn'⟩ := hcover x hx
        rw [indicator_of_mem hx]
        exact le_iSup_of_le n (by simp [g, hn'])
      · simp [hx]
    _ = ⨆ n, ∫⁻ x, g n x := lintegral_iSup gm gmono
    _ ≤ ENNReal.ofReal K := by
      apply iSup_le
      intro n
      have hc' := hc.mono (hsub n)
      have hi : IntegrableOn f (Icc (A n) (B n)) volume :=
        hc'.integrableOn_Icc
      have hn' : 0 ≤ᵐ[volume.restrict (Icc (A n) (B n))] f := by
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hn x (hsub n hx)
      have hint : IntervalIntegrable f volume (A n) (B n) := by
        apply ContinuousOn.intervalIntegrable
        rw [uIcc_of_le (hab n)]
        exact hc'
      have hder : ∀ x ∈ uIcc (A n) (B n), HasDerivAt F (f x) x := by
        rw [uIcc_of_le (hab n)]
        exact fun x hx => hd x (hsub n hx)
      unfold g
      rw [lintegral_indicator measurableSet_Icc,
        ← ofReal_integral_eq_lintegral_ofReal hi hn',
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (hab n),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint]
      exact ENNReal.ofReal_le_ofReal (hbound n)

private lemma burgers_slope_mass (h : BurgersData d wm wp ε a)
    (ht : 0 ≤ t) :
    (∫⁻ y, ENNReal.ofReal (deriv (burgersSol d t) y)) ≤
      ENNReal.ofReal (wp - wm) := by
  have hp := burgers_time_pos h.ha ht
  have hc : Continuous (deriv (burgersSol d t)) :=
    (burgers_slice_smooth h hp).continuous_deriv (by norm_num)
  rw [← setLIntegral_univ]
  refine burgers_primitive_bound MeasurableSet.univ hc.measurable hc.continuousOn
    (fun y _ => (burgers_slope_bounds h ht y).1)
    (F := burgersSol d t)
    (fun y _ => (burgers_sol_y h hp y).differentiableAt.hasDerivAt)
    (fun n => -(n : ℝ)) (fun n => (n : ℝ)) ?_ ?_ ?_ ?_ ?_
  · intro n
    have hn : 0 ≤ (n : ℝ) := by positivity
    linarith
  · intro i j hij
    apply Icc_subset_Icc
    · exact neg_le_neg (by exact_mod_cast hij)
    · exact_mod_cast hij
  · intro n
    exact subset_univ _
  · intro x _
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    exact ⟨n, by
      simp only [mem_Icc]
      constructor <;> linarith [le_abs_self x, neg_le_abs x]⟩
  · intro n
    exact sub_le_sub (h.bounds (burgersFoot d t n)).2
      (h.bounds (burgersFoot d t (-(n : ℝ)))).1

set_option maxHeartbeats 800000 in
private lemma burgers_two_sided_variation
    {P Q : ℝ → ℝ} {c K : ℝ}
    (hc : Continuous Q)
    (hd : ∀ x, HasDerivAt P (Q x) x)
    (hb : ∀ x, 0 ≤ P x ∧ P x ≤ K)
    (hl : ∀ x, x ≤ c → 0 ≤ Q x)
    (hr : ∀ x, c ≤ x → Q x ≤ 0) :
    (∫⁻ x, ENNReal.ofReal |Q x|) ≤ ENNReal.ofReal (2 * K) := by
  have hK := (hb c).1.trans (hb c).2
  have hleft : (∫⁻ x in Iic c, ENNReal.ofReal |Q x|) ≤ ENNReal.ofReal K := by
    refine burgers_primitive_bound measurableSet_Iic hc.abs.measurable
      hc.abs.continuousOn (fun x _ => abs_nonneg _)
      (F := P) ?_ (fun n => c - (n : ℝ)) (fun _ => c) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [abs_of_nonneg (hl x hx)]
      exact hd x
    · intro n
      simp
    · intro i j hij
      exact Icc_subset_Icc (sub_le_sub_left (by exact_mod_cast hij) c) le_rfl
    · intro n x hx
      exact hx.2
    · intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (c - x)
      exact ⟨n, by
        change x ≤ c at hx
        exact ⟨by linarith, hx⟩⟩
    · intro n
      exact (sub_le_self _ (hb _).1).trans (hb c).2
  have hright : (∫⁻ x in Ici c, ENNReal.ofReal |Q x|) ≤ ENNReal.ofReal K := by
    refine burgers_primitive_bound measurableSet_Ici hc.abs.measurable
      hc.abs.continuousOn (fun x _ => abs_nonneg _)
      (F := fun x => -P x) ?_ (fun _ => c) (fun n => c + (n : ℝ)) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [abs_of_nonpos (hr x hx)]
      exact (hd x).neg
    · intro n
      simp
    · intro i j hij
      exact Icc_subset_Icc le_rfl (add_le_add_right (by exact_mod_cast hij) c)
    · intro n x hx
      exact hx.1
    · intro x hx
      obtain ⟨n, hn⟩ := exists_nat_gt (x - c)
      exact ⟨n, hx, by linarith⟩
    · intro n
      linarith [(hb (c + (n : ℝ))).1, (hb c).2]
  have hu : Iic c ∪ Ici c = univ := by
    ext x
    simp [le_total]
  calc
    _ = ∫⁻ x in Iic c ∪ Ici c, ENNReal.ofReal |Q x| := by
      rw [hu, Measure.restrict_univ]
    _ ≤ (∫⁻ x in Iic c, ENNReal.ofReal |Q x|) +
        (∫⁻ x in Ici c, ENNReal.ofReal |Q x|) := by
      apply lintegral_union_le
    _ ≤ ENNReal.ofReal K + ENNReal.ofReal K := add_le_add hleft hright
    _ = ENNReal.ofReal (2 * K) := by
      rw [← ENNReal.ofReal_add hK hK, two_mul]

private lemma burgers_curvature_mass (h : BurgersData d wm wp ε a)
    (ht : 0 ≤ t) :
    (∫⁻ y, ENNReal.ofReal |deriv (deriv (burgersSol d t)) y|) ≤
      ENNReal.ofReal (2 * (a / (1 + t * a))) := by
  have hp := burgers_time_pos h.ha ht
  have hc₁ : ContDiff ℝ 2 (deriv (burgersSol d t)) :=
    (burgers_contDiff_three.mp (burgers_slice_smooth h hp)).2
  have hc₂ : Continuous (deriv (deriv (burgersSol d t))) :=
    hc₁.continuous_deriv (by norm_num)
  exact burgers_two_sided_variation (c := burgersShift d t 0)
    hc₂ (fun y => (burgers_sol_yy h hp y).differentiableAt.hasDerivAt)
    (burgers_slope_bounds h ht)
    (fun y => (burgers_curvature_sign h ht y).1)
    (fun y => (burgers_curvature_sign h ht y).2)

private lemma burgers_moment_bound {f : ℝ → ℝ} {M K l : ℝ}
    (hM : 0 ≤ M) (hl : 1 ≤ l)
    (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ M)
    (hi : (∫⁻ x, ENNReal.ofReal (f x)) ≤ ENNReal.ofReal K) :
    (∫⁻ x, ENNReal.ofReal (f x ^ l)) ≤
      ENNReal.ofReal (M ^ (l - 1) * K) := by
  have hp : 0 ≤ M ^ (l - 1) := Real.rpow_nonneg hM _
  rw [ENNReal.ofReal_mul hp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi
    (show 0 ≤ ENNReal.ofReal (M ^ (l - 1)) from bot_le))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro x
  change ENNReal.ofReal (f x ^ l) ≤ ENNReal.ofReal (M ^ (l - 1)) * ENNReal.ofReal (f x)
  rw [← ENNReal.ofReal_mul hp]
  apply ENNReal.ofReal_le_ofReal
  rcases (hn x).eq_or_lt with hx | hx
  · rw [← hx, Real.zero_rpow (by linarith : l ≠ 0), mul_zero]
  · calc
      f x ^ l = f x ^ (l - 1) * f x := by
        conv_lhs => rw [show l = l - 1 + 1 by ring]
        rw [Real.rpow_add hx, Real.rpow_one]
      _ ≤ M ^ (l - 1) * f x :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (hn x) (hb x) (by linarith)) (hn x)

private lemma burgers_first_moment (h : BurgersData d wm wp ε a)
    {B C l : ℝ} (hB : wp - wm ≤ B) (hC : B ≤ C)
    (hl : 1 ≤ l) (ht : 0 < t) :
    (∫⁻ y, ENNReal.ofReal (deriv (burgersSol d t) y ^ l)) ≤
      ENNReal.ofReal (C * t ^ (1 - l)) := by
  have hh := burgers_moment_bound (M := 1 / t) (by positivity) hl
    (fun y => (burgers_slope_bounds h ht.le y).1)
    (burgers_slope_decay h ht) (burgers_slope_mass h ht.le)
  refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
  have he : (1 / t) ^ (l - 1) = t ^ (1 - l) := by
    rw [one_div, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le]
    congr 1
    ring
  rw [he, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB.trans hC) (Real.rpow_nonneg ht.le _)

set_option maxHeartbeats 800000 in
private lemma burgers_interpolation_algebra {H l : ℝ}
    (ha : 0 ≤ a) (he : 0 < ε) (hH : 0 < H) (hl : 1 < l) :
    ((2 * ε * a * H ^ (-(1 / 2 : ℝ) - 1)) ^ (l - 1) *
      (2 * (a / H))) ^ (1 / l) =
    2 * ε ^ (1 - 1 / l) * a *
      H ^ (-((1 - 1 / l) / 2) - 1) := by
  have hl₀ : 0 < l := by linarith
  rcases ha.eq_or_lt with ha₀ | ha₀
  · subst a
    simp only [mul_zero, zero_mul, zero_div,
      Real.zero_rpow (show 1 / l ≠ 0 by positivity)]
  have ha₂ : 0 < 2 * a := by positivity
  let p : ℝ := -(1 / 2 : ℝ) - 1
  have hbase :
      (2 * ε * a * H ^ p) ^ (l - 1) * (2 * (a / H)) =
        (2 * a) ^ l * ε ^ (l - 1) * H ^ (p * (l - 1) + (-1)) := by
    have h1 : (2 * a) ^ l = (2 * a) ^ (l - 1) * (2 * a) := by
      conv_lhs => rw [show l = l - 1 + 1 by ring]
      rw [Real.rpow_add ha₂, Real.rpow_one]
    have h2 : H ^ (p * (l - 1) + (-1)) =
        H ^ (p * (l - 1)) * H⁻¹ := by
      rw [Real.rpow_add hH, Real.rpow_neg hH.le, Real.rpow_one]
    rw [show 2 * ε * a = 2 * a * ε by ring,
      Real.mul_rpow (show 0 ≤ 2 * a * ε by positivity)
        (Real.rpow_nonneg hH.le p),
      Real.mul_rpow ha₂.le he.le, ← Real.rpow_mul hH.le, h1, h2]
    ring
  change ((2 * ε * a * H ^ p) ^ (l - 1) * (2 * (a / H))) ^ (1 / l) = _
  rw [hbase, Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul ha₂.le, ← Real.rpow_mul he.le,
    ← Real.rpow_mul hH.le]
  have h1 : l * (1 / l) = 1 := by field_simp
  have h2 : (l - 1) * (1 / l) = 1 - 1 / l := by
    field_simp
    <;> ring
  have h3 : (p * (l - 1) + (-1)) * (1 / l) =
      -((1 - 1 / l) / 2) - 1 := by
    unfold p
    field_simp
    <;> ring
  rw [h1, h2, h3, Real.rpow_one]
  ring

private lemma burgers_curvature_moment (h : BurgersData d wm wp ε a)
    {l : ℝ} (hl : 1 < l) (ht : 0 ≤ t) :
    (∫⁻ y, ENNReal.ofReal (|deriv (deriv (burgersSol d t)) y| ^ l)) ^ (1 / l) ≤
      ENNReal.ofReal (2 * ε ^ (1 - 1 / l) * a *
        (1 + t * a) ^ (-((1 - 1 / l) / 2) - 1)) := by
  have ha := h.ha
  have he := h.he
  have hp := burgers_time_pos ha ht
  have hl₀ : 0 < l := by linarith
  have hm := burgers_moment_bound
    (M := 2 * ε * a * (1 + t * a) ^ (-(1 / 2 : ℝ) - 1))
    (by positivity) hl.le
    (fun y => abs_nonneg (deriv (deriv (burgersSol d t)) y))
    (fun y => (burgers_curvature_bounds h ht y).2)
    (burgers_curvature_mass h ht)
  have hq : 0 ≤ 1 / l := by positivity
  refine (ENNReal.rpow_le_rpow hm hq).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq,
    burgers_interpolation_algebra ha he hp hl]

set_option maxHeartbeats 800000 in
private lemma burgers_time_integral {r K : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hK : 0 ≤ K) :
    (∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal (K * a * (1 + t * a) ^ (-r - 1))) ≤
      ENNReal.ofReal (K / r) := by
  let f := fun t : ℝ => K * a * (1 + t * a) ^ (-r - 1)
  let F := fun t : ℝ => -(K / r) * (1 + t * a) ^ (-r)
  have hm : Measurable f := by
    unfold f
    fun_prop
  have hc : ContinuousOn f (Ici 0) := by
    intro t ht
    have hp := burgers_time_pos ha ht
    apply ContinuousAt.continuousWithinAt
    unfold f
    exact continuousAt_const.mul
      ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).rpow_const
        (Or.inl hp.ne'))
  have hn : ∀ t ∈ Ici (0 : ℝ), 0 ≤ f t := by
    intro t ht
    have hp := burgers_time_pos ha ht
    unfold f
    positivity
  have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (f t) t := by
    intro t ht
    have hp := burgers_time_pos ha ht
    have hx : HasDerivAt (fun x : ℝ => 1 + x * a) a t := by
      simpa using ((hasDerivAt_id' t).mul_const a).const_add 1
    have hh := (hx.rpow_const (p := -r) (Or.inl hp.ne')).const_mul (-(K / r))
    unfold F f
    convert hh using 1
    field_simp [hr.ne']
    <;> ring
  refine burgers_primitive_bound measurableSet_Ici hm hc hn hd
    (fun _ => 0) (fun n => (n : ℝ)) ?_ ?_ ?_ ?_ ?_
  · intro n
    positivity
  · intro i j hij
    exact Icc_subset_Icc le_rfl (by exact_mod_cast hij)
  · intro n x hx
    exact hx.1
  · intro x hx
    obtain ⟨n, hn'⟩ := exists_nat_gt x
    exact ⟨n, hx, hn'.le⟩
  · intro n
    have hF : F (n : ℝ) ≤ 0 := by
      unfold F
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (div_nonneg hK hr.le)) (by positivity)
    have h0 : F 0 = -(K / r) := by simp [F]
    rw [h0]
    linarith

private lemma burgers_time_moment (h : BurgersData d wm wp ε a)
    {l C : ℝ} (hl : 1 < l)
    (hC : 2 / ((1 - 1 / l) / 2) ≤ C) :
    (∫⁻ t in Ici (0 : ℝ),
      (∫⁻ y, ENNReal.ofReal (|deriv (deriv (burgersSol d t)) y| ^ l)) ^ (1 / l)) ≤
      ENNReal.ofReal (C * ε ^ (1 - 1 / l)) := by
  have hl₀ : 0 < l := by linarith
  have hq : 1 / l < 1 := by
    rw [div_lt_iff₀ hl₀]
    simpa using hl
  have hr : 0 < (1 - 1 / l) / 2 := by linarith
  have he := h.he
  have hi := burgers_time_integral h.ha hr
    (show 0 ≤ 2 * ε ^ (1 - 1 / l) by positivity)
  refine le_trans ?_ (hi.trans (ENNReal.ofReal_le_ofReal ?_))
  · apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    exact burgers_curvature_moment h hl ht
  · calc
      2 * ε ^ (1 - 1 / l) / ((1 - 1 / l) / 2) =
          (2 / ((1 - 1 / l) / 2)) * ε ^ (1 - 1 / l) := by ring
      _ ≤ C * ε ^ (1 - 1 / l) :=
        mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg he.le _)

private lemma burgers_time_sup (h : BurgersData d wm wp ε a)
    {C : ℝ} (hC : 4 ≤ C) :
    ∃ g : ℝ → ℝ, Measurable g ∧
      (∀ t ≥ 0, ∀ y, |deriv (deriv (burgersSol d t)) y| ≤ g t) ∧
      (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (g t)) ≤ ENNReal.ofReal (C * ε) := by
  have he := h.he
  refine ⟨fun t => 2 * ε * a * (1 + t * a) ^ (-(1 / 2 : ℝ) - 1),
    by fun_prop, fun t ht y => (burgers_curvature_bounds h ht y).2, ?_⟩
  refine (burgers_time_integral h.ha (show 0 < (1 / 2 : ℝ) by norm_num)
    (show 0 ≤ 2 * ε by positivity)).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    2 * ε / (1 / 2 : ℝ) = 4 * ε := by ring
    _ ≤ C * ε := mul_le_mul_of_nonneg_right hC he.le

private lemma burgers_extension (ha : 0 ≤ a) :
    ∃ δ > 0, ∀ t > -δ, 0 < 1 + t * a := by
  let δ := 1 / (1 + a)
  have hd : 0 < δ := by unfold δ; positivity
  have he : 1 + (-δ) * a = δ := by
    unfold δ
    have hp : 0 < 1 + a := by positivity
    field_simp [hp.ne']
    <;> ring
  refine ⟨δ, hd, ?_⟩
  intro t ht
  have hh := mul_le_mul_of_nonneg_right ht.le ha
  linarith

/-- **Lemma 2.1.** The solution of Burgers' equation with the datum of the smooth wave is smooth, nondecreasing, has values between
`w₋` and `w₊`, and its derivatives satisfy the bounds of the lemma, with constants that depend only on `l` and on an
upper bound `B₀` of `w₊ - w₋`. The representation by characteristics is a part of the statement. -/
theorem burgers_wave (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ C : ℝ → ℝ, (∀ l, 0 ≤ C l) ∧ ∀ wm wp ε : ℝ, wm ≤ wp → wp - wm ≤ B₀ → 0 < ε → ε ≤ 1 →
      ∃ w : ℝ → ℝ → ℝ, ∃ δ > 0,
        ContDiffOn ℝ 3 (Function.uncurry w) (Ioi (-δ) ×ˢ univ) ∧
        (∀ y, w 0 y = burgersDatum wm wp ε y) ∧
        (∀ t ≥ 0, ∀ z, w t (z + t * burgersDatum wm wp ε z) = burgersDatum wm wp ε z) ∧
        (∀ t > -δ, ∀ y, deriv (fun s => w s y) t + w t y * deriv (w t) y = 0) ∧
        (∀ t ≥ 0, ∀ y, wm ≤ w t y ∧ w t y ≤ wp ∧ 0 ≤ deriv (w t) y) ∧
        (∀ t > 0, ∀ y, deriv (w t) y ≤ 1 / t) ∧
        (∀ t ≥ 0, ∀ y, |deriv (deriv (w t)) y| ≤ ε * deriv (w t) y) ∧
        (∀ l ≥ 1, ∀ t > 0, (∫⁻ y, ENNReal.ofReal (deriv (w t) y ^ l)) ≤ ENNReal.ofReal (C l * t ^ (1 - l))) ∧
        (∀ l > 1, (∫⁻ t in Ici (0 : ℝ), (∫⁻ y, ENNReal.ofReal (|deriv (deriv (w t)) y| ^ l)) ^ (1 / l)) ≤
          ENNReal.ofReal (C l * ε ^ (1 - 1 / l))) ∧
        (∃ g : ℝ → ℝ, Measurable g ∧ (∀ t ≥ 0, ∀ y, |deriv (deriv (w t)) y| ≤ g t) ∧
          (∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (g t)) ≤ ENNReal.ofReal (C 0 * ε)) := by
  let C := fun l : ℝ => B₀ + 4 + |2 / ((1 - 1 / l) / 2)|
  have hC : ∀ l, 0 ≤ C l := by
    intro l
    unfold C
    positivity
  have hCB : ∀ l, B₀ ≤ C l := by
    intro l
    unfold C
    linarith [abs_nonneg (2 / ((1 - 1 / l) / 2))]
  have hCl : ∀ l, 2 / ((1 - 1 / l) / 2) ≤ C l := by
    intro l
    unfold C
    linarith [le_abs_self (2 / ((1 - 1 / l) / 2))]
  have hC₀ : 4 ≤ C 0 := by
    unfold C
    linarith [abs_nonneg (2 / ((1 - 1 / (0 : ℝ)) / 2))]
  refine ⟨C, hC, ?_⟩
  intro wm wp ε hw hB he _
  let d := burgersDatum wm wp ε
  let a := (wp - wm) / Real.pi * ε
  have h : BurgersData d wm wp ε a := burgers_data hw he
  obtain ⟨δ, hδ, htime⟩ := burgers_extension h.ha
  refine ⟨burgersSol d, δ, hδ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    exact (burgers_sol_smooth h (htime p.1 hp.1) p.2).contDiffWithinAt
  · intro y
    have hh := burgers_foot_shift h (t := 0) (by simp) y
    simp only [burgersShift, zero_mul, add_zero] at hh
    change d (burgersFoot d 0 y) = d y
    rw [hh]
  · intro t ht z
    change d (burgersFoot d t (burgersShift d t z)) = d z
    rw [burgers_foot_shift h (burgers_time_pos h.ha ht)]
  · exact fun t ht y => burgers_pde h (htime t ht) y
  · intro t ht y
    obtain ⟨hl, hu⟩ := h.bounds (burgersFoot d t y)
    exact ⟨hl, hu, (burgers_slope_bounds h ht y).1⟩
  · exact fun t ht y => burgers_slope_decay h ht y
  · exact fun t ht y => (burgers_curvature_bounds h ht y).1
  · exact fun l hl t ht => burgers_first_moment h hB (hCB l) hl ht
  · exact fun l hl => burgers_time_moment h hl (hCl l)
  · exact burgers_time_sup h hC₀

end GasFollowsEuler
