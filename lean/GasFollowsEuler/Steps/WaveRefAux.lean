-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Burgers

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

public import Mathlib.Analysis.Calculus.ContDiff.Operations

public import Mathlib.MeasureTheory.Function.JacobianOneDim

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section

/-! Auxiliary lemmas for `WaveRef`: calculus of functions of `(t, y)` and one smooth wave. -/

namespace GasFollowsEuler.WaveAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Derivatives of functions of `(t, y)` for `t > s₀` -/

/-- The first and second derivatives of `f` for the times `t > s₀`. -/
structure D2 (s₀ : ℝ) (f ft fy ftt fty fyy : ℝ → ℝ → ℝ) : Prop where
  ht : ∀ t > s₀, ∀ y, HasDerivAt (fun s => f s y) (ft t y) t
  hy : ∀ t > s₀, ∀ y, HasDerivAt (f t) (fy t y) y
  htt : ∀ t > s₀, ∀ y, HasDerivAt (fun s => ft s y) (ftt t y) t
  hty : ∀ t > s₀, ∀ y, HasDerivAt (fun s => fy s y) (fty t y) t
  hyy : ∀ t > s₀, ∀ y, HasDerivAt (fy t) (fyy t y) y

theorem D2.second_eq {s₀ : ℝ} {f ft fy ftt fty fyy : ℝ → ℝ → ℝ} (h : D2 s₀ f ft fy ftt fty fyy) {t : ℝ} (ht : s₀ < t)
    (y : ℝ) : Ref.second f t y = |ftt t y| + |fty t y| + |fyy t y| := by
  have e1 : (fun s => deriv (fun s' => f s' y) s) =ᶠ[𝓝 t] fun s => ft s y := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using (h.ht s hs y).deriv
  have e2 : (fun s => deriv (f s) y) =ᶠ[𝓝 t] fun s => fy s y := by
    filter_upwards [Ioi_mem_nhds ht] with s hs using (h.hy s hs y).deriv
  have e3 : deriv (f t) = fy t := by
    funext z; exact (h.hy t ht z).deriv
  unfold Ref.second
  rw [e1.deriv_eq, e2.deriv_eq, e3, (h.htt t ht y).deriv, (h.hty t ht y).deriv, (h.hyy t ht y).deriv]

theorem D2.mono {s₀ s₁ : ℝ} {f ft fy ftt fty fyy : ℝ → ℝ → ℝ} (h : D2 s₀ f ft fy ftt fty fyy) (hs : s₀ ≤ s₁) :
    D2 s₁ f ft fy ftt fty fyy :=
  ⟨fun t ht => h.ht t (lt_of_le_of_lt hs ht), fun t ht => h.hy t (lt_of_le_of_lt hs ht),
    fun t ht => h.htt t (lt_of_le_of_lt hs ht), fun t ht => h.hty t (lt_of_le_of_lt hs ht),
    fun t ht => h.hyy t (lt_of_le_of_lt hs ht)⟩

theorem D2.congr {s₀ : ℝ} {f g ft fy ftt fty fyy : ℝ → ℝ → ℝ} (h : D2 s₀ f ft fy ftt fty fyy)
    (hg : ∀ t > s₀, ∀ y, g t y = f t y) : D2 s₀ g ft fy ftt fty fyy := by
  refine ⟨fun t ht y => ?_, fun t ht y => ?_, h.htt, h.hty, h.hyy⟩
  · refine (h.ht t ht y).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using hg s hs y
  · have : g t = f t := funext (hg t ht)
    rw [this]; exact h.hy t ht y

theorem D2.comp {s₀ : ℝ} {f ft fy ftt fty fyy : ℝ → ℝ → ℝ} (h : D2 s₀ f ft fy ftt fty fyy) {g g' g'' : ℝ → ℝ}
    (hg : ∀ t > s₀, ∀ y, HasDerivAt g (g' (f t y)) (f t y))
    (hg' : ∀ t > s₀, ∀ y, HasDerivAt g' (g'' (f t y)) (f t y)) :
    D2 s₀ (fun t y => g (f t y)) (fun t y => g' (f t y) * ft t y) (fun t y => g' (f t y) * fy t y)
      (fun t y => g'' (f t y) * ft t y * ft t y + g' (f t y) * ftt t y)
      (fun t y => g'' (f t y) * ft t y * fy t y + g' (f t y) * fty t y)
      (fun t y => g'' (f t y) * fy t y * fy t y + g' (f t y) * fyy t y) := by
  refine ⟨fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_, fun t ht y => ?_⟩
  · exact (hg t ht y).comp t (h.ht t ht y)
  · exact (hg t ht y).comp y (h.hy t ht y)
  · exact ((hg' t ht y).comp t (h.ht t ht y)).mul (h.htt t ht y)
  · exact ((hg' t ht y).comp t (h.ht t ht y)).mul (h.hty t ht y)
  · exact ((hg' t ht y).comp y (h.hy t ht y)).mul (h.hyy t ht y)

theorem D2.lin {s₀ : ℝ} {f ft fy ftt fty fyy g gt gy gtt gty gyy : ℝ → ℝ → ℝ} (h : D2 s₀ f ft fy ftt fty fyy)
    (h' : D2 s₀ g gt gy gtt gty gyy) (a b c : ℝ) :
    D2 s₀ (fun t y => a * f t y + b * g t y + c) (fun t y => a * ft t y + b * gt t y) (fun t y => a * fy t y + b * gy t y)
      (fun t y => a * ftt t y + b * gtt t y) (fun t y => a * fty t y + b * gty t y)
      (fun t y => a * fyy t y + b * gyy t y) :=
  ⟨fun t ht y => (((h.ht t ht y).const_mul a).add ((h'.ht t ht y).const_mul b)).add_const c,
    fun t ht y => (((h.hy t ht y).const_mul a).add ((h'.hy t ht y).const_mul b)).add_const c,
    fun t ht y => ((h.htt t ht y).const_mul a).add ((h'.htt t ht y).const_mul b),
    fun t ht y => ((h.hty t ht y).const_mul a).add ((h'.hty t ht y).const_mul b),
    fun t ht y => ((h.hyy t ht y).const_mul a).add ((h'.hyy t ht y).const_mul b)⟩

/-! ### The derivatives of a solution of Burgers' equation -/

theorem hasDerivAt_fst {f : ℝ × ℝ → ℝ} {t y : ℝ} (h : DifferentiableAt ℝ f (t, y)) :
    HasDerivAt (fun s => f (s, y)) (fderiv ℝ f (t, y) (1, 0)) t :=
  h.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

theorem hasDerivAt_snd {f : ℝ × ℝ → ℝ} {t y : ℝ} (h : DifferentiableAt ℝ f (t, y)) :
    HasDerivAt (fun s => f (t, s)) (fderiv ℝ f (t, y) (0, 1)) y :=
  h.hasFDerivAt.comp_hasDerivAt y ((hasDerivAt_const y t).prodMk (hasDerivAt_id y))

theorem contDiffOn_partial {f : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U) {n : ℕ}
    (h : ContDiffOn ℝ (n + 1 : ℕ) f U) (v : ℝ × ℝ) : ContDiffOn ℝ n (fun p => fderiv ℝ f p v) U := by
  have h1 : ContDiffOn ℝ n (fderiv ℝ f) U := h.fderiv_of_isOpen hU (by norm_cast)
  exact h1.clm_apply contDiffOn_const

/-- The derivatives of a solution of Burgers' equation. -/
theorem burgers_D2 {w : ℝ → ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hw : ContDiffOn ℝ 3 (Function.uncurry w) (Ioi (-δ) ×ˢ univ))
    (heq : ∀ t > -δ, ∀ y, deriv (fun s => w s y) t + w t y * deriv (w t) y = 0) :
    D2 0 w (fun t y => -(w t y * deriv (w t) y)) (fun t y => deriv (w t) y)
      (fun t y => 2 * w t y * deriv (w t) y ^ 2 + w t y ^ 2 * deriv (deriv (w t)) y)
      (fun t y => -(deriv (w t) y ^ 2 + w t y * deriv (deriv (w t)) y)) (fun t y => deriv (deriv (w t)) y) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (w p.1) p.2) (Ioi 0 ×ˢ univ) ∧
    ContinuousOn (fun p : ℝ × ℝ => deriv (deriv (w p.1)) p.2) (Ioi 0 ×ˢ univ) := by
  set f : ℝ × ℝ → ℝ := Function.uncurry w with hf
  set U : Set (ℝ × ℝ) := Ioi (-δ) ×ˢ univ with hUdef
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have mU : ∀ {t : ℝ} (y : ℝ), -δ < t → (t, y) ∈ U := fun y ht => ⟨ht, mem_univ _⟩
  have hP : ContDiffOn ℝ (2 : ℕ) (fun p => fderiv ℝ f p (0, 1)) U :=
    contDiffOn_partial hU (n := 2) (by exact_mod_cast hw) _
  have hPP : ContDiffOn ℝ (1 : ℕ) (fun p => fderiv ℝ (fun p => fderiv ℝ f p (0, 1)) p (0, 1)) U :=
    contDiffOn_partial hU (n := 1) (by exact_mod_cast hP) _
  have df : ∀ t > -δ, ∀ y, DifferentiableAt ℝ f (t, y) := fun t ht y =>
    (hw.contDiffAt (hU.mem_nhds (mU y ht))).differentiableAt (by norm_num)
  have dP : ∀ t > -δ, ∀ y, DifferentiableAt ℝ (fun p => fderiv ℝ f p (0, 1)) (t, y) := fun t ht y =>
    (hP.contDiffAt (hU.mem_nhds (mU y ht))).differentiableAt (by norm_num)
  have dff : ∀ t > -δ, ∀ y, DifferentiableAt ℝ (fderiv ℝ f) (t, y) := fun t ht y =>
    ((hw.contDiffAt (hU.mem_nhds (mU y ht))).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have ep : ∀ t > -δ, ∀ y, deriv (w t) y = fderiv ℝ f (t, y) (0, 1) := fun t ht y =>
    (hasDerivAt_snd (df t ht y)).deriv
  have epf : ∀ t > -δ, deriv (w t) = fun y => fderiv ℝ f (t, y) (0, 1) := fun t ht => funext (ep t ht)
  have eq : ∀ t > -δ, ∀ y, deriv (deriv (w t)) y = fderiv ℝ (fun p => fderiv ℝ f p (0, 1)) (t, y) (0, 1) := by
    intro t ht y
    rw [epf t ht]
    exact (hasDerivAt_snd (dP t ht y)).deriv
  have et : ∀ t > -δ, ∀ y, fderiv ℝ f (t, y) (1, 0) = -(w t y * deriv (w t) y) := by
    intro t ht y
    have h1 := heq t ht y
    have h2 : deriv (fun s => w s y) t = fderiv ℝ f (t, y) (1, 0) := (hasDerivAt_fst (df t ht y)).deriv
    linarith
  have hyw : ∀ t > -δ, ∀ y, HasDerivAt (w t) (deriv (w t) y) y := by
    intro t ht y; rw [ep t ht y]; exact hasDerivAt_snd (df t ht y)
  have hyy : ∀ t > -δ, ∀ y, HasDerivAt (deriv (w t)) (deriv (deriv (w t)) y) y := by
    intro t ht y; rw [eq t ht y, epf t ht]; exact hasDerivAt_snd (dP t ht y)
  have htw : ∀ t > -δ, ∀ y, HasDerivAt (fun s => w s y) (-(w t y * deriv (w t) y)) t := by
    intro t ht y; rw [← et t ht y]; exact hasDerivAt_fst (df t ht y)
  have hsym : ∀ t > -δ, ∀ y, fderiv ℝ (fun p => fderiv ℝ f p (0, 1)) (t, y) (1, 0) =
      -(deriv (w t) y ^ 2 + w t y * deriv (deriv (w t)) y) := by
    intro t ht y
    have hs : IsSymmSndFDerivAt ℝ f (t, y) :=
      (hw.contDiffAt (hU.mem_nhds (mU y ht))).isSymmSndFDerivAt (by simp; norm_num)
    have h1 : ∀ v v' : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ f p v) (t, y) v' = fderiv ℝ (fderiv ℝ f) (t, y) v' v := by
      intro v v'
      rw [fderiv_clm_apply (dff t ht y) (differentiableAt_const v)]
      simp
    rw [h1, hs.eq, ← h1]
    have dQ : DifferentiableAt ℝ (fun p => fderiv ℝ f p (1, 0)) (t, y) :=
      (dff t ht y).clm_apply (differentiableAt_const _)
    have h2 := hasDerivAt_snd dQ
    have h3 : (fun s => fderiv ℝ f (t, s) (1, 0)) = fun s => -(w t s * deriv (w t) s) := funext (et t ht)
    rw [h3] at h2
    have h4 := ((hyw t ht y).mul (hyy t ht y)).neg
    have h5 := h2.unique h4
    rw [h5]; ring
  have hty : ∀ t > -δ, ∀ y, HasDerivAt (fun s => deriv (w s) y)
      (-(deriv (w t) y ^ 2 + w t y * deriv (deriv (w t)) y)) t := by
    intro t ht y
    rw [← hsym t ht y]
    refine (hasDerivAt_fst (dP t ht y)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs using ep s hs y
  have pos : ∀ t > (0 : ℝ), t > -δ := fun t ht => by linarith [show t > 0 from ht]
  refine ⟨⟨fun t ht => htw t (pos t ht), fun t ht => hyw t (pos t ht), fun t ht y => ?_,
    fun t ht => hty t (pos t ht), fun t ht => hyy t (pos t ht)⟩, ?_, ?_⟩
  · have h1 := ((htw t (pos t ht) y).mul (hty t (pos t ht) y)).neg
    convert h1 using 1
    ring
  · refine (hP.continuousOn.mono (prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl)).congr ?_
    rintro ⟨t, y⟩ ⟨ht, -⟩
    exact ep t (pos t ht) y
  · refine (hPP.continuousOn.mono (prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl)).congr ?_
    rintro ⟨t, y⟩ ⟨ht, -⟩
    exact eq t (pos t ht) y

/-! ### The datum and the characteristics -/

section datum

variable {wm wp ε : ℝ}

theorem bd_lo (h : wm ≤ wp) (z : ℝ) : wm ≤ burgersDatum wm wp ε z := by
  have h1 := Real.neg_pi_div_two_lt_arctan (ε * z)
  have hpi := Real.pi_pos
  have h2 : (wp - wm) / Real.pi * (-(Real.pi / 2)) ≤ (wp - wm) / Real.pi * Real.arctan (ε * z) :=
    mul_le_mul_of_nonneg_left h1.le (div_nonneg (by linarith) hpi.le)
  have h3 : (wp - wm) / Real.pi * (-(Real.pi / 2)) = -(wp - wm) / 2 := by field_simp
  unfold burgersDatum
  linarith

theorem bd_hi (h : wm ≤ wp) (z : ℝ) : burgersDatum wm wp ε z ≤ wp := by
  have h1 := Real.arctan_lt_pi_div_two (ε * z)
  have hpi := Real.pi_pos
  have h2 : (wp - wm) / Real.pi * Real.arctan (ε * z) ≤ (wp - wm) / Real.pi * (Real.pi / 2) :=
    mul_le_mul_of_nonneg_left h1.le (div_nonneg (by linarith) hpi.le)
  have h3 : (wp - wm) / Real.pi * (Real.pi / 2) = (wp - wm) / 2 := by field_simp
  unfold burgersDatum
  linarith

/-- The derivative of the datum. -/
noncomputable def bd' (wm wp ε z : ℝ) : ℝ := (wp - wm) / Real.pi * (1 / (1 + (ε * z) ^ 2) * ε)

theorem bd_hasDerivAt (z : ℝ) : HasDerivAt (burgersDatum wm wp ε) (bd' wm wp ε z) z := by
  have h1 : HasDerivAt (fun y => ε * y) ε z := by simpa using (hasDerivAt_id z).const_mul ε
  exact (h1.arctan.const_mul ((wp - wm) / Real.pi)).const_add ((wm + wp) / 2)

theorem bd'_nonneg (h : wm ≤ wp) (hε : 0 < ε) (z : ℝ) : 0 ≤ bd' wm wp ε z := by
  have := Real.pi_pos
  have : 0 ≤ wp - wm := by linarith
  unfold bd'; positivity

theorem div_pi_le {x : ℝ} (h : 0 ≤ x) : x / Real.pi ≤ x :=
  div_le_self h (by linarith [Real.two_le_pi])

theorem bd'_tail (h : wm ≤ wp) (hε : 0 < ε) {z : ℝ} (hz : z ≠ 0) : bd' wm wp ε z ≤ (wp - wm) / (ε * z ^ 2) := by
  have h0 : 0 ≤ wp - wm := by linarith
  have hz2 : 0 < z ^ 2 := by positivity
  unfold bd'
  have h1 : 1 / (1 + (ε * z) ^ 2) * ε ≤ 1 / (ε * z ^ 2) := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc (wp - wm) / Real.pi * (1 / (1 + (ε * z) ^ 2) * ε) ≤ (wp - wm) * (1 / (ε * z ^ 2)) :=
        mul_le_mul (div_pi_le h0) h1 (by positivity) h0
    _ = _ := by ring

theorem bd_tail_hi (h : wm ≤ wp) (hε : 0 < ε) {z : ℝ} (hz : 0 < z) :
    wp - burgersDatum wm wp ε z ≤ (wp - wm) / (ε * z) := by
  have h0 : 0 ≤ wp - wm := by linarith
  have hpi := Real.pi_pos
  have hez : 0 < ε * z := by positivity
  have h1 := Real.arctan_inv_of_pos hez
  have h2 : Real.arctan (ε * z)⁻¹ ≤ (ε * z)⁻¹ := Real.arctan_le_self (by positivity)
  have h2' : 0 ≤ Real.arctan (ε * z)⁻¹ := Real.arctan_nonneg.2 (by positivity)
  have h3 : wp - burgersDatum wm wp ε z = (wp - wm) / Real.pi * Real.arctan (ε * z)⁻¹ := by
    rw [h1]; unfold burgersDatum; field_simp; ring
  rw [h3]
  calc (wp - wm) / Real.pi * Real.arctan (ε * z)⁻¹ ≤ (wp - wm) * (ε * z)⁻¹ :=
        mul_le_mul (div_pi_le h0) h2 h2' h0
    _ = _ := by rw [div_eq_mul_inv]

theorem bd_tail_lo (h : wm ≤ wp) (hε : 0 < ε) {z : ℝ} (hz : z < 0) :
    burgersDatum wm wp ε z - wm ≤ (wp - wm) / (ε * (-z)) := by
  have h1 := bd_tail_hi h hε (z := -z) (by linarith)
  have h2 : burgersDatum wm wp ε (-z) = wm + wp - burgersDatum wm wp ε z := by
    unfold burgersDatum
    rw [mul_neg, Real.arctan_neg]; ring
  rw [h2] at h1
  linarith

/-- The clamp of the centered wave. -/
noncomputable def clamp (wm wp η : ℝ) : ℝ := max wm (min wp η)

theorem clamp_self {η : ℝ} (h1 : wm ≤ η) (h2 : η ≤ wp) : clamp wm wp η = η := by
  unfold clamp; rw [min_eq_right h2, max_eq_right h1]

theorem clamp_mem (h : wm ≤ wp) (η : ℝ) : wm ≤ clamp wm wp η ∧ clamp wm wp η ≤ wp :=
  ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩

theorem clamp_mono {a b : ℝ} (h : a ≤ b) : clamp wm wp a ≤ clamp wm wp b :=
  max_le_max le_rfl (min_le_min le_rfl h)

theorem clamp_lip {a b : ℝ} (h : a ≤ b) : clamp wm wp b - clamp wm wp a ≤ b - a := by
  unfold clamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem fan_z (h : wm ≤ wp) (z s : ℝ) (hs : 0 ≤ s) :
    |burgersDatum wm wp ε z - clamp wm wp (burgersDatum wm wp ε z + z * s)| ≤ |z| * s := by
  set b := burgersDatum wm wp ε z with hb
  have e : clamp wm wp b = b := clamp_self (bd_lo h z) (bd_hi h z)
  rcases le_total 0 z with hz | hz
  · have h1 : b ≤ b + z * s := by nlinarith
    have h2 := clamp_mono (wm := wm) (wp := wp) h1
    have h3 := clamp_lip (wm := wm) (wp := wp) h1
    rw [e] at h2 h3
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_of_nonneg hz]; linarith
  · have h1 : b + z * s ≤ b := by nlinarith
    have h2 := clamp_mono (wm := wm) (wp := wp) h1
    have h3 := clamp_lip (wm := wm) (wp := wp) h1
    rw [e] at h2 h3
    rw [abs_of_nonneg (by linarith), abs_of_nonpos hz]; linarith

theorem fan_z' (h : wm ≤ wp) (hε : 0 < ε) (z s : ℝ) (hs : 0 ≤ s) :
    |burgersDatum wm wp ε z - clamp wm wp (burgersDatum wm wp ε z + z * s)| * |z| ≤ (wp - wm) / ε := by
  set b := burgersDatum wm wp ε z with hb
  have e : clamp wm wp b = b := clamp_self (bd_lo h z) (bd_hi h z)
  have h0 : 0 ≤ wp - wm := by linarith
  have hm := clamp_mem h (b + z * s)
  rcases lt_trichotomy z 0 with hz | hz | hz
  · have h1 : b + z * s ≤ b := by nlinarith
    have h2 := clamp_mono (wm := wm) (wp := wp) h1
    have h3 := bd_tail_lo h hε hz
    rw [e] at h2
    rw [abs_of_nonneg (by linarith), abs_of_neg hz]
    have h4 : b - clamp wm wp (b + z * s) ≤ (wp - wm) / (ε * (-z)) := by linarith [hm.1]
    calc _ ≤ (wp - wm) / (ε * (-z)) * (-z) := mul_le_mul_of_nonneg_right h4 (by linarith)
      _ = _ := by have : z ≠ 0 := hz.ne
                  field_simp
  · rw [hz]; simp; positivity
  · have h1 : b ≤ b + z * s := by nlinarith
    have h2 := clamp_mono (wm := wm) (wp := wp) h1
    have h3 := bd_tail_hi h hε hz
    rw [e] at h2
    rw [abs_sub_comm, abs_of_nonneg (by linarith), abs_of_pos hz]
    have h4 : clamp wm wp (b + z * s) - b ≤ (wp - wm) / (ε * z) := by linarith [hm.2]
    calc _ ≤ (wp - wm) / (ε * z) * z := mul_le_mul_of_nonneg_right h4 hz.le
      _ = _ := by field_simp

/-- The characteristics cover the line. -/
theorem char_surj (h : wm ≤ wp) (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (y : ℝ) :
    ∃ z, z + t * burgersDatum wm wp ε z = y := by
  have hc : Continuous fun z => z + t * burgersDatum wm wp ε z :=
    continuous_id.add (continuous_const.mul
      (continuous_iff_continuousAt.2 fun z => (bd_hasDerivAt z).continuousAt))
  have h1 : (y - t * wp) + t * burgersDatum wm wp ε (y - t * wp) ≤ y := by
    have := mul_le_mul_of_nonneg_left (bd_hi (ε := ε) h (y - t * wp)) ht
    linarith
  have h2 : y ≤ (y - t * wm) + t * burgersDatum wm wp ε (y - t * wm) := by
    have := mul_le_mul_of_nonneg_left (bd_lo (ε := ε) h (y - t * wm)) ht
    linarith
  exact mem_range_of_exists_le_of_exists_ge hc ⟨_, h1⟩ ⟨_, h2⟩

theorem char_deriv (t z : ℝ) :
    HasDerivAt (fun z => z + t * burgersDatum wm wp ε z) (1 + t * bd' wm wp ε z) z :=
  (hasDerivAt_id z).add ((bd_hasDerivAt z).const_mul t)

theorem char_inj (h : wm ≤ wp) (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    Function.Injective fun z => z + t * burgersDatum wm wp ε z := by
  refine (strictMono_of_deriv_pos fun z => ?_).injective
  rw [(char_deriv t z).deriv]
  have := bd'_nonneg h hε z
  positivity

end datum

/-! ### One smooth wave -/

/-- All that is used of one smooth wave `w` with the slopes `p = ∂_y w` and `q = ∂_y² w`. -/
structure Wv (C : ℝ → ℝ) (M ε wm wp : ℝ) (w p q : ℝ → ℝ → ℝ) : Prop where
  cd : ContDiffOn ℝ 2 (Function.uncurry w) (Ioi 0 ×ˢ univ)
  d2 : D2 0 w (fun t y => -(w t y * p t y)) p (fun t y => 2 * w t y * p t y ^ 2 + w t y ^ 2 * q t y)
    (fun t y => -(p t y ^ 2 + w t y * q t y)) q
  cp : ContinuousOn (Function.uncurry p) (Ioi 0 ×ˢ univ)
  cq : ContinuousOn (Function.uncurry q) (Ioi 0 ×ˢ univ)
  lo : ∀ t > 0, ∀ y, wm ≤ w t y
  hi : ∀ t > 0, ∀ y, w t y ≤ wp
  p0 : ∀ t > 0, ∀ y, 0 ≤ p t y
  p1 : ∀ t > 0, ∀ y, p t y ≤ 1 / t
  qp : ∀ t > 0, ∀ y, |q t y| ≤ ε * p t y
  ip : ∀ l ≥ 1, ∀ t > 0, (∫⁻ y, ENNReal.ofReal (p t y ^ l)) ≤ ENNReal.ofReal (C l * t ^ (1 - l))
  iq : ∀ l > 1, (∫⁻ t in Ioi (0 : ℝ), (∫⁻ y, ENNReal.ofReal (|q t y| ^ l)) ^ (1 / l)) ≤
    ENNReal.ofReal (C l * ε ^ (1 - 1 / l))
  sq : ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t > 0, ∀ y, |q t y| ≤ g t) ∧
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (g t)) ≤ ENNReal.ofReal (C 0 * ε)
  fan : ∀ t > 0, ∀ y, |w t y - clamp wm wp (y / t)| ^ 2 ≤ M / (ε * t)
  fan2 : ∀ t > 0, (∫⁻ y, ENNReal.ofReal (|w t y - clamp wm wp (y / t)| ^ 2)) ≤
    ENNReal.ofReal (M * (Real.sqrt (t / ε) / (ε * t)))
  sideR : 0 < wm → ∀ t > 0, ∀ y ≤ 0, w t y - wm ≤ M / (ε * (-y + wm * t)) ∧ p t y ≤ M / (ε * (-y + wm * t) ^ 2)
  sideL : wp < 0 → ∀ t > 0, ∀ y ≥ 0, wp - w t y ≤ M / (ε * (y + -wp * t)) ∧ p t y ≤ M / (ε * (y + -wp * t) ^ 2)

section one

variable {wm wp ε : ℝ} {w : ℝ → ℝ → ℝ}

theorem p_char (h : wm ≤ wp) (hε : 0 < ε) {t : ℝ} (ht : 0 < t)
    (hd : ∀ y, HasDerivAt (w t) (deriv (w t) y) y)
    (hchar : ∀ z, w t (z + t * burgersDatum wm wp ε z) = burgersDatum wm wp ε z) (z : ℝ) :
    deriv (w t) (z + t * burgersDatum wm wp ε z) ≤ bd' wm wp ε z := by
  have h1 := (hd (z + t * burgersDatum wm wp ε z)).comp z (char_deriv (wm := wm) (wp := wp) (ε := ε) t z)
  have h2 : (w t ∘ fun z => z + t * burgersDatum wm wp ε z) = burgersDatum wm wp ε := funext hchar
  rw [h2] at h1
  have h3 := h1.unique (bd_hasDerivAt z)
  have h4 := bd'_nonneg h hε z
  have h5 : 0 < 1 + t * bd' wm wp ε z := by positivity
  have h6 : 0 ≤ deriv (w t) (z + t * burgersDatum wm wp ε z) := by
    by_contra hneg
    push_neg at hneg
    nlinarith
  nlinarith [mul_nonneg ht.le h4, mul_nonneg h6 (mul_nonneg ht.le h4)]

theorem fan_integrand (h : wm ≤ wp) (hε : 0 < ε) {B t : ℝ} (hB : wp - wm ≤ B) (ht : 0 < t) (z : ℝ) :
    (1 + t * bd' wm wp ε z) *
      |burgersDatum wm wp ε z - clamp wm wp ((z + t * burgersDatum wm wp ε z) / t)| ^ 2 ≤
    2 * (1 + B) ^ 3 / (ε * t) * (1 + (z / Real.sqrt (t / ε)) ^ 2)⁻¹ := by
  have e1 : (z + t * burgersDatum wm wp ε z) / t = burgersDatum wm wp ε z + z * (1 / t) := by field_simp; ring
  rw [e1]
  have hs : (0 : ℝ) ≤ 1 / t := by positivity
  have h1 := fan_z (ε := ε) h z (1 / t) hs
  have h2 := fan_z' h hε z (1 / t) hs
  set e := |burgersDatum wm wp ε z - clamp wm wp (burgersDatum wm wp ε z + z * (1 / t))| with he
  have he0 : 0 ≤ e := abs_nonneg _
  have hd0 := bd'_nonneg h hε z
  have hβ : 0 ≤ wp - wm := by linarith
  have hB0 : 0 ≤ B := by linarith
  set s2 := (z / Real.sqrt (t / ε)) ^ 2 with hs2
  have hs2e : s2 = z ^ 2 * ε / t := by
    rw [hs2, div_pow, Real.sq_sqrt (by positivity)]; field_simp
  have hs20 : 0 ≤ s2 := sq_nonneg _
  set d := t * bd' wm wp ε z with hd
  have hd0' : 0 ≤ d := by positivity
  set E := ε * t * e ^ 2 with hE
  have hE0 : 0 ≤ E := by positivity
  have a1 : E ≤ s2 := by
    have : e ^ 2 ≤ (|z| * (1 / t)) ^ 2 := by gcongr
    rw [mul_pow, sq_abs z] at this
    calc E ≤ ε * t * (z ^ 2 * (1 / t) ^ 2) := by rw [hE]; gcongr
      _ = s2 := by rw [hs2e]; field_simp
  have a2 : E * s2 ≤ B ^ 2 := by
    have h3 : (e * |z|) ^ 2 ≤ ((wp - wm) / ε) ^ 2 := by gcongr
    rw [mul_pow, sq_abs z, div_pow] at h3
    have h4 : E * s2 = ε ^ 2 * (e ^ 2 * z ^ 2) := by rw [hE, hs2e]; field_simp
    rw [h4]
    calc ε ^ 2 * (e ^ 2 * z ^ 2) ≤ ε ^ 2 * ((wp - wm) ^ 2 / ε ^ 2) := by gcongr
      _ = (wp - wm) ^ 2 := by field_simp
      _ ≤ B ^ 2 := by gcongr
  have a3 : d * s2 ≤ B := by
    rcases eq_or_ne z 0 with hz | hz
    · rw [hs2e, hz]; simpa using hB0
    · have h3 := bd'_tail h hε hz
      have hz2 : 0 < z ^ 2 := by positivity
      calc d * s2 ≤ t * ((wp - wm) / (ε * z ^ 2)) * s2 := by rw [hd]; gcongr
        _ = wp - wm := by rw [hs2e]; field_simp
        _ ≤ B := hB
  have key : (1 + d) * E * (1 + s2) ≤ 2 * (1 + B) ^ 3 := by
    rcases le_total s2 1 with hs1 | hs1
    · have b1 : E ≤ 1 := by linarith
      have b2 : d * E ≤ B := le_trans (mul_le_mul_of_nonneg_left a1 hd0') a3
      have b0 : 0 ≤ (1 + d) * E := by positivity
      have b3 : (1 + d) * E ≤ 1 + B := by linarith
      have b4 : (1 + d) * E * (1 + s2) ≤ (1 + B) * 2 := by
        apply mul_le_mul b3 (by linarith) (by positivity) (by linarith)
      nlinarith [pow_nonneg hB0 2, pow_nonneg hB0 3]
    · have b1 : E ≤ B ^ 2 := by nlinarith
      have b2 : d ≤ B := by nlinarith
      have b3 : E * (1 + s2) ≤ 2 * B ^ 2 := by nlinarith
      have b4 : (1 + d) * (E * (1 + s2)) ≤ (1 + B) * (2 * B ^ 2) := by
        apply mul_le_mul (by linarith) b3 (by positivity) (by linarith)
      nlinarith [pow_nonneg hB0 2, pow_nonneg hB0 3]
  have hs21 : 0 < 1 + s2 := by linarith
  have het : 0 < ε * t := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ hs21, le_div_iff₀ het]
  calc (1 + d) * e ^ 2 * (1 + s2) * (ε * t) = (1 + d) * E * (1 + s2) := by rw [hE]; ring
    _ ≤ _ := key

theorem lintegral_lorentz {Z : ℝ} (hZ : 0 < Z) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ z : ℝ, ENNReal.ofReal (c * (1 + (z / Z) ^ 2)⁻¹)) = ENNReal.ofReal (c * (Z * Real.pi)) := by
  have h1 : Integrable fun z : ℝ => c * (1 + (z / Z) ^ 2)⁻¹ :=
    (integrable_inv_one_add_sq.comp_div hZ.ne').const_mul c
  rw [← ofReal_integral_eq_lintegral_ofReal h1 (ae_of_all _ fun z => by positivity)]
  congr 1
  rw [integral_const_mul, Measure.integral_comp_div (fun x : ℝ => (1 + x ^ 2)⁻¹) Z, integral_univ_inv_one_add_sq,
    abs_of_pos hZ, smul_eq_mul]

theorem lintegral_char (h : wm ≤ wp) (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) (g : ℝ → ℝ≥0∞) :
    (∫⁻ y, g y) = ∫⁻ z, ENNReal.ofReal (1 + t * bd' wm wp ε z) * g (z + t * burgersDatum wm wp ε z) := by
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul (s := univ) (f := fun z => z + t * burgersDatum wm wp ε z)
    (f' := fun z => 1 + t * bd' wm wp ε z) MeasurableSet.univ (fun z _ => (char_deriv t z).hasDerivWithinAt)
    (char_inj h hε ht).injOn g
  have h2 : (fun z => z + t * burgersDatum wm wp ε z) '' univ = univ := by
    rw [image_univ]; exact range_eq_univ.2 (char_surj h hε ht)
  rw [h2, Measure.restrict_univ] at h1
  rw [h1]
  refine lintegral_congr fun z => ?_
  have := bd'_nonneg h hε z
  rw [abs_of_nonneg (by positivity)]

end one

/-- The smooth waves exist, with constants that depend only on an upper bound of `w₊ - w₋`. -/
theorem exists_wv (B₀ : ℝ) (hB₀ : 0 < B₀) :
    ∃ (C : ℝ → ℝ) (M : ℝ), (∀ l, 0 ≤ C l) ∧ 1 ≤ M ∧ ∀ wm wp ε : ℝ, wm ≤ wp → wp - wm ≤ B₀ → 0 < ε → ε ≤ 1 →
      ∃ w p q : ℝ → ℝ → ℝ, Wv C M ε wm wp w p q := by
  obtain ⟨C, hC, H⟩ := burgers_wave B₀ hB₀
  have hBM : B₀ ≤ 8 * (1 + B₀) ^ 3 := by nlinarith [pow_pos hB₀ 2, pow_pos hB₀ 3]
  refine ⟨C, 8 * (1 + B₀) ^ 3, hC, by nlinarith [pow_pos hB₀ 2, pow_pos hB₀ 3], ?_⟩
  intro wm wp ε hw hB hε hε1
  obtain ⟨w, δ, hδ, hcd, -, hchar, heq, hrange, hp1, hqp, hip, hiq, g, hgm, hg, hgi⟩ := H wm wp ε hw hB hε hε1
  obtain ⟨hD, hcp, hcq⟩ := burgers_D2 hδ hcd heq
  have hsub : (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) ⊆ Ioi (-δ) ×ˢ univ :=
    prod_mono (Ioi_subset_Ioi (by linarith)) subset_rfl
  have hβ : 0 ≤ wp - wm := by linarith
  have pchar : ∀ t > 0, ∀ z, deriv (w t) (z + t * burgersDatum wm wp ε z) ≤ bd' wm wp ε z := fun t ht z =>
    p_char hw hε ht (hD.hy t ht) (hchar t (le_of_lt ht)) z
  refine ⟨w, fun t y => deriv (w t) y, fun t y => deriv (deriv (w t)) y, ?_⟩
  refine
    { cd := (hcd.mono hsub).of_le (by norm_num)
      d2 := hD
      cp := hcp
      cq := hcq
      lo := fun t ht y => (hrange t (le_of_lt ht) y).1
      hi := fun t ht y => (hrange t (le_of_lt ht) y).2.1
      p0 := fun t ht y => (hrange t (le_of_lt ht) y).2.2
      p1 := hp1
      qp := fun t ht y => hqp t (le_of_lt ht) y
      ip := hip
      iq := fun l hl => (lintegral_mono_set Ioi_subset_Ici_self).trans (hiq l hl)
      sq := ⟨g, hgm, fun t ht y => hg t (le_of_lt ht) y, (lintegral_mono_set Ioi_subset_Ici_self).trans hgi⟩
      fan := ?_
      fan2 := ?_
      sideR := ?_
      sideL := ?_ }
  · intro t ht y
    obtain ⟨z, rfl⟩ := char_surj hw hε (le_of_lt ht) y
    have ht' : 0 < t := ht
    rw [hchar t (le_of_lt ht)]
    have e1 : (z + t * burgersDatum wm wp ε z) / t = burgersDatum wm wp ε z + z * (1 / t) := by field_simp; ring
    rw [e1]
    have hs : (0 : ℝ) ≤ 1 / t := by positivity
    have h1 := fan_z (ε := ε) hw z (1 / t) hs
    have h2 := fan_z' hw hε z (1 / t) hs
    set e := |burgersDatum wm wp ε z - clamp wm wp (burgersDatum wm wp ε z + z * (1 / t))| with he
    have he0 : 0 ≤ e := abs_nonneg _
    calc e ^ 2 = e * e := sq e
      _ ≤ e * (|z| * (1 / t)) := by gcongr
      _ = (e * |z|) * (1 / t) := by ring
      _ ≤ (wp - wm) / ε * (1 / t) := by gcongr
      _ = (wp - wm) / (ε * t) := by field_simp
      _ ≤ _ := by gcongr; linarith
  · intro t ht
    have ht' : 0 < t := ht
    rw [lintegral_char hw hε (le_of_lt ht)]
    have h1 : ∀ z, ENNReal.ofReal (1 + t * bd' wm wp ε z) *
        ENNReal.ofReal (|w t (z + t * burgersDatum wm wp ε z) -
          clamp wm wp ((z + t * burgersDatum wm wp ε z) / t)| ^ 2) ≤
        ENNReal.ofReal (2 * (1 + B₀) ^ 3 / (ε * t) * (1 + (z / Real.sqrt (t / ε)) ^ 2)⁻¹) := by
      intro z
      have := bd'_nonneg hw hε z
      rw [← ENNReal.ofReal_mul (by positivity), hchar t (le_of_lt ht)]
      exact ENNReal.ofReal_le_ofReal (fan_integrand hw hε hB ht z)
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_lorentz (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpi : 2 * Real.pi ≤ 8 := by linarith [Real.pi_le_four]
    calc 2 * (1 + B₀) ^ 3 / (ε * t) * (Real.sqrt (t / ε) * Real.pi)
        = 2 * Real.pi * ((1 + B₀) ^ 3 * (Real.sqrt (t / ε) / (ε * t))) := by ring
      _ ≤ 8 * ((1 + B₀) ^ 3 * (Real.sqrt (t / ε) / (ε * t))) := by gcongr
      _ = _ := by ring
  · intro hm t ht y hy
    have ht' : 0 < t := ht
    obtain ⟨z, rfl⟩ := char_surj hw hε (le_of_lt ht) y
    have h1 : t * wm ≤ t * burgersDatum wm wp ε z := mul_le_mul_of_nonneg_left (bd_lo hw z) (le_of_lt ht)
    have htm : 0 < wm * t := by positivity
    have hz : z < 0 := by linarith
    have hX : 0 < -(z + t * burgersDatum wm wp ε z) + wm * t := by linarith
    have hle : -(z + t * burgersDatum wm wp ε z) + wm * t ≤ -z := by linarith
    rw [hchar t (le_of_lt ht)]
    constructor
    · refine (bd_tail_lo hw hε hz).trans ?_
      gcongr; linarith
    · refine (pchar t ht z).trans ((bd'_tail hw hε hz.ne).trans ?_)
      have : z ^ 2 = (-z) ^ 2 := by ring
      rw [this]
      gcongr; linarith
  · intro hm t ht y hy
    have ht' : 0 < t := ht
    obtain ⟨z, rfl⟩ := char_surj hw hε (le_of_lt ht) y
    have h1 : t * burgersDatum wm wp ε z ≤ t * wp := mul_le_mul_of_nonneg_left (bd_hi hw z) (le_of_lt ht)
    have htm : 0 < -wp * t := by have : 0 < -wp := by linarith
                                 positivity
    have hy' : 0 ≤ z + t * burgersDatum wm wp ε z := hy
    have hz : 0 < z := by linarith
    have hX : 0 < (z + t * burgersDatum wm wp ε z) + -wp * t := by linarith
    have hle : (z + t * burgersDatum wm wp ε z) + -wp * t ≤ z := by linarith
    rw [hchar t (le_of_lt ht)]
    constructor
    · refine (bd_tail_hi hw hε hz).trans ?_
      gcongr; linarith
    · refine (pchar t ht z).trans ((bd'_tail hw hε hz.ne').trans ?_)
      gcongr; linarith

/-! ### Powers -/

/-- `c₀ k^{e₁} x^{e₂}`. -/
noncomputable def pk (c₀ e₁ e₂ k x : ℝ) : ℝ := c₀ * k ^ e₁ * x ^ e₂

theorem pk_deriv (c₀ e₁ e₂ k : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (pk c₀ e₁ e₂ k) (pk (c₀ * e₂) e₁ (e₂ - 1) k x) x := by
  have h := (Real.hasDerivAt_rpow_const (p := e₂) (Or.inl hx.ne')).const_mul (c₀ * k ^ e₁)
  have e : pk (c₀ * e₂) e₁ (e₂ - 1) k x = c₀ * k ^ e₁ * (e₂ * x ^ (e₂ - 1)) := by unfold pk; ring
  rw [e]; exact h

theorem rpow_le_sum {a b x : ℝ} (ha : 0 < a) (h1 : a ≤ x) (h2 : x ≤ b) (e : ℝ) : x ^ e ≤ a ^ e + b ^ e := by
  have hx : 0 < x := by linarith
  have hb : 0 < b := by linarith
  rcases le_total 0 e with he | he
  · have := Real.rpow_le_rpow hx.le h2 he
    have := Real.rpow_nonneg ha.le e
    linarith
  · have := Real.rpow_le_rpow_of_nonpos ha h1 he
    have := Real.rpow_nonneg hb.le e
    linarith

theorem pk_bound {a b a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : a ≤ b) (hb' : a' ≤ b') (c₀ e₁ e₂ : ℝ) :
    ∃ N ≥ (1 : ℝ), ∀ k ∈ Icc a b, ∀ x ∈ Icc a' b', |pk c₀ e₁ e₂ k x| ≤ N := by
  have h1 : 0 ≤ a ^ e₁ + b ^ e₁ := add_nonneg (Real.rpow_nonneg ha.le _) (Real.rpow_nonneg (by linarith) _)
  have h2 : 0 ≤ a' ^ e₂ + b' ^ e₂ := add_nonneg (Real.rpow_nonneg ha'.le _) (Real.rpow_nonneg (by linarith) _)
  refine ⟨1 + |c₀| * (a ^ e₁ + b ^ e₁) * (a' ^ e₂ + b' ^ e₂), ?_, ?_⟩
  · have : 0 ≤ |c₀| * (a ^ e₁ + b ^ e₁) * (a' ^ e₂ + b' ^ e₂) := by positivity
    linarith
  · intro k hk x hx
    have k0 : 0 < k := lt_of_lt_of_le ha hk.1
    have x0 : 0 < x := lt_of_lt_of_le ha' hx.1
    have h3 := rpow_le_sum ha hk.1 hk.2 e₁
    have h4 := rpow_le_sum ha' hx.1 hx.2 e₂
    unfold pk
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg k0.le e₁), abs_of_nonneg (Real.rpow_nonneg x0.le e₂)]
    have : |c₀| * k ^ e₁ * x ^ e₂ ≤ |c₀| * (a ^ e₁ + b ^ e₁) * (a' ^ e₂ + b' ^ e₂) := by gcongr
    linarith

theorem pk_lower {a b a' b' : ℝ} (ha : 0 < a) (ha' : 0 < a') (hb : a ≤ b) (hb' : a' ≤ b') {c₀ : ℝ} (hc : 0 < c₀)
    (e₁ e₂ : ℝ) : ∃ N ≥ (1 : ℝ), ∀ k ∈ Icc a b, ∀ x ∈ Icc a' b', N⁻¹ ≤ pk c₀ e₁ e₂ k x := by
  obtain ⟨N, hN, h⟩ := pk_bound ha ha' hb hb' c₀⁻¹ (-e₁) (-e₂)
  refine ⟨N, hN, fun k hk x hx => ?_⟩
  have k0 : 0 < k := lt_of_lt_of_le ha hk.1
  have x0 : 0 < x := lt_of_lt_of_le ha' hx.1
  have h1 := (le_abs_self _).trans (h k hk x hx)
  have h2 : pk c₀⁻¹ (-e₁) (-e₂) k x = (pk c₀ e₁ e₂ k x)⁻¹ := by
    unfold pk; rw [Real.rpow_neg k0.le, Real.rpow_neg x0.le, mul_inv, mul_inv]
  have h3 : 0 < pk c₀ e₁ e₂ k x := by unfold pk; positivity
  rw [h2] at h1
  exact inv_le_of_inv_le₀ h3 h1

/-- The speed of sound as a function of the mass speed of sound. -/
noncomputable def fS (k x : ℝ) : ℝ := pk 1 (-(1 / 4)) (1 / 4) k x

noncomputable def fS1 (k x : ℝ) : ℝ := pk (1 * (1 / 4)) (-(1 / 4)) (1 / 4 - 1) k x

noncomputable def fS2 (k x : ℝ) : ℝ := pk (1 * (1 / 4) * (1 / 4 - 1)) (-(1 / 4)) (1 / 4 - 1 - 1) k x

/-- The specific volume as a function of the mass speed of sound. -/
noncomputable def fT (k x : ℝ) : ℝ := pk 1 (-(1 / 4)) (-(3 / 4)) k x

noncomputable def fT1 (k x : ℝ) : ℝ := pk (1 * -(3 / 4)) (-(1 / 4)) (-(3 / 4) - 1) k x

noncomputable def fT2 (k x : ℝ) : ℝ := pk (1 * -(3 / 4) * (-(3 / 4) - 1)) (-(1 / 4)) (-(3 / 4) - 1 - 1) k x

/-- The temperature as a function of the specific volume. -/
noncomputable def fH (k x : ℝ) : ℝ := pk (3 / 5) (-(2 / 3)) (-(2 / 3)) k x

noncomputable def fH1 (k x : ℝ) : ℝ := pk (3 / 5 * -(2 / 3)) (-(2 / 3)) (-(2 / 3) - 1) k x

noncomputable def fH2 (k x : ℝ) : ℝ := pk (3 / 5 * -(2 / 3) * (-(2 / 3) - 1)) (-(2 / 3)) (-(2 / 3) - 1 - 1) k x

/-- The pressure as a function of the specific volume. -/
noncomputable def fP (k x : ℝ) : ℝ := pk (3 / 5) (-(2 / 3)) (-(5 / 3)) k x

noncomputable def fP1 (k x : ℝ) : ℝ := pk (3 / 5 * -(5 / 3)) (-(2 / 3)) (-(5 / 3) - 1) k x

noncomputable def fP2 (k x : ℝ) : ℝ := pk (3 / 5 * -(5 / 3) * (-(5 / 3) - 1)) (-(2 / 3)) (-(5 / 3) - 1 - 1) k x

theorem fS_deriv (k : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fS k) (fS1 k x) x := pk_deriv _ _ _ _ hx

theorem fS1_deriv (k : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fS1 k) (fS2 k x) x := pk_deriv _ _ _ _ hx

theorem fT_deriv (k : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fT k) (fT1 k x) x := pk_deriv _ _ _ _ hx

theorem fT1_deriv (k : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fT1 k) (fT2 k x) x := pk_deriv _ _ _ _ hx

theorem fH_deriv (k : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fH k) (fH1 k x) x := pk_deriv _ _ _ _ hx

theorem fH1_deriv (k : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fH1 k) (fH2 k x) x := pk_deriv _ _ _ _ hx

theorem fP_deriv (k : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fP k) (fP1 k x) x := pk_deriv _ _ _ _ hx

theorem fP1_deriv (k : ℝ) {x : ℝ} (hx : 0 < x) : HasDerivAt (fP1 k) (fP2 k x) x := pk_deriv _ _ _ _ hx

theorem mul_fT1 (k : ℝ) {x : ℝ} (hx : 0 < x) : x * fT1 k x = -(3 * fS1 k x) := by
  have h : x ^ (1 / 4 - 1 : ℝ) = x * x ^ (-(3 / 4) - 1 : ℝ) := by
    rw [← Real.rpow_one_add' hx.le (by norm_num)]; norm_num
  unfold fT1 fS1 pk
  rw [h]; ring

theorem fP1_fT {k x : ℝ} (hk : 0 < k) (hx : 0 < x) : fP1 k (fT k x) = -x ^ 2 := by
  unfold fP1 fT pk
  have h1 : (1 * k ^ (-(1 / 4) : ℝ) * x ^ (-(3 / 4) : ℝ)) ^ (-(5 / 3) - 1 : ℝ) = k ^ (2 / 3 : ℝ) * x ^ (2 : ℝ) := by
    rw [one_mul, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hk.le, ← Real.rpow_mul hx.le]
    norm_num
  rw [h1, Real.rpow_two, Real.rpow_neg hk.le]
  field_simp

theorem fH_div (k : ℝ) {x : ℝ} (hx : 0 < x) : fH k x / x = fP k x := by
  have h : x ^ (-(2 / 3) : ℝ) = x * x ^ (-(5 / 3) : ℝ) := by
    rw [← Real.rpow_one_add' hx.le (by norm_num)]; norm_num
  unfold fH fP pk
  rw [h]; field_simp

theorem mul_fH1 (k : ℝ) {x : ℝ} (hx : 0 < x) : fH1 k x = -(2 / 3) * (fH k x / x) := by
  rw [fH_div k hx]
  have h : (-(2 / 3) - 1 : ℝ) = -(5 / 3) := by norm_num
  unfold fH1 fP pk
  rw [h]; ring

theorem rpow_four_quarter {c : ℝ} (hc : 0 ≤ c) (e : ℝ) : (c ^ 4) ^ e = c ^ (4 * e) := by
  rw [← Real.rpow_natCast c 4, ← Real.rpow_mul hc]; norm_num

theorem fS_eq {k x : ℝ} (hk : 0 < k) (hx : 0 ≤ x) : fS k x = (x / k) ^ (1 / 4 : ℝ) := by
  unfold fS pk
  rw [Real.div_rpow hx hk.le, Real.rpow_neg hk.le]; field_simp

theorem fS_mass {k c : ℝ} (hk : 0 < k) (hc : 0 < c) : fS k (k * c ^ 4) = c := by
  rw [fS_eq hk (by positivity), mul_div_cancel_left₀ _ hk.ne', rpow_four_quarter hc.le]; norm_num

theorem fT_eq {k x : ℝ} (hk : 0 < k) (hx : 0 < x) : fT k x = (k * fS k x ^ 3)⁻¹ := by
  rw [fS_eq hk hx.le, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  unfold fT pk
  have h1 : (x / k) ^ (1 / 4 * ((3 : ℕ) : ℝ)) = x ^ (3 / 4 : ℝ) / k ^ (3 / 4 : ℝ) := by
    rw [Real.div_rpow hx.le hk.le]; norm_num
  have h2 : k * (x ^ (3 / 4 : ℝ) / k ^ (3 / 4 : ℝ)) = k ^ (1 / 4 : ℝ) * x ^ (3 / 4 : ℝ) := by
    have : k = k ^ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hk]; norm_num
    have hk' : k ^ (3 / 4 : ℝ) ≠ 0 := by positivity
    calc k * (x ^ (3 / 4 : ℝ) / k ^ (3 / 4 : ℝ))
        = (k ^ (1 / 4 : ℝ) * k ^ (3 / 4 : ℝ)) * (x ^ (3 / 4 : ℝ) / k ^ (3 / 4 : ℝ)) := by rw [← this]
      _ = _ := by field_simp
  rw [h1, h2, mul_inv, Real.rpow_neg hk.le, Real.rpow_neg hx.le, one_mul]

theorem fH_eq {k c : ℝ} (hk : 0 < k) (hc : 0 < c) : fH k (k * c ^ 3)⁻¹ = 3 / 5 * c ^ 2 := by
  unfold fH pk
  have h1 : ((k * c ^ 3)⁻¹) ^ (-(2 / 3) : ℝ) = k ^ (2 / 3 : ℝ) * c ^ 2 := by
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, Real.mul_rpow hk.le (by positivity),
      ← Real.rpow_natCast c 3, ← Real.rpow_mul hc.le]
    norm_num
  rw [h1, Real.rpow_neg hk.le]
  field_simp

theorem lip_of_deriv {f f' : ℝ → ℝ} {a b N : ℝ} (hf : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hN : ∀ x ∈ Icc a b, |f' x| ≤ N) {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) : |f x - f y| ≤ N * |x - y| := by
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := N)
    (fun z hz => (hf z hz).hasDerivWithinAt) (fun z hz => by simpa using hN z hz) hy hx
  simpa using this

/-- The bounds for the functions of one state on compact intervals. -/
structure FB (a b a' b' N k : ℝ) : Prop where
  T_lo : ∀ x ∈ Icc a b, 2 * a' ≤ fT k x
  T_hi : ∀ x ∈ Icc a b, fT k x ≤ b' / 2
  S_hi : ∀ x ∈ Icc a b, |fS k x| ≤ N
  S1_lo : ∀ x ∈ Icc a b, N⁻¹ ≤ fS1 k x
  S1_hi : ∀ x ∈ Icc a b, |fS1 k x| ≤ N
  S2_hi : ∀ x ∈ Icc a b, |fS2 k x| ≤ N
  T1_hi : ∀ x ∈ Icc a b, |fT1 k x| ≤ N
  T2_hi : ∀ x ∈ Icc a b, |fT2 k x| ≤ N
  H_lo : ∀ x ∈ Icc a' b', N⁻¹ ≤ fH k x
  H_hi : ∀ x ∈ Icc a' b', |fH k x| ≤ N
  H1_hi : ∀ x ∈ Icc a' b', |fH1 k x| ≤ N
  H2_hi : ∀ x ∈ Icc a' b', |fH2 k x| ≤ N
  P2_hi : ∀ x ∈ Icc a' b', |fP2 k x| ≤ N

theorem exists_FB {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ a' b' N : ℝ, 0 < a' ∧ a' ≤ 1 ∧ 1 ≤ b' ∧ 1 ≤ N ∧ ∀ k ∈ Icc a b, FB a b a' b' N k := by
  obtain ⟨n1, h1, H1⟩ := pk_lower ha ha hab hab one_pos (-(1 / 4)) (-(3 / 4))
  obtain ⟨n2, h2, H2⟩ := pk_bound ha ha hab hab 1 (-(1 / 4)) (-(3 / 4))
  have ha' : 0 < n1⁻¹ / 2 := by positivity
  have hn1 : n1⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hab' : n1⁻¹ / 2 ≤ 2 * n2 := by linarith
  obtain ⟨n3, h3, H3⟩ := pk_bound ha ha hab hab 1 (-(1 / 4)) (1 / 4)
  obtain ⟨n4, h4, H4⟩ := pk_lower ha ha hab hab (show (0 : ℝ) < 1 * (1 / 4) by norm_num) (-(1 / 4)) (1 / 4 - 1)
  obtain ⟨n5, h5, H5⟩ := pk_bound ha ha hab hab (1 * (1 / 4)) (-(1 / 4)) (1 / 4 - 1)
  obtain ⟨n6, h6, H6⟩ := pk_bound ha ha hab hab (1 * (1 / 4) * (1 / 4 - 1)) (-(1 / 4)) (1 / 4 - 1 - 1)
  obtain ⟨n7, h7, H7⟩ := pk_bound ha ha hab hab (1 * -(3 / 4)) (-(1 / 4)) (-(3 / 4) - 1)
  obtain ⟨n8, h8, H8⟩ := pk_bound ha ha hab hab (1 * -(3 / 4) * (-(3 / 4) - 1)) (-(1 / 4)) (-(3 / 4) - 1 - 1)
  obtain ⟨n9, h9, H9⟩ := pk_lower ha ha' hab hab' (show (0 : ℝ) < 3 / 5 by norm_num) (-(2 / 3)) (-(2 / 3))
  obtain ⟨m1, k1, K1⟩ := pk_bound ha ha' hab hab' (3 / 5) (-(2 / 3)) (-(2 / 3))
  obtain ⟨m2, k2, K2⟩ := pk_bound ha ha' hab hab' (3 / 5 * -(2 / 3)) (-(2 / 3)) (-(2 / 3) - 1)
  obtain ⟨m3, k3, K3⟩ := pk_bound ha ha' hab hab' (3 / 5 * -(2 / 3) * (-(2 / 3) - 1)) (-(2 / 3)) (-(2 / 3) - 1 - 1)
  obtain ⟨m4, k4, K4⟩ := pk_bound ha ha' hab hab' (3 / 5 * -(5 / 3) * (-(5 / 3) - 1)) (-(2 / 3)) (-(5 / 3) - 1 - 1)
  refine ⟨n1⁻¹ / 2, 2 * n2, n3 + n4 + n5 + n6 + n7 + n8 + n9 + m1 + m2 + m3 + m4, ha', by linarith, by linarith,
    by linarith, fun k hk => ?_⟩
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx => (H3 k hk x hx).trans (by linarith), fun x hx => ?_,
    fun x hx => (H5 k hk x hx).trans (by linarith), fun x hx => (H6 k hk x hx).trans (by linarith),
    fun x hx => (H7 k hk x hx).trans (by linarith), fun x hx => (H8 k hk x hx).trans (by linarith),
    fun x hx => ?_, fun x hx => (K1 k hk x hx).trans (by linarith), fun x hx => (K2 k hk x hx).trans (by linarith),
    fun x hx => (K3 k hk x hx).trans (by linarith), fun x hx => (K4 k hk x hx).trans (by linarith)⟩
  · have := H1 k hk x hx
    unfold fT; linarith
  · have := (le_abs_self _).trans (H2 k hk x hx)
    unfold fT; linarith
  · refine le_trans ?_ (H4 k hk x hx)
    exact inv_anti₀ (by linarith) (by linarith)
  · refine le_trans ?_ (H9 k hk x hx)
    exact inv_anti₀ (by linarith) (by linarith)

/-! ### Functions of one wave -/

theorem abs_le_of {x y : ℝ} (h : |x| ≤ y) : 0 ≤ y := (abs_nonneg x).trans h

theorem second_alg {g1 g2 w p q N b : ℝ} (h1 : |g1| ≤ N) (h2 : |g2| ≤ N) (hw : |w| ≤ b) :
    |g2 * -(w * p) * -(w * p) + g1 * (2 * w * p ^ 2 + w ^ 2 * q)| + |g2 * -(w * p) * p + g1 * -(p ^ 2 + w * q)| +
      |g2 * p * p + g1 * q| ≤ 3 * N * (1 + b) ^ 2 * (p ^ 2 + |q|) := by
  have hN := abs_le_of h1
  have hb := abs_le_of hw
  have hq := abs_nonneg q
  have hp := sq_nonneg p
  have t1 : |g2 * -(w * p) * -(w * p) + g1 * (2 * w * p ^ 2 + w ^ 2 * q)| ≤
      N * (b ^ 2 * p ^ 2) + N * (2 * b * p ^ 2 + b ^ 2 * |q|) := by
    have e : g2 * -(w * p) * -(w * p) = g2 * (w ^ 2 * p ^ 2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hp]; gcongr
    · rw [abs_mul]
      refine mul_le_mul h1 ?_ (abs_nonneg _) hN
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_two]; gcongr
      · rw [abs_mul, abs_pow]; gcongr
  have t2 : |g2 * -(w * p) * p + g1 * -(p ^ 2 + w * q)| ≤ N * (b * p ^ 2) + N * (p ^ 2 + b * |q|) := by
    have e : g2 * -(w * p) * p = g2 * -(w * p ^ 2) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hp]; gcongr
    · rw [abs_mul, abs_neg]
      refine mul_le_mul h1 ?_ (abs_nonneg _) hN
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_of_nonneg hp]
      · rw [abs_mul]; gcongr
  have t3 : |g2 * p * p + g1 * q| ≤ N * p ^ 2 + N * |q| := by
    have e : g2 * p * p = g2 * p ^ 2 := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hp]; gcongr
    · rw [abs_mul]; gcongr
  have hNp : 0 ≤ N * p ^ 2 := by positivity
  have hNq : 0 ≤ N * |q| := by positivity
  have hNpb : 0 ≤ N * p ^ 2 * b := by positivity
  have hNqb : 0 ≤ N * |q| * b := by positivity
  have hNpb2 : 0 ≤ N * p ^ 2 * b ^ 2 := by positivity
  have hNqb2 : 0 ≤ N * |q| * b ^ 2 := by positivity
  nlinarith

theorem Wv.comp_D2 {C : ℝ → ℝ} {M ε wm wp : ℝ} {w p q : ℝ → ℝ → ℝ} (h : Wv C M ε wm wp w p q) {g g' g'' : ℝ → ℝ}
    {b N : ℝ} (hw : ∀ t > 0, ∀ y, |w t y| ≤ b) (hg : ∀ t > 0, ∀ y, HasDerivAt g (g' (w t y)) (w t y))
    (hg' : ∀ t > 0, ∀ y, HasDerivAt g' (g'' (w t y)) (w t y)) (h1 : ∀ t > 0, ∀ y, |g' (w t y)| ≤ N)
    (h2 : ∀ t > 0, ∀ y, |g'' (w t y)| ≤ N) :
    ∃ ftt fty fyy : ℝ → ℝ → ℝ, D2 0 (fun t y => g (w t y)) (fun t y => g' (w t y) * -(w t y * p t y))
      (fun t y => g' (w t y) * p t y) ftt fty fyy ∧
      ∀ t > 0, ∀ y, |ftt t y| + |fty t y| + |fyy t y| ≤ 3 * N * (1 + b) ^ 2 * (p t y ^ 2 + |q t y|) :=
  ⟨_, _, _, h.d2.comp hg hg', fun t ht y => second_alg (h1 t ht y) (h2 t ht y) (hw t ht y)⟩

/-! ### The sum of the two waves -/

theorem neg_comp {f : ℝ → ℝ} {d x : ℝ} (h : HasDerivAt f d (-x)) : HasDerivAt (fun x => f (-x)) (-d) x := by
  have := h.comp x (hasDerivAt_neg x)
  simpa [Function.comp_def] using this

section defs

variable (k xm u0 : ℝ) (w₁ p₁ w₃ p₃ : ℝ → ℝ → ℝ) (t y : ℝ)

noncomputable def tb : ℝ := 1 * fT k (-w₁ t y) + 1 * fT k (w₃ t y) + -fT k xm

noncomputable def ub : ℝ := -3 * fS k (-w₁ t y) + 3 * fS k (w₃ t y) + u0

noncomputable def hbar : ℝ := fH k (tb k xm w₁ w₃ t y)

noncomputable def tbt : ℝ := 1 * (-fT1 k (-w₁ t y) * -(w₁ t y * p₁ t y)) + 1 * (fT1 k (w₃ t y) * -(w₃ t y * p₃ t y))

noncomputable def tby : ℝ := 1 * (-fT1 k (-w₁ t y) * p₁ t y) + 1 * (fT1 k (w₃ t y) * p₃ t y)

noncomputable def ubt : ℝ := -3 * (-fS1 k (-w₁ t y) * -(w₁ t y * p₁ t y)) + 3 * (fS1 k (w₃ t y) * -(w₃ t y * p₃ t y))

noncomputable def uby : ℝ := -3 * (-fS1 k (-w₁ t y) * p₁ t y) + 3 * (fS1 k (w₃ t y) * p₃ t y)

end defs

/-- The data of the two waves. -/
structure Par (C : ℝ → ℝ) (M ε a b a' b' N k xL xm xR s₀ : ℝ) (w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ) : Prop where
  ha : 0 < a
  ha1 : a ≤ 1
  hb : 1 ≤ b
  hM : 1 ≤ M
  hε : 0 < ε
  ha' : 0 < a'
  hb' : 1 ≤ b'
  hN : 1 ≤ N
  hk : k ∈ Icc a b
  hL : xL ≤ b
  hR : xR ≤ b
  hm : a ≤ xm
  mL : xm ≤ xL
  mR : xm ≤ xR
  fb : FB a b a' b' N k
  W1 : Wv C M ε (-xL) (-xm) w₁ p₁ q₁
  W3 : Wv C M ε xm xR w₃ p₃ q₃
  hs : 0 < s₀
  box : ∀ t > s₀, ∀ y, tb k xm w₁ w₃ t y ∈ Icc a' b'

namespace Par

variable {C : ℝ → ℝ} {M ε a b a' b' N k xL xm xR s₀ : ℝ} {w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ}
  (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃)
include H

theorem m1 {t : ℝ} (ht : 0 < t) (y : ℝ) : -w₁ t y ∈ Icc a b :=
  ⟨by linarith [H.W1.hi t ht y, H.hm], by linarith [H.W1.lo t ht y, H.hL]⟩

theorem m3 {t : ℝ} (ht : 0 < t) (y : ℝ) : w₃ t y ∈ Icc a b :=
  ⟨by linarith [H.W3.lo t ht y, H.hm], by linarith [H.W3.hi t ht y, H.hR]⟩

theorem mm : xm ∈ Icc a b := ⟨H.hm, H.mL.trans H.hL⟩

theorem pos1 {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 < -w₁ t y := lt_of_lt_of_le H.ha (H.m1 ht y).1

theorem pos3 {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 < w₃ t y := lt_of_lt_of_le H.ha (H.m3 ht y).1

theorem abs1 {t : ℝ} (ht : 0 < t) (y : ℝ) : |w₁ t y| ≤ b := by
  rw [← abs_neg, abs_of_pos (H.pos1 ht y)]; exact (H.m1 ht y).2

theorem abs3 {t : ℝ} (ht : 0 < t) (y : ℝ) : |w₃ t y| ≤ b := by
  rw [abs_of_pos (H.pos3 ht y)]; exact (H.m3 ht y).2

theorem T_deriv : ∀ x ∈ Icc a b, HasDerivAt (fT k) (fT1 k x) x := fun _ hx => fT_deriv k (lt_of_lt_of_le H.ha hx.1)

theorem tb_D2 : ∃ ftt fty fyy : ℝ → ℝ → ℝ, D2 0 (tb k xm w₁ w₃) (tbt k w₁ p₁ w₃ p₃) (tby k w₁ p₁ w₃ p₃) ftt fty fyy ∧
    ∀ t > 0, ∀ y, |ftt t y| + |fty t y| + |fyy t y| ≤
      3 * N * (1 + b) ^ 2 * ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)) := by
  obtain ⟨f1, f2, f3, hf, bf⟩ := H.W1.comp_D2 (g := fun x => fT k (-x)) (g' := fun x => -fT1 k (-x))
    (g'' := fun x => fT2 k (-x)) (b := b) (N := N) (fun t ht y => H.abs1 ht y)
    (fun t ht y => neg_comp (fT_deriv k (H.pos1 ht y)))
    (fun t ht y => by simpa using (neg_comp (fT1_deriv k (H.pos1 ht y))).fun_neg)
    (fun t ht y => by rw [abs_neg]; exact H.fb.T1_hi _ (H.m1 ht y)) (fun t ht y => H.fb.T2_hi _ (H.m1 ht y))
  obtain ⟨g1, g2, g3, hg, bg⟩ := H.W3.comp_D2 (g := fT k) (g' := fT1 k)
    (g'' := fT2 k) (b := b) (N := N) (fun t ht y => H.abs3 ht y)
    (fun t ht y => fT_deriv k (H.pos3 ht y)) (fun t ht y => fT1_deriv k (H.pos3 ht y))
    (fun t ht y => H.fb.T1_hi _ (H.m3 ht y)) (fun t ht y => H.fb.T2_hi _ (H.m3 ht y))
  refine ⟨_, _, _, hf.lin hg 1 1 (-fT k xm), fun t ht y => ?_⟩
  have h1 := bf t ht y
  have h2 := bg t ht y
  simp only [one_mul]
  have a1 := abs_add_le (f1 t y) (g1 t y)
  have a2 := abs_add_le (f2 t y) (g2 t y)
  have a3 := abs_add_le (f3 t y) (g3 t y)
  linarith

theorem ub_D2 (u0 : ℝ) : ∃ ftt fty fyy : ℝ → ℝ → ℝ,
    D2 0 (ub k u0 w₁ w₃) (ubt k w₁ p₁ w₃ p₃) (uby k w₁ p₁ w₃ p₃) ftt fty fyy ∧
    ∀ t > 0, ∀ y, |ftt t y| + |fty t y| + |fyy t y| ≤
      9 * N * (1 + b) ^ 2 * ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)) := by
  obtain ⟨f1, f2, f3, hf, bf⟩ := H.W1.comp_D2 (g := fun x => fS k (-x)) (g' := fun x => -fS1 k (-x))
    (g'' := fun x => fS2 k (-x)) (b := b) (N := N) (fun t ht y => H.abs1 ht y)
    (fun t ht y => neg_comp (fS_deriv k (H.pos1 ht y)))
    (fun t ht y => by simpa using (neg_comp (fS1_deriv k (H.pos1 ht y))).fun_neg)
    (fun t ht y => by rw [abs_neg]; exact H.fb.S1_hi _ (H.m1 ht y)) (fun t ht y => H.fb.S2_hi _ (H.m1 ht y))
  obtain ⟨g1, g2, g3, hg, bg⟩ := H.W3.comp_D2 (g := fS k) (g' := fS1 k)
    (g'' := fS2 k) (b := b) (N := N) (fun t ht y => H.abs3 ht y)
    (fun t ht y => fS_deriv k (H.pos3 ht y)) (fun t ht y => fS1_deriv k (H.pos3 ht y))
    (fun t ht y => H.fb.S1_hi _ (H.m3 ht y)) (fun t ht y => H.fb.S2_hi _ (H.m3 ht y))
  refine ⟨_, _, _, hf.lin hg (-3) 3 u0, fun t ht y => ?_⟩
  have h1 := bf t ht y
  have h2 := bg t ht y
  have aux : ∀ u v : ℝ, |-3 * u + 3 * v| ≤ 3 * |u| + 3 * |v| := fun u v => by
    refine (abs_add_le _ _).trans (le_of_eq ?_)
    rw [abs_mul, abs_mul]; norm_num
  have a1 := aux (f1 t y) (g1 t y)
  have a2 := aux (f2 t y) (g2 t y)
  have a3 := aux (f3 t y) (g3 t y)
  linarith

theorem tbt_eq {t : ℝ} (ht : 0 < t) (y : ℝ) : tbt k w₁ p₁ w₃ p₃ t y = uby k w₁ p₁ w₃ p₃ t y := by
  have h1 := mul_fT1 k (H.pos1 ht y)
  have h3 := mul_fT1 k (H.pos3 ht y)
  unfold tbt uby
  linear_combination (-p₁ t y) * h1 - p₃ t y * h3

theorem ubt_eq {t : ℝ} (ht : 0 < t) (y : ℝ) : ubt k w₁ p₁ w₃ p₃ t y =
    w₁ t y ^ 2 * (-fT1 k (-w₁ t y) * p₁ t y) + w₃ t y ^ 2 * (fT1 k (w₃ t y) * p₃ t y) := by
  have h1 := mul_fT1 k (H.pos1 ht y)
  have h3 := mul_fT1 k (H.pos3 ht y)
  unfold ubt
  linear_combination (-(w₁ t y * p₁ t y)) * h1 - (w₃ t y * p₃ t y) * h3

theorem b0 : 0 < b := by linarith [H.hb]

theorem N0 : 0 < N := by linarith [H.hN]

theorem tby_abs {t : ℝ} (ht : 0 < t) (y : ℝ) : |tby k w₁ p₁ w₃ p₃ t y| ≤ N * (p₁ t y + p₃ t y) := by
  have h1 := H.fb.T1_hi _ (H.m1 ht y)
  have h3 := H.fb.T1_hi _ (H.m3 ht y)
  have e1 := H.W1.p0 t ht y
  have e3 := H.W3.p0 t ht y
  unfold tby
  rw [one_mul, one_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg e1, abs_of_nonneg e3, mul_add]
  gcongr

theorem uby_hi {t : ℝ} (ht : 0 < t) (y : ℝ) : uby k w₁ p₁ w₃ p₃ t y ≤ 3 * N * (p₁ t y + p₃ t y) := by
  have h1 := (le_abs_self _).trans (H.fb.S1_hi _ (H.m1 ht y))
  have h3 := (le_abs_self _).trans (H.fb.S1_hi _ (H.m3 ht y))
  have e1 := H.W1.p0 t ht y
  have e3 := H.W3.p0 t ht y
  have g1 := mul_le_mul_of_nonneg_right h1 e1
  have g3 := mul_le_mul_of_nonneg_right h3 e3
  unfold uby
  linarith

theorem uby_lo {t : ℝ} (ht : 0 < t) (y : ℝ) : 3 * N⁻¹ * (p₁ t y + p₃ t y) ≤ uby k w₁ p₁ w₃ p₃ t y := by
  have h1 := H.fb.S1_lo _ (H.m1 ht y)
  have h3 := H.fb.S1_lo _ (H.m3 ht y)
  have e1 := H.W1.p0 t ht y
  have e3 := H.W3.p0 t ht y
  have g1 := mul_le_mul_of_nonneg_right h1 e1
  have g3 := mul_le_mul_of_nonneg_right h3 e3
  unfold uby
  linarith

theorem P0 {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 ≤ p₁ t y + p₃ t y := add_nonneg (H.W1.p0 t ht y) (H.W3.p0 t ht y)

theorem uby_nonneg {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 ≤ uby k w₁ p₁ w₃ p₃ t y := by
  refine le_trans ?_ (H.uby_lo ht y)
  have := H.P0 ht y
  have := H.N0
  positivity

theorem P_le_uby {t : ℝ} (ht : 0 < t) (y : ℝ) : p₁ t y + p₃ t y ≤ N * uby k w₁ p₁ w₃ p₃ t y := by
  have h1 := H.uby_lo ht y
  have h0 := H.P0 ht y
  have hN := H.N0
  have h2 := mul_le_mul_of_nonneg_left h1 hN.le
  have h3 : N * (3 * N⁻¹ * (p₁ t y + p₃ t y)) = 3 * (p₁ t y + p₃ t y) := by field_simp
  linarith

theorem tbt_abs {t : ℝ} (ht : 0 < t) (y : ℝ) : |tbt k w₁ p₁ w₃ p₃ t y| ≤ 3 * N * (p₁ t y + p₃ t y) := by
  rw [H.tbt_eq ht, abs_of_nonneg (H.uby_nonneg ht y)]; exact H.uby_hi ht y

theorem tpos {t : ℝ} (ht : s₀ < t) : 0 < t := H.hs.trans ht

theorem tbpos {t : ℝ} (ht : s₀ < t) (y : ℝ) : 0 < tb k xm w₁ w₃ t y := lt_of_lt_of_le H.ha' (H.box t ht y).1

theorem hb_D2 : ∃ ftt fty fyy : ℝ → ℝ → ℝ, D2 s₀ (hbar k xm w₁ w₃)
      (fun t y => fH1 k (tb k xm w₁ w₃ t y) * tbt k w₁ p₁ w₃ p₃ t y)
      (fun t y => fH1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y) ftt fty fyy ∧
    ∀ t > s₀, ∀ y, |ftt t y| + |fty t y| + |fyy t y| ≤
      57 * N ^ 3 * (1 + b) ^ 2 * ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)) := by
  obtain ⟨f1, f2, f3, hf, bf⟩ := H.tb_D2
  refine ⟨_, _, _, (hf.mono H.hs.le).comp (g := fH k) (g' := fH1 k) (g'' := fH2 k)
    (fun t ht y => fH_deriv k (H.tbpos ht y)) (fun t ht y => fH1_deriv k (H.tbpos ht y)), fun t ht y => ?_⟩
  have h1 := H.fb.H1_hi _ (H.box t ht y)
  have h2 := H.fb.H2_hi _ (H.box t ht y)
  have ht0 := H.tpos ht
  have h3 := bf t ht0 y
  have a1 := H.tbt_abs ht0 y
  have a2 : |tby k w₁ p₁ w₃ p₃ t y| ≤ 3 * N * (p₁ t y + p₃ t y) := by
    refine (H.tby_abs ht0 y).trans ?_
    have := mul_nonneg H.N0.le (H.P0 ht0 y)
    linarith
  have hP := H.P0 ht0 y
  have hN := H.N0
  have hN1 := H.hN
  have hb1 := H.hb
  set P := p₁ t y + p₃ t y with hPd
  set c1 := tbt k w₁ p₁ w₃ p₃ t y
  set c2 := tby k w₁ p₁ w₃ p₃ t y
  set θ1 := fH1 k (tb k xm w₁ w₃ t y)
  set θ2 := fH2 k (tb k xm w₁ w₃ t y)
  have aux : ∀ x z r : ℝ, |x| ≤ 3 * N * P → |z| ≤ 3 * N * P →
      |θ2 * x * z + θ1 * r| ≤ N * (3 * N * P) * (3 * N * P) + N * |r| := by
    intro x z r hx hz
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul]; gcongr
    · rw [abs_mul]; gcongr
  have b1 := aux c1 c1 (f1 t y) a1 a1
  have b2 := aux c1 c2 (f2 t y) a1 a2
  have b3 := aux c2 c2 (f3 t y) a2 a2
  set D := (p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|) with hD
  have hD0 : 0 ≤ D := by positivity
  have hPD : P ^ 2 ≤ 2 * D := by
    have := sq_nonneg (p₁ t y - p₃ t y)
    have := abs_nonneg (q₁ t y)
    have := abs_nonneg (q₃ t y)
    rw [hD, hPd]; nlinarith
  have hsum : |θ2 * c1 * c1 + θ1 * f1 t y| + |θ2 * c1 * c2 + θ1 * f2 t y| + |θ2 * c2 * c2 + θ1 * f3 t y| ≤
      27 * N ^ 3 * P ^ 2 + N * (3 * N * (1 + b) ^ 2 * D) := by
    have := mul_le_mul_of_nonneg_left h3 hN.le
    nlinarith
  refine hsum.trans ?_
  have c1' : 27 * N ^ 3 * P ^ 2 ≤ 27 * N ^ 3 * (2 * D) := by gcongr
  have c2' : N ^ 3 * D ≤ N ^ 3 * D * (1 + b) ^ 2 := le_mul_of_one_le_right (by positivity) (by nlinarith)
  have c3' : N ^ 2 * (1 + b) ^ 2 * D ≤ N ^ 3 * (1 + b) ^ 2 * D := by
    have : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
    gcongr
  nlinarith

/-- The pressure. -/
theorem pres_deriv {t : ℝ} (ht : s₀ < t) (y : ℝ) :
    HasDerivAt (fun y => hbar k xm w₁ w₃ t y / tb k xm w₁ w₃ t y)
      (fP1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y) y := by
  have e : (fun y => hbar k xm w₁ w₃ t y / tb k xm w₁ w₃ t y) = fun y => fP k (tb k xm w₁ w₃ t y) :=
    funext fun z => fH_div k (H.tbpos ht z)
  rw [e]
  obtain ⟨f1, f2, f3, hf, -⟩ := H.tb_D2
  exact (fP_deriv k (H.tbpos ht y)).comp y (hf.hy t (H.tpos ht) y)

theorem r0_le {t : ℝ} (ht : s₀ < t) (y : ℝ) :
    |ubt k w₁ p₁ w₃ p₃ t y + fP1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y| ≤
      N ^ 3 * (p₁ t y * (w₃ t y - xm) + p₃ t y * (-xm - w₁ t y)) := by
  have ht0 := H.tpos ht
  have hN := H.N0
  have k0 : 0 < k := lt_of_lt_of_le H.ha H.hk.1
  have m1 := H.m1 ht0 y
  have m3 := H.m3 ht0 y
  have mm := H.mm
  have x1 := H.pos1 ht0 y
  have x3 := H.pos3 ht0 y
  have hP : ∀ x ∈ Icc a' b', HasDerivAt (fP1 k) (fP2 k x) x := fun x hx => fP1_deriv k (lt_of_lt_of_le H.ha' hx.1)
  have hb'0 : 0 < b' := by linarith [H.hb']
  have T1m : fT k (-w₁ t y) ∈ Icc a' b' := ⟨by linarith [H.fb.T_lo _ m1, H.ha'], by linarith [H.fb.T_hi _ m1]⟩
  have T3m : fT k (w₃ t y) ∈ Icc a' b' := ⟨by linarith [H.fb.T_lo _ m3, H.ha'], by linarith [H.fb.T_hi _ m3]⟩
  have l1 := lip_of_deriv hP H.fb.P2_hi (H.box t ht y) T1m
  have l3 := lip_of_deriv hP H.fb.P2_hi (H.box t ht y) T3m
  have d1 : tb k xm w₁ w₃ t y - fT k (-w₁ t y) = fT k (w₃ t y) - fT k xm := by unfold tb; ring
  have d3 : tb k xm w₁ w₃ t y - fT k (w₃ t y) = fT k (-w₁ t y) - fT k xm := by unfold tb; ring
  have g1 := lip_of_deriv H.T_deriv H.fb.T1_hi m1 mm
  have g3 := lip_of_deriv H.T_deriv H.fb.T1_hi m3 mm
  have h3 : 0 ≤ w₃ t y - xm := by linarith [H.W3.lo t ht0 y]
  have h1 : 0 ≤ -w₁ t y - xm := by linarith [H.W1.hi t ht0 y]
  rw [abs_of_nonneg h1] at g1
  rw [abs_of_nonneg h3] at g3
  rw [d1] at l1
  rw [d3] at l3
  have l1' : |fP1 k (tb k xm w₁ w₃ t y) - fP1 k (fT k (-w₁ t y))| ≤ N * (N * (w₃ t y - xm)) :=
    l1.trans (mul_le_mul_of_nonneg_left g3 hN.le)
  have l3' : |fP1 k (tb k xm w₁ w₃ t y) - fP1 k (fT k (w₃ t y))| ≤ N * (N * (-w₁ t y - xm)) :=
    l3.trans (mul_le_mul_of_nonneg_left g1 hN.le)
  rw [fP1_fT k0 x1] at l1'
  rw [fP1_fT k0 x3] at l3'
  have e : ubt k w₁ p₁ w₃ p₃ t y + fP1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y =
      (fP1 k (tb k xm w₁ w₃ t y) - -(-w₁ t y) ^ 2) * (-fT1 k (-w₁ t y) * p₁ t y) +
      (fP1 k (tb k xm w₁ w₃ t y) - -w₃ t y ^ 2) * (fT1 k (w₃ t y) * p₃ t y) := by
    rw [H.ubt_eq ht0]; unfold tby; ring
  rw [e]
  have e1 := H.W1.p0 t ht0 y
  have e3 := H.W3.p0 t ht0 y
  have t1 := H.fb.T1_hi _ m1
  have t3 := H.fb.T1_hi _ m3
  calc _ ≤ N * (N * (w₃ t y - xm)) * (N * p₁ t y) + N * (N * (-w₁ t y - xm)) * (N * p₃ t y) := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg e1]; gcongr
        · rw [abs_mul, abs_mul, abs_of_nonneg e3]; gcongr
    _ = _ := by ring

/-- The two waves are apart. -/
theorem apart3 {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : y ≤ 0) :
    w₃ t y - xm ≤ M / (a * (ε * t)) ∧ p₃ t y ≤ M / a ^ 2 * (1 / (ε * (t ^ 2 + y ^ 2))) := by
  have ha := H.ha
  have hε := H.hε
  have hM : 0 < M := by linarith [H.hM]
  have hxm : 0 < xm := lt_of_lt_of_le ha H.hm
  obtain ⟨h1, h2⟩ := H.W3.sideR hxm t ht y hy
  have hy' : 0 ≤ -y := by linarith
  have h3 : a * t ≤ -y + xm * t := by nlinarith [mul_le_mul_of_nonneg_right H.hm ht.le]
  have h4 : 0 < a * t := by positivity
  constructor
  · refine h1.trans ?_
    calc M / (ε * (-y + xm * t)) ≤ M / (ε * (a * t)) := by gcongr
      _ = _ := by ring
  · refine h2.trans ?_
    have h5 : a ^ 2 * (t ^ 2 + y ^ 2) ≤ (-y + xm * t) ^ 2 := by
      have h6 : (-y + a * t) ^ 2 ≤ (-y + xm * t) ^ 2 := by
        have := mul_le_mul_of_nonneg_right H.hm ht.le
        have : 0 ≤ -y + a * t := by linarith
        gcongr
      have h7 : a ^ 2 * y ^ 2 ≤ y ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [H.ha1])
      nlinarith [mul_nonneg hy' h4.le]
    calc M / (ε * (-y + xm * t) ^ 2) ≤ M / (ε * (a ^ 2 * (t ^ 2 + y ^ 2))) := by gcongr
      _ = _ := by field_simp

theorem apart1 {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : 0 ≤ y) :
    -xm - w₁ t y ≤ M / (a * (ε * t)) ∧ p₁ t y ≤ M / a ^ 2 * (1 / (ε * (t ^ 2 + y ^ 2))) := by
  have ha := H.ha
  have hε := H.hε
  have hM : 0 < M := by linarith [H.hM]
  have hxm : 0 < xm := lt_of_lt_of_le ha H.hm
  obtain ⟨h1, h2⟩ := H.W1.sideL (by linarith) t ht y hy
  rw [neg_neg] at h1 h2
  have h3 : a * t ≤ y + xm * t := by nlinarith [mul_le_mul_of_nonneg_right H.hm ht.le]
  have h4 : 0 < a * t := by positivity
  constructor
  · refine h1.trans ?_
    calc M / (ε * (y + xm * t)) ≤ M / (ε * (a * t)) := by gcongr
      _ = _ := by ring
  · refine h2.trans ?_
    have h5 : a ^ 2 * (t ^ 2 + y ^ 2) ≤ (y + xm * t) ^ 2 := by
      have h6 : (y + a * t) ^ 2 ≤ (y + xm * t) ^ 2 := by
        have := mul_le_mul_of_nonneg_right H.hm ht.le
        have : 0 ≤ y + a * t := by linarith
        gcongr
      have h7 : a ^ 2 * y ^ 2 ≤ y ^ 2 := mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [H.ha1])
      nlinarith [mul_nonneg hy h4.le]
    calc M / (ε * (y + xm * t) ^ 2) ≤ M / (ε * (a ^ 2 * (t ^ 2 + y ^ 2))) := by gcongr
      _ = _ := by field_simp

theorem E_le {t : ℝ} (ht : 0 < t) (y : ℝ) : p₁ t y * (w₃ t y - xm) + p₃ t y * (-xm - w₁ t y) ≤
    b * M / a ^ 2 * ((p₁ t y + p₃ t y) / (ε * t) + 1 / (ε * (t ^ 2 + y ^ 2))) := by
  have ha := H.ha
  have hε := H.hε
  have hM : 0 < M := by linarith [H.hM]
  have hb := H.b0
  have e1 := H.W1.p0 t ht y
  have e3 := H.W3.p0 t ht y
  have h3 : 0 ≤ w₃ t y - xm := by linarith [H.W3.lo t ht y]
  have h1 : 0 ≤ -xm - w₁ t y := by linarith [H.W1.hi t ht y]
  have h3' : w₃ t y - xm ≤ b := by linarith [(H.m3 ht y).2, H.mm.1]
  have h1' : -xm - w₁ t y ≤ b := by linarith [(H.m1 ht y).2, H.mm.1]
  have hc : M / (a * (ε * t)) ≤ b * M / a ^ 2 * (1 / (ε * t)) := by
    have : M / (a * (ε * t)) = (a * M) / a ^ 2 * (1 / (ε * t)) := by field_simp
    rw [this]
    have : a ≤ b := by linarith [H.ha1, H.hb]
    gcongr
  have hpos : 0 < ε * (t ^ 2 + y ^ 2) := by positivity
  rcases le_total y 0 with hy | hy
  · obtain ⟨g1, g2⟩ := H.apart3 ht hy
    calc p₁ t y * (w₃ t y - xm) + p₃ t y * (-xm - w₁ t y)
        ≤ p₁ t y * (b * M / a ^ 2 * (1 / (ε * t))) + M / a ^ 2 * (1 / (ε * (t ^ 2 + y ^ 2))) * b := by
          gcongr; exact g1.trans hc
      _ = b * M / a ^ 2 * (p₁ t y / (ε * t) + 1 / (ε * (t ^ 2 + y ^ 2))) := by ring
      _ ≤ _ := by gcongr; linarith
  · obtain ⟨g1, g2⟩ := H.apart1 ht hy
    calc p₁ t y * (w₃ t y - xm) + p₃ t y * (-xm - w₁ t y)
        ≤ M / a ^ 2 * (1 / (ε * (t ^ 2 + y ^ 2))) * b + p₃ t y * (b * M / a ^ 2 * (1 / (ε * t))) := by
          gcongr; exact g1.trans hc
      _ = b * M / a ^ 2 * (p₃ t y / (ε * t) + 1 / (ε * (t ^ 2 + y ^ 2))) := by ring
      _ ≤ _ := by gcongr; linarith

theorem E_le' {t : ℝ} (ht : 0 < t) (y : ℝ) : p₁ t y * (w₃ t y - xm) + p₃ t y * (-xm - w₁ t y) ≤
    b * (p₁ t y + p₃ t y) := by
  have e1 := H.W1.p0 t ht y
  have e3 := H.W3.p0 t ht y
  have h3' : w₃ t y - xm ≤ b := by linarith [(H.m3 ht y).2, H.mm.1, H.ha]
  have h1' : -xm - w₁ t y ≤ b := by linarith [(H.m1 ht y).2, H.mm.1, H.ha]
  nlinarith [mul_le_mul_of_nonneg_left h3' e1, mul_le_mul_of_nonneg_left h1' e3]

end Par

/-! ### Measurability of functions that are cut off at a time -/

/-- `f` for `t > s₀` and zero before. -/
noncomputable def cut (s₀ : ℝ) (f : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ := if s₀ < t then f t y else 0

theorem cut_of {s₀ t : ℝ} (ht : s₀ < t) (f : ℝ → ℝ → ℝ) (y : ℝ) : cut s₀ f t y = f t y := if_pos ht

theorem cut_meas {s₀ : ℝ} {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Ioi s₀ ×ˢ univ)) :
    Measurable (Function.uncurry (cut s₀ f)) := by
  classical
  have h := hf.measurable_piecewise (g := fun _ => (0 : ℝ)) continuousOn_const (measurableSet_Ioi.prod MeasurableSet.univ)
  convert h using 1
  funext ⟨t, y⟩
  by_cases ht : s₀ < t
  · simp [Function.uncurry, cut, ht, Set.piecewise]
  · simp [Function.uncurry, cut, ht, Set.piecewise]

/-! ### Integrals -/

theorem time_pow {e t₀ T : ℝ} (he : e < -1) (ht₀ : 0 < t₀) :
    (∫⁻ t in Icc t₀ T, ENNReal.ofReal (t ^ e)) ≤ ENNReal.ofReal (t₀ ^ (e + 1) / (-(e + 1))) := by
  have h1 := integrableOn_Ioi_rpow_of_lt he ht₀
  have h2 := integral_Ioi_rpow_of_lt he ht₀
  calc (∫⁻ t in Icc t₀ T, ENNReal.ofReal (t ^ e)) ≤ ∫⁻ t in Ici t₀, ENNReal.ofReal (t ^ e) :=
        lintegral_mono_set Icc_subset_Ici_self
    _ = ∫⁻ t in Ioi t₀, ENNReal.ofReal (t ^ e) := setLIntegral_congr Ioi_ae_eq_Ici.symm
    _ = ENNReal.ofReal (∫ t in Ioi t₀, t ^ e) := by
        rw [ofReal_integral_eq_lintegral_ofReal h1]
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        exact Real.rpow_nonneg (ht₀.trans ht).le _
    _ = _ := by rw [h2]; congr 1; rw [div_neg, neg_div]

theorem mink2 {l : ℝ} (hl : 1 ≤ l) {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ y, (f y + g y) ^ l) ^ (1 / l) ≤ (∫⁻ y, f y ^ l) ^ (1 / l) + (∫⁻ y, g y ^ l) ^ (1 / l) :=
  ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable hl

theorem norm_const_mul {l : ℝ} (hl : 1 ≤ l) (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : ℝ → ℝ≥0∞) :
    (∫⁻ y, (c * f y) ^ l) ^ (1 / l) = c * (∫⁻ y, f y ^ l) ^ (1 / l) := by
  have hl0 : 0 < l := by linarith
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hl0.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hl0.le hc), ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hl0.ne', ENNReal.rpow_one]

theorem lor_eq {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) (y : ℝ) :
    1 / (ε * (t ^ 2 + y ^ 2)) = 1 / (ε * t ^ 2) * (1 + (y / t) ^ 2)⁻¹ := by
  have : 0 < t ^ 2 + y ^ 2 := by positivity
  have : 0 < 1 + (y / t) ^ 2 := by positivity
  field_simp

theorem lor_int {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    (∫⁻ y : ℝ, ENNReal.ofReal (1 / (ε * (t ^ 2 + y ^ 2)))) = ENNReal.ofReal (Real.pi / (ε * t)) := by
  simp_rw [lor_eq hε ht]
  rw [lintegral_lorentz ht (by positivity)]
  congr 1; field_simp

theorem lor_norm {l ε t : ℝ} (hl : 1 ≤ l) (hε : 0 < ε) (ht : 0 < t) :
    (∫⁻ y : ℝ, ENNReal.ofReal (1 / (ε * (t ^ 2 + y ^ 2))) ^ l) ^ (1 / l) ≤
      ENNReal.ofReal (Real.pi ^ (1 / l) / ε * t ^ (1 / l - 2)) := by
  have hl0 : 0 < l := by linarith
  have h1 : ∀ y : ℝ, ENNReal.ofReal (1 / (ε * (t ^ 2 + y ^ 2))) =
      ENNReal.ofReal (1 / (ε * t ^ 2)) * ENNReal.ofReal ((1 + (y / t) ^ 2)⁻¹) := fun y => by
    rw [lor_eq hε ht, ENNReal.ofReal_mul (by positivity)]
  simp_rw [h1]
  rw [norm_const_mul hl _ ENNReal.ofReal_ne_top]
  have h2 : ∀ y : ℝ, ENNReal.ofReal ((1 + (y / t) ^ 2)⁻¹) ^ l ≤ ENNReal.ofReal (1 * (1 + (y / t) ^ 2)⁻¹) := by
    intro y
    have h3 : (1 + (y / t) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (y / t)])
    have h0 : 0 < (1 + (y / t) ^ 2)⁻¹ := by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg h0.le hl0.le, one_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    calc _ ≤ ((1 + (y / t) ^ 2)⁻¹) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge h0 h3 hl
      _ = _ := Real.rpow_one _
  have h4 : (∫⁻ y : ℝ, ENNReal.ofReal ((1 + (y / t) ^ 2)⁻¹) ^ l) ≤ ENNReal.ofReal (t * Real.pi) := by
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_lorentz ht zero_le_one, one_mul]
  have hpi := Real.pi_pos
  calc _ ≤ ENNReal.ofReal (1 / (ε * t ^ 2)) * (ENNReal.ofReal (t * Real.pi)) ^ (1 / l) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow ht.le hpi.le, Real.rpow_sub ht, Real.rpow_two]
      field_simp

/-- The size of the errors. -/
noncomputable def rr (ε : ℝ) (p₁ q₁ p₃ q₃ : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  (p₁ t y + p₃ t y) / (ε * t) + (|q₁ t y| + |q₃ t y|) + 1 / (ε * (t ^ 2 + y ^ 2))

namespace Wv

variable {C : ℝ → ℝ} {M ε wm wp : ℝ} {w p q : ℝ → ℝ → ℝ} (h : Wv C M ε wm wp w p q)
include h

theorem p_meas {t : ℝ} (ht : 0 < t) : Measurable (p t) :=
  (continuous_iff_continuousAt.2 fun y => (h.d2.hyy t ht y).continuousAt).measurable

theorem q_meas {t : ℝ} (ht : 0 < t) : Measurable (q t) := by
  have h1 : Measurable (cut 0 q t) := (cut_meas h.cq).comp measurable_prodMk_left
  have h2 : cut 0 q t = q t := funext fun y => cut_of ht q y
  rwa [h2] at h1

theorem p_norm (hC : ∀ l, 0 ≤ C l) {l : ℝ} (hl : 1 ≤ l) (hε : 0 < ε) {t : ℝ} (ht : 0 < t) :
    (∫⁻ y, ENNReal.ofReal (p t y / (ε * t)) ^ l) ^ (1 / l) ≤
      ENNReal.ofReal (C l ^ (1 / l) / ε * t ^ (1 / l - 2)) := by
  have hl0 : 0 < l := by linarith
  have h1 : ∀ y, ENNReal.ofReal (p t y / (ε * t)) = ENNReal.ofReal (1 / (ε * t)) * ENNReal.ofReal (p t y) := fun y => by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  simp_rw [h1]
  rw [norm_const_mul hl _ ENNReal.ofReal_ne_top]
  have h2 : (∫⁻ y, ENNReal.ofReal (p t y) ^ l) ≤ ENNReal.ofReal (C l * t ^ (1 - l)) := by
    refine le_trans (le_of_eq ?_) (h.ip l hl t ht)
    exact lintegral_congr fun y => ENNReal.ofReal_rpow_of_nonneg (h.p0 t ht y) hl0.le
  have hCl := hC l
  calc _ ≤ ENNReal.ofReal (1 / (ε * t)) * (ENNReal.ofReal (C l * t ^ (1 - l))) ^ (1 / l) := by gcongr
    _ = _ := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow hCl (by positivity), ← Real.rpow_mul ht.le]
      have e1 : (1 - l) * (1 / l) = 1 / l - 1 := by field_simp
      have e2 : t ^ (1 / l - 2) = t ^ (1 / l - 1) / t := by
        rw [show (1 / l - 2 : ℝ) = (1 / l - 1) - 1 by ring, Real.rpow_sub_one ht.ne']
      rw [e1, e2]
      field_simp

/-- The norm of `q` as a function of the time. -/
theorem q_norm_ae {l : ℝ} {t₀ T : ℝ} (ht₀ : 0 < t₀) :
    AEMeasurable (fun t => (∫⁻ y, ENNReal.ofReal |q t y| ^ l) ^ (1 / l)) (volume.restrict (Icc t₀ T)) := by
  have h1 : Measurable fun t => (∫⁻ y, ENNReal.ofReal |cut 0 q t y| ^ l) ^ (1 / l) := by
    refine Measurable.pow_const ?_ _
    refine Measurable.lintegral_prod_right' (f := fun z : ℝ × ℝ => ENNReal.ofReal |cut 0 q z.1 z.2| ^ l) ?_
    exact ((_root_.continuous_abs.measurable.comp (cut_meas h.cq)).ennreal_ofReal).pow_const _
  refine h1.aemeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have ht0 : 0 < t := lt_of_lt_of_le ht₀ ht.1
  simp_rw [cut_of ht0]

theorem q_norm_int {l : ℝ} (hl : 1 < l) {t₀ T : ℝ} (ht₀ : 0 < t₀) :
    (∫⁻ t in Icc t₀ T, (∫⁻ y, ENNReal.ofReal |q t y| ^ l) ^ (1 / l)) ≤ ENNReal.ofReal (C l * ε ^ (1 - 1 / l)) := by
  have hs : Icc t₀ T ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le ht₀ ht.1
  refine (lintegral_mono_set hs).trans (le_trans (le_of_eq ?_) (h.iq l hl))
  refine lintegral_congr fun t => ?_
  congr 1
  exact lintegral_congr fun y => ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by linarith)

end Wv

/-- The exponents. -/
structure Expo (a0 l₀ α ε t₀ : ℝ) : Prop where
  a0_pos : 0 < a0
  a0_le : a0 ≤ 1 / 3
  hl₀ : 1 < l₀
  a0_le' : a0 ≤ (1 - 1 / l₀) / 2
  hα : α = a0 * (1 - 1 / l₀)
  hε : ε = t₀ ^ (-a0)
  ht₀ : 1 ≤ t₀

namespace Expo

variable {a0 l₀ α ε t₀ : ℝ} (X : Expo a0 l₀ α ε t₀)
include X

theorem t0 : 0 < t₀ := by linarith [X.ht₀]

theorem ε0 : 0 < ε := by rw [X.hε]; exact Real.rpow_pos_of_pos X.t0 _

theorem ε1 : ε ≤ 1 := by
  rw [X.hε]; exact Real.rpow_le_one_of_one_le_of_nonpos X.ht₀ (by linarith [X.a0_pos])

theorem inv_ε : 1 / ε = t₀ ^ a0 := by rw [X.hε, Real.rpow_neg X.t0.le]; simp

theorem inv_ε_le : 1 / ε ≤ t₀ ^ (1 / 3 : ℝ) := by
  rw [X.inv_ε]; exact Real.rpow_le_rpow_of_exponent_le X.ht₀ X.a0_le

theorem cube {t : ℝ} (ht : t₀ ≤ t) : 1 ≤ ε ^ 3 * t := by
  have h1 := X.inv_ε_le
  have hε := X.ε0
  have h2 : (1 / ε) ^ 3 ≤ (t₀ ^ (1 / 3 : ℝ)) ^ 3 := by gcongr
  have h3 : (t₀ ^ (1 / 3 : ℝ)) ^ 3 = t₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul X.t0.le]; norm_num
  rw [h3] at h2
  have h4 : (1 / ε) ^ 3 ≤ t := h2.trans ht
  have h5 : ε ^ 3 * (1 / ε) ^ 3 = 1 := by field_simp
  calc 1 = ε ^ 3 * (1 / ε) ^ 3 := h5.symm
    _ ≤ _ := by gcongr

theorem one_le_εt {t : ℝ} (ht : t₀ ≤ t) : 1 ≤ ε * t := by
  have h1 := X.cube ht
  have h0 := X.ε0
  have h2 : ε ^ 3 ≤ ε := by
    calc ε ^ 3 = ε * ε ^ 2 := by ring
      _ ≤ ε * 1 := by gcongr; exact pow_le_one₀ h0.le X.ε1
      _ = ε := mul_one _
  have : 0 < t := lt_of_lt_of_le X.t0 ht
  nlinarith

theorem inv_l₀ : 0 < 1 - 1 / l₀ := by
  have := X.hl₀
  have : 1 / l₀ < 1 := by rw [div_lt_one (by linarith)]; exact this
  linarith

theorem inv_l₀' : 1 - 1 / l₀ < 1 := by
  have := X.hl₀
  have : 0 < 1 / l₀ := by positivity
  linarith

theorem α_pos : 0 < α := by rw [X.hα]; exact mul_pos X.a0_pos X.inv_l₀

theorem α_le : α ≤ a0 := by
  rw [X.hα]; exact mul_le_of_le_one_right X.a0_pos.le X.inv_l₀'.le

theorem e1 {l : ℝ} (hl : l₀ ≤ l) : 1 / ε * t₀ ^ (1 / l - 1) ≤ t₀ ^ (-α) := by
  rw [X.inv_ε, ← Real.rpow_add X.t0]
  refine Real.rpow_le_rpow_of_exponent_le X.ht₀ ?_
  have h1 : 1 / l ≤ 1 / l₀ := one_div_le_one_div_of_le (by linarith [X.hl₀]) hl
  linarith [X.α_le, X.a0_le']

theorem e2 {l : ℝ} (hl : l₀ ≤ l) : ε ^ (1 - 1 / l) ≤ t₀ ^ (-α) := by
  rw [X.hε, ← Real.rpow_mul X.t0.le]
  refine Real.rpow_le_rpow_of_exponent_le X.ht₀ ?_
  have h1 : 1 / l ≤ 1 / l₀ := one_div_le_one_div_of_le (by linarith [X.hl₀]) hl
  rw [X.hα]
  nlinarith [X.a0_pos]

theorem e3 : 1 / ε * t₀ ^ (-1 : ℝ) ≤ t₀ ^ (-α) := by
  rw [X.inv_ε, ← Real.rpow_add X.t0]
  refine Real.rpow_le_rpow_of_exponent_le X.ht₀ ?_
  linarith [X.α_le, X.a0_le]

theorem e4 : ε ≤ t₀ ^ (-α) := by
  rw [X.hε]
  refine Real.rpow_le_rpow_of_exponent_le X.ht₀ ?_
  linarith [X.α_le]

end Expo

section two

variable {C : ℝ → ℝ} {M ε l₀ a0 α t₀ wm wp wm' wp' : ℝ} {w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ}

theorem rr_norm (hC : ∀ l, 0 ≤ C l) (W1 : Wv C M ε wm wp w₁ p₁ q₁) (W3 : Wv C M ε wm' wp' w₃ p₃ q₃)
    (hε : 0 < ε) {l : ℝ} (hl : 1 ≤ l) {G t : ℝ} (hG : 0 ≤ G) (ht : 0 < t) :
    (∫⁻ y, ENNReal.ofReal ((G * rr ε p₁ q₁ p₃ q₃ t y) ^ l)) ^ (1 / l) ≤
      ENNReal.ofReal G * (ENNReal.ofReal ((2 * C l ^ (1 / l) + Real.pi ^ (1 / l)) / ε * t ^ (1 / l - 2)) +
        ((∫⁻ y, ENNReal.ofReal |q₁ t y| ^ l) ^ (1 / l) + (∫⁻ y, ENNReal.ofReal |q₃ t y| ^ l) ^ (1 / l))) := by
  have hl0 : 0 < l := by linarith
  have h0 : ∀ y, 0 ≤ p₁ t y / (ε * t) := fun y => div_nonneg (W1.p0 t ht y) (by positivity)
  have h0' : ∀ y, 0 ≤ p₃ t y / (ε * t) := fun y => div_nonneg (W3.p0 t ht y) (by positivity)
  have h1 : ∀ y, ENNReal.ofReal ((G * rr ε p₁ q₁ p₃ q₃ t y) ^ l) =
      (ENNReal.ofReal G * ((ENNReal.ofReal (p₁ t y / (ε * t)) + ENNReal.ofReal (p₃ t y / (ε * t)) +
        ENNReal.ofReal (1 / (ε * (t ^ 2 + y ^ 2)))) + (ENNReal.ofReal |q₁ t y| + ENNReal.ofReal |q₃ t y|))) ^ l := by
    intro y
    have h2 : 0 ≤ 1 / (ε * (t ^ 2 + y ^ 2)) := by positivity
    have h3 : rr ε p₁ q₁ p₃ q₃ t y = (p₁ t y / (ε * t) + p₃ t y / (ε * t) + 1 / (ε * (t ^ 2 + y ^ 2))) +
        (|q₁ t y| + |q₃ t y|) := by unfold rr; ring
    have h4 : 0 ≤ rr ε p₁ q₁ p₃ q₃ t y := by
      rw [h3]; have := h0 y; have := h0' y; positivity
    rw [← ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hG h4) hl0.le, ENNReal.ofReal_mul hG, h3,
      ENNReal.ofReal_add (add_nonneg (add_nonneg (h0 y) (h0' y)) h2) (by positivity),
      ENNReal.ofReal_add (add_nonneg (h0 y) (h0' y)) h2, ENNReal.ofReal_add (h0 y) (h0' y),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  simp_rw [h1]
  rw [norm_const_mul hl _ ENNReal.ofReal_ne_top]
  have mA1 : Measurable fun y => ENNReal.ofReal (p₁ t y / (ε * t)) := ((W1.p_meas ht).div_const _).ennreal_ofReal
  have mA3 : Measurable fun y => ENNReal.ofReal (p₃ t y / (ε * t)) := ((W3.p_meas ht).div_const _).ennreal_ofReal
  have mE : Measurable fun y : ℝ => ENNReal.ofReal (1 / (ε * (t ^ 2 + y ^ 2))) := by fun_prop
  have mB1 : Measurable fun y => ENNReal.ofReal |q₁ t y| :=
    (_root_.continuous_abs.measurable.comp (W1.q_meas ht)).ennreal_ofReal
  have mB3 : Measurable fun y => ENNReal.ofReal |q₃ t y| :=
    (_root_.continuous_abs.measurable.comp (W3.q_meas ht)).ennreal_ofReal
  refine mul_le_mul_right ?_ _
  refine (mink2 hl ((mA1.add mA3).add mE) (mB1.add mB3)).trans (add_le_add ?_ (mink2 hl mB1 mB3))
  refine (mink2 hl (mA1.add mA3) mE).trans ?_
  refine (add_le_add (mink2 hl mA1 mA3) le_rfl).trans ?_
  refine (add_le_add (add_le_add (W1.p_norm hC hl hε ht) (W3.p_norm hC hl hε ht)) (lor_norm hl hε ht)).trans ?_
  have hCl := hC l
  have hpi := Real.pi_pos
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  ring

theorem rr_int (hC : ∀ l, 0 ≤ C l) (X : Expo a0 l₀ α ε t₀) (W1 : Wv C M ε wm wp w₁ p₁ q₁)
    (W3 : Wv C M ε wm' wp' w₃ p₃ q₃) {l : ℝ} (hl : l₀ ≤ l) {G T : ℝ} (hG : 0 ≤ G) :
    (∫⁻ t in Icc t₀ T, (∫⁻ y, ENNReal.ofReal ((G * rr ε p₁ q₁ p₃ q₃ t y) ^ l)) ^ (1 / l)) ≤
      ENNReal.ofReal (G * ((2 * C l ^ (1 / l) + Real.pi ^ (1 / l)) / |1 - 1 / l| + 2 * C l) * t₀ ^ (-α)) := by
  have hl1 : 1 < l := lt_of_lt_of_le X.hl₀ hl
  have hε := X.ε0
  have ht₀ := X.t0
  have hCl := hC l
  have hpi := Real.pi_pos
  have hd : 0 < 1 - 1 / l := by
    have : 1 / l < 1 := by rw [div_lt_one (by linarith)]; exact hl1
    linarith
  set K := 2 * C l ^ (1 / l) + Real.pi ^ (1 / l) with hK
  have hK0 : 0 ≤ K := by positivity
  have h1 : (∫⁻ t in Icc t₀ T, (∫⁻ y, ENNReal.ofReal ((G * rr ε p₁ q₁ p₃ q₃ t y) ^ l)) ^ (1 / l)) ≤
      ∫⁻ t in Icc t₀ T, ENNReal.ofReal G * (ENNReal.ofReal (K / ε * t ^ (1 / l - 2)) +
        ((∫⁻ y, ENNReal.ofReal |q₁ t y| ^ l) ^ (1 / l) + (∫⁻ y, ENNReal.ofReal |q₃ t y| ^ l) ^ (1 / l))) :=
    setLIntegral_mono' measurableSet_Icc fun t ht => rr_norm hC W1 W3 hε hl1.le hG (lt_of_lt_of_le ht₀ ht.1)
  refine h1.trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
    lintegral_add_left' (W1.q_norm_ae ht₀)]
  have h2 : (∫⁻ t in Icc t₀ T, ENNReal.ofReal (K / ε * t ^ (1 / l - 2))) ≤
      ENNReal.ofReal (K / ε * (t₀ ^ (1 / l - 1) / (1 - 1 / l))) := by
    simp_rw [ENNReal.ofReal_mul (show 0 ≤ K / ε by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine mul_le_mul_right ?_ _
    have h3 := time_pow (e := 1 / l - 2) (t₀ := t₀) (T := T) (by linarith) ht₀
    have e1 : 1 / l - 2 + 1 = 1 / l - 1 := by ring
    have e2 : -(1 / l - 1) = 1 - 1 / l := by ring
    rwa [e1, e2] at h3
  refine (mul_le_mul_right (add_le_add h2 (add_le_add (W1.q_norm_int hl1 ht₀) (W3.q_norm_int hl1 ht₀))) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hG]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hG
  rw [abs_of_pos hd, add_mul]
  have g1 := X.e1 hl
  have g2 := X.e2 hl
  refine add_le_add ?_ ?_
  · calc K / ε * (t₀ ^ (1 / l - 1) / (1 - 1 / l)) = K / (1 - 1 / l) * (1 / ε * t₀ ^ (1 / l - 1)) := by ring
      _ ≤ _ := by gcongr
  · calc C l * ε ^ (1 - 1 / l) + C l * ε ^ (1 - 1 / l) = 2 * C l * ε ^ (1 - 1 / l) := by ring
      _ ≤ _ := by gcongr

theorem rr_le (X : Expo a0 l₀ α ε t₀) (W1 : Wv C M ε wm wp w₁ p₁ q₁)
    (W3 : Wv C M ε wm' wp' w₃ p₃ q₃) {t : ℝ} (ht : t₀ ≤ t) (y : ℝ) :
    rr ε p₁ q₁ p₃ q₃ t y ≤ 2 * (p₁ t y + p₃ t y) + 1 / (ε * (t ^ 2 + y ^ 2)) := by
  have ht0 : 0 < t := lt_of_lt_of_le X.t0 ht
  have h1 := X.one_le_εt ht
  have e1 := W1.p0 t ht0 y
  have e3 := W3.p0 t ht0 y
  have q1 := (W1.qp t ht0 y).trans (mul_le_of_le_one_left e1 X.ε1)
  have q3 := (W3.qp t ht0 y).trans (mul_le_of_le_one_left e3 X.ε1)
  have h2 : (p₁ t y + p₃ t y) / (ε * t) ≤ p₁ t y + p₃ t y := div_le_self (by linarith) h1
  unfold rr
  linarith

theorem rr_le5 (X : Expo a0 l₀ α ε t₀) (W1 : Wv C M ε wm wp w₁ p₁ q₁)
    (W3 : Wv C M ε wm' wp' w₃ p₃ q₃) {t : ℝ} (ht : t₀ ≤ t) (y : ℝ) : rr ε p₁ q₁ p₃ q₃ t y ≤ 5 := by
  have ht0 : 0 < t := lt_of_lt_of_le X.t0 ht
  have ht1 : 1 ≤ t := X.ht₀.trans ht
  have h1 := X.one_le_εt ht
  have hε := X.ε0
  have h2 := rr_le X W1 W3 ht y
  have h3 : 1 / t ≤ 1 := by rw [div_le_one ht0]; exact ht1
  have h4 : 1 / (ε * (t ^ 2 + y ^ 2)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : ε * (t ^ 2 + y ^ 2) = (ε * t) * t + ε * y ^ 2 := by ring
    rw [this]
    have : 0 ≤ ε * y ^ 2 := by positivity
    nlinarith
  linarith [W1.p1 t ht0 y, W3.p1 t ht0 y]

theorem rr_int1 (hC : ∀ l, 0 ≤ C l) (X : Expo a0 l₀ α ε t₀) (W1 : Wv C M ε wm wp w₁ p₁ q₁)
    (W3 : Wv C M ε wm' wp' w₃ p₃ q₃) {G t : ℝ} (hG : 0 ≤ G) (ht : t₀ ≤ t) :
    (∫⁻ y, ENNReal.ofReal (G * rr ε p₁ q₁ p₃ q₃ t y)) ≤ ENNReal.ofReal (G * (4 * C 1 + 4)) := by
  have ht0 : 0 < t := lt_of_lt_of_le X.t0 ht
  have h1 := X.one_le_εt ht
  have hε := X.ε0
  have hC1 := hC 1
  have i1 : ∀ {wm wp : ℝ} {w p q : ℝ → ℝ → ℝ}, Wv C M ε wm wp w p q →
      (∫⁻ y, ENNReal.ofReal (p t y)) ≤ ENNReal.ofReal (C 1) := fun W => by
    have := W.ip 1 le_rfl t ht0
    simpa using this
  have h2 : ∀ y, ENNReal.ofReal (G * rr ε p₁ q₁ p₃ q₃ t y) ≤ ENNReal.ofReal G *
      (ENNReal.ofReal 2 * (ENNReal.ofReal (p₁ t y) + ENNReal.ofReal (p₃ t y)) +
        ENNReal.ofReal (1 / (ε * (t ^ 2 + y ^ 2)))) := by
    intro y
    have e1 := W1.p0 t ht0 y
    have e3 := W3.p0 t ht0 y
    rw [← ENNReal.ofReal_add e1 e3, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hG]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (rr_le X W1 W3 ht y) hG)
  refine (lintegral_mono h2).trans ?_
  have m1 := (W1.p_meas ht0).ennreal_ofReal
  have m3 := (W3.p_meas ht0).ennreal_ofReal
  have m13 : Measurable fun y => ENNReal.ofReal 2 * (ENNReal.ofReal (p₁ t y) + ENNReal.ofReal (p₃ t y)) :=
    (m1.add m3).const_mul _
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m13,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m1, lor_int hε ht0]
  refine (mul_le_mul_right (add_le_add (mul_le_mul_right (add_le_add (i1 W1) (i1 W3)) _) le_rfl) _).trans ?_
  have hpi := Real.pi_pos
  rw [← ENNReal.ofReal_add hC1 hC1, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hG]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hG)
  have : Real.pi / (ε * t) ≤ 4 := (div_le_self hpi.le h1).trans Real.pi_le_four
  linarith

theorem rr_sup (hC : ∀ l, 0 ≤ C l) (X : Expo a0 l₀ α ε t₀) (W1 : Wv C M ε wm wp w₁ p₁ q₁)
    (W3 : Wv C M ε wm' wp' w₃ p₃ q₃) {G T : ℝ} (hG : 0 ≤ G) :
    ∃ g : ℝ → ℝ, Measurable g ∧ (∀ t ∈ Icc t₀ T, ∀ y, G * rr ε p₁ q₁ p₃ q₃ t y ≤ g t) ∧
      (∫⁻ t in Icc t₀ T, ENNReal.ofReal (g t)) ≤ ENNReal.ofReal (G * (3 + 2 * C 0) * t₀ ^ (-α)) := by
  obtain ⟨g1, m1, h1, i1⟩ := W1.sq
  obtain ⟨g3, m3, h3, i3⟩ := W3.sq
  have hε := X.ε0
  have ht₀ := X.t0
  have hC0 := hC 0
  refine ⟨fun t => G * (3 / ε * t ^ (-2 : ℝ) + (g1 t + g3 t)), by fun_prop, ?_, ?_⟩
  · intro t ht y
    have ht0 : 0 < t := lt_of_lt_of_le X.t0 ht.1
    refine mul_le_mul_of_nonneg_left ?_ hG
    unfold rr
    have a1 := h1 t ht0 y
    have a3 := h3 t ht0 y
    have b1 := W1.p1 t ht0 y
    have b3 := W3.p1 t ht0 y
    have c1 : (p₁ t y + p₃ t y) / (ε * t) ≤ (2 / t) / (ε * t) := by
      gcongr
      have : 2 / t = 1 / t + 1 / t := by ring
      linarith
    have c2 : 1 / (ε * (t ^ 2 + y ^ 2)) ≤ 1 / (ε * t ^ 2) := by
      gcongr; nlinarith [sq_nonneg y]
    have c3 : 3 / ε * t ^ (-2 : ℝ) = (2 / t) / (ε * t) + 1 / (ε * t ^ 2) := by
      rw [Real.rpow_neg ht0.le, Real.rpow_two]; field_simp; norm_num
    rw [c3]; linarith
  · have hs : Icc t₀ T ⊆ Ioi 0 := fun t ht => lt_of_lt_of_le ht₀ ht.1
    have j1 := (lintegral_mono_set (μ := volume) (f := fun t => ENNReal.ofReal (g1 t)) hs).trans i1
    have j3 := (lintegral_mono_set (μ := volume) (f := fun t => ENNReal.ofReal (g3 t)) hs).trans i3
    have h2 : ∀ t, ENNReal.ofReal (G * (3 / ε * t ^ (-2 : ℝ) + (g1 t + g3 t))) ≤ ENNReal.ofReal G *
        (ENNReal.ofReal (3 / ε) * ENNReal.ofReal (t ^ (-2 : ℝ)) + (ENNReal.ofReal (g1 t) + ENNReal.ofReal (g3 t))) := by
      intro t
      have e : ENNReal.ofReal (3 / ε) * ENNReal.ofReal (t ^ (-2 : ℝ)) = ENNReal.ofReal (3 / ε * t ^ (-2 : ℝ)) :=
        (ENNReal.ofReal_mul (by positivity)).symm
      rw [ENNReal.ofReal_mul hG, e]
      refine mul_le_mul' le_rfl ?_
      exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ENNReal.ofReal_add_le)
    refine (lintegral_mono h2).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop),
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (by fun_prop)]
    have h4 := time_pow (e := -2) (t₀ := t₀) (T := T) (by norm_num) ht₀
    rw [show (-2 + 1 : ℝ) = -1 by norm_num, neg_neg, div_one] at h4
    refine (mul_le_mul_right (add_le_add (mul_le_mul_right h4 _) (add_le_add j1 j3)) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul hG]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hG
    have g1 := X.e3
    have g2 := mul_le_mul_of_nonneg_left X.e4 hC0
    have : 3 / ε * t₀ ^ (-1 : ℝ) = 3 * (1 / ε * t₀ ^ (-1 : ℝ)) := by ring
    rw [this]
    linarith

theorem add_rpow_le_two {u v l : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hl : 1 ≤ l) :
    (u + v) ^ l ≤ 2 ^ (l - 1) * (u ^ l + v ^ l) := by
  have := NNReal.rpow_add_le_mul_rpow_add_rpow ⟨u, hu⟩ ⟨v, hv⟩ hl
  exact_mod_cast this

theorem pp_int (hC : ∀ l, 0 ≤ C l) (W1 : Wv C M ε wm wp w₁ p₁ q₁) (W3 : Wv C M ε wm' wp' w₃ p₃ q₃)
    {l : ℝ} (hl : 1 ≤ l) {G t : ℝ} (hG : 0 ≤ G) (ht : 0 < t) :
    (∫⁻ y, ENNReal.ofReal ((G * (p₁ t y + p₃ t y)) ^ l)) ≤ ENNReal.ofReal ((2 * G) ^ l * C l * t ^ (1 - l)) := by
  have hl0 : 0 < l := by linarith
  have hCl := hC l
  have h1 : ∀ y, ENNReal.ofReal ((G * (p₁ t y + p₃ t y)) ^ l) ≤ ENNReal.ofReal (G ^ l * 2 ^ (l - 1)) *
      (ENNReal.ofReal (p₁ t y ^ l) + ENNReal.ofReal (p₃ t y ^ l)) := by
    intro y
    have e1 := W1.p0 t ht y
    have e3 := W3.p0 t ht y
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.mul_rpow hG (by positivity), mul_assoc]
    gcongr
    exact add_rpow_le_two e1 e3 hl
  refine (lintegral_mono h1).trans ?_
  have m1 : Measurable fun y => ENNReal.ofReal (p₁ t y ^ l) := ((W1.p_meas ht).pow_const _).ennreal_ofReal
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m1]
  refine (mul_le_mul_right (add_le_add (W1.ip l hl t ht) (W3.ip l hl t ht)) _).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  rw [Real.mul_rpow (by norm_num) hG, Real.rpow_sub_one (by norm_num)]
  ring

end two

/-! ### The reference -/

/-- The reference of the two waves, for `t > s₀`. -/
noncomputable def mkRef (k xm u0 s₀ : ℝ) (w₁ w₃ : ℝ → ℝ → ℝ) : Ref where
  τ := cut s₀ (tb k xm w₁ w₃)
  u := cut s₀ (ub k u0 w₁ w₃)
  θ := cut s₀ (hbar k xm w₁ w₃)

/-- The factor in the bound for all errors. -/
noncomputable def GG (a b M N : ℝ) : ℝ := 18 * N ^ 2 + N ^ 3 * (b * M / a ^ 2) + 69 * N ^ 3 * (1 + b) ^ 2

/-- The numbers for the reference. -/
noncomputable def mkConst (C : ℝ → ℝ) (M a b a' b' N U α l₀ : ℝ) : RefConst where
  m := min a' N⁻¹
  B := b' + 7 * N + U
  C := 6 * N ^ 3 + N ^ 4 * b + GG a b M N * (9 + 4 * C 1 + 2 * C 0)
  α := α
  l₀ := l₀
  Cl := fun l => (2 * (3 * N)) ^ l * C l +
    GG a b M N * ((2 * C l ^ (1 / l) + Real.pi ^ (1 / l)) / |1 - 1 / l| + 2 * C l)

theorem pk_contDiffAt (c₀ e₁ e₂ k : ℝ) {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 (pk c₀ e₁ e₂ k) x := by
  unfold pk
  exact contDiffAt_const.mul (contDiffAt_id.rpow_const_of_ne hx.ne')

theorem region_open (s₀ : ℝ) : IsOpen (Ioi s₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ

theorem region_mem {s₀ t : ℝ} (ht : s₀ < t) (y : ℝ) : Ioi s₀ ×ˢ (univ : Set ℝ) ∈ 𝓝 (t, y) :=
  (region_open s₀).mem_nhds ⟨ht, mem_univ _⟩

theorem cut_contDiffAt {s₀ t : ℝ} (ht : s₀ < t) (y : ℝ) {f : ℝ → ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (t, y)) : ContDiffAt ℝ 2 (Function.uncurry (cut s₀ f)) (t, y) := by
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [region_mem ht y] with z hz
  exact cut_of hz.1 f z.2

theorem GG_pos {a b M N : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hM : 1 ≤ M) (hN : 1 ≤ N) : 0 < GG a b M N := by
  have : 0 < b := by linarith
  have : 0 < M := by linarith
  have : 0 < N := by linarith
  unfold GG; positivity

theorem mkConst_good {C : ℝ → ℝ} {M a b a' b' N U α l₀ : ℝ} (hC : ∀ l, 0 ≤ C l) (ha : 0 < a) (hb : 1 ≤ b)
    (hM : 1 ≤ M) (hN : 1 ≤ N) (ha' : 0 < a') (ha1 : a' ≤ 1) (hb' : 1 ≤ b') (hU : 0 ≤ U) (hα : 0 < α) (hl₀ : 1 < l₀) :
    (mkConst C M a b a' b' N U α l₀).Good := by
  have hG := GG_pos ha hb hM hN
  have h0 := hC 0
  have h1 := hC 1
  have hpi := Real.pi_pos
  have hN0 : 0 < N := by linarith
  have hb0 : 0 < b := by linarith
  refine ⟨?_, ?_, ?_, ?_, hα, hl₀, ?_⟩
  · exact lt_min ha' (by positivity)
  · exact (min_le_left _ _).trans ha1
  · show 1 ≤ b' + 7 * N + U
    linarith
  · show 1 ≤ 6 * N ^ 3 + N ^ 4 * b + GG a b M N * (9 + 4 * C 1 + 2 * C 0)
    have h2 : 1 ≤ N ^ 3 := one_le_pow₀ hN
    have h3 : 0 ≤ N ^ 4 * b := by positivity
    have h4 : 0 ≤ GG a b M N * (9 + 4 * C 1 + 2 * C 0) := by positivity
    linarith
  · intro l
    have := hC l
    show 0 ≤ (2 * (3 * N)) ^ l * C l + GG a b M N * ((2 * C l ^ (1 / l) + Real.pi ^ (1 / l)) / |1 - 1 / l| + 2 * C l)
    positivity

section main

variable {C : ℝ → ℝ} {M ε a b a' b' N k xL xm xR s₀ u0 U a0 l₀ α t₀ : ℝ} {w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ}

theorem mkRef_a (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) :
    (mkRef k xm u0 s₀ w₁ w₃).a = cut s₀ (uby k w₁ p₁ w₃ p₃) := by
  obtain ⟨f1, f2, f3, hf, -⟩ := H.ub_D2 u0
  funext t y
  by_cases ht : s₀ < t
  · rw [cut_of ht]
    exact (((hf.mono H.hs.le).congr fun t ht y => cut_of ht (ub k u0 w₁ w₃) y).hy t ht y).deriv
  · have h1 : (mkRef k xm u0 s₀ w₁ w₃).u t = fun _ => 0 := funext fun y => if_neg ht
    have h2 : cut s₀ (uby k w₁ p₁ w₃ p₃) t y = 0 := if_neg ht
    unfold Ref.a
    rw [h1, h2]; simp

theorem Par.cw1 (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry w₁) (t, y) := H.W1.cd.contDiffAt (region_mem ht y)

theorem Par.cw3 (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry w₃) (t, y) := H.W3.cd.contDiffAt (region_mem ht y)

theorem Par.tb_smooth (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (tb k xm w₁ w₃)) (t, y) := by
  have h1 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => fT k (-(Function.uncurry w₁ z))) (t, y) :=
    ContDiffAt.comp (t, y) (g := fT k) (pk_contDiffAt _ _ _ _ (H.pos1 ht y)) (H.cw1 ht y).neg
  have h3 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => fT k (Function.uncurry w₃ z)) (t, y) :=
    ContDiffAt.comp (t, y) (g := fT k) (pk_contDiffAt _ _ _ _ (H.pos3 ht y)) (H.cw3 ht y)
  exact ((contDiffAt_const.mul h1).add (contDiffAt_const.mul h3)).add contDiffAt_const

theorem Par.ub_smooth (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) {t : ℝ} (ht : 0 < t) (y : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (ub k u0 w₁ w₃)) (t, y) := by
  have h1 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => fS k (-(Function.uncurry w₁ z))) (t, y) :=
    ContDiffAt.comp (t, y) (g := fS k) (pk_contDiffAt _ _ _ _ (H.pos1 ht y)) (H.cw1 ht y).neg
  have h3 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => fS k (Function.uncurry w₃ z)) (t, y) :=
    ContDiffAt.comp (t, y) (g := fS k) (pk_contDiffAt _ _ _ _ (H.pos3 ht y)) (H.cw3 ht y)
  exact ((contDiffAt_const.mul h1).add (contDiffAt_const.mul h3)).add contDiffAt_const

theorem Par.hb_smooth (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) {t : ℝ} (ht : s₀ < t) (y : ℝ) :
    ContDiffAt ℝ 2 (Function.uncurry (hbar k xm w₁ w₃)) (t, y) :=
  ContDiffAt.comp (t, y) (g := fH k) (pk_contDiffAt _ _ _ _ (H.tbpos ht y)) (H.tb_smooth (H.tpos ht) y)

theorem Par.uby_cont (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) :
    ContinuousOn (Function.uncurry (uby k w₁ p₁ w₃ p₃)) (Ioi s₀ ×ˢ univ) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩
  have ht0 := H.tpos ht
  have h1 : ContinuousAt (fun z : ℝ × ℝ => fS1 k (-(Function.uncurry w₁ z))) (t, y) :=
    ContinuousAt.comp (g := fS1 k) (fS1_deriv k (H.pos1 ht0 y)).continuousAt (H.cw1 ht0 y).continuousAt.neg
  have h3 : ContinuousAt (fun z : ℝ × ℝ => fS1 k (Function.uncurry w₃ z)) (t, y) :=
    ContinuousAt.comp (g := fS1 k) (fS1_deriv k (H.pos3 ht0 y)).continuousAt (H.cw3 ht0 y).continuousAt
  have c1 := H.W1.cp.continuousAt (region_mem ht0 y)
  have c3 := H.W3.cp.continuousAt (region_mem ht0 y)
  exact ((continuousAt_const.mul (h1.neg.mul c1)).add (continuousAt_const.mul (h3.mul c3))).continuousWithinAt

theorem Par.rr_cont (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) (G : ℝ) :
    ContinuousOn (Function.uncurry fun t y => G * rr ε p₁ q₁ p₃ q₃ t y) (Ioi s₀ ×ˢ univ) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩
  have ht0 := H.tpos ht
  have hε := H.hε
  have c1 := H.W1.cp.continuousAt (region_mem ht0 y)
  have c3 := H.W3.cp.continuousAt (region_mem ht0 y)
  have d1 := H.W1.cq.continuousAt (region_mem ht0 y)
  have d3 := H.W3.cq.continuousAt (region_mem ht0 y)
  have e1 : ContinuousAt (fun z : ℝ × ℝ => ε * z.1) (t, y) := by fun_prop
  have e2 : ContinuousAt (fun z : ℝ × ℝ => ε * (z.1 ^ 2 + z.2 ^ 2)) (t, y) := by fun_prop
  have n1 : ε * t ≠ 0 := by positivity
  have n2 : ε * (t ^ 2 + y ^ 2) ≠ 0 := by positivity
  exact (continuousAt_const.mul ((((c1.add c3).div e1 n1).add (d1.abs.add d3.abs)).add
    (continuousAt_const.div e2 n2))).continuousWithinAt

theorem Par.r_low (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) (hε1 : ε ≤ 1) {t : ℝ} (ht : s₀ < t)
    (y : ℝ) {S₁ S₂ S₃ : ℝ}
    (h1 : S₁ ≤ 3 * N * (1 + b) ^ 2 * ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)))
    (h2 : S₂ ≤ 9 * N * (1 + b) ^ 2 * ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|)))
    (h3 : S₃ ≤ 57 * N ^ 3 * (1 + b) ^ 2 * ((p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|))) :
    uby k w₁ p₁ w₃ p₃ t y ^ 2 + |ubt k w₁ p₁ w₃ p₃ t y + fP1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y| +
      S₁ + S₂ + S₃ ≤ GG a b M N * rr ε p₁ q₁ p₃ q₃ t y := by
  have ht0 := H.tpos ht
  have hε := H.hε
  have hN := H.N0
  have hN1 := H.hN
  have hb := H.b0
  have ha := H.ha
  have hM : 0 < M := by linarith [H.hM]
  have e1 := H.W1.p0 t ht0 y
  have e3 := H.W3.p0 t ht0 y
  have i1 := H.W1.p1 t ht0 y
  have i3 := H.W3.p1 t ht0 y
  have hP := H.P0 ht0 y
  have hE0 : 0 ≤ 1 / (ε * (t ^ 2 + y ^ 2)) := by positivity
  have hq : 0 ≤ |q₁ t y| + |q₃ t y| := by positivity
  set P := p₁ t y + p₃ t y with hPd
  set D := (p₁ t y ^ 2 + |q₁ t y|) + (p₃ t y ^ 2 + |q₃ t y|) with hD
  have hPt : P * (1 / t) ≤ P / (ε * t) := by
    rw [mul_one_div]
    have : ε * t ≤ t := mul_le_of_le_one_left ht0.le hε1
    gcongr
  have hPt0 : 0 ≤ P / (ε * t) := by positivity
  have hDr : D ≤ rr ε p₁ q₁ p₃ q₃ t y := by
    have j1 : p₁ t y ^ 2 ≤ p₁ t y * (1 / t) := by rw [sq]; gcongr
    have j3 : p₃ t y ^ 2 ≤ p₃ t y * (1 / t) := by rw [sq]; gcongr
    unfold rr
    rw [hD]
    have : P * (1 / t) = p₁ t y * (1 / t) + p₃ t y * (1 / t) := by rw [hPd]; ring
    linarith
  have hP2 : P ^ 2 ≤ 2 * rr ε p₁ q₁ p₃ q₃ t y := by
    have j1 : P ≤ 2 * (1 / t) := by linarith
    have j2 : P ^ 2 ≤ P * (2 * (1 / t)) := by rw [sq]; gcongr
    unfold rr
    linarith
  have hEr : P / (ε * t) + 1 / (ε * (t ^ 2 + y ^ 2)) ≤ rr ε p₁ q₁ p₃ q₃ t y := by
    unfold rr; linarith
  have hr0 : 0 ≤ rr ε p₁ q₁ p₃ q₃ t y := le_trans (by positivity) hEr
  have g1 : uby k w₁ p₁ w₃ p₃ t y ^ 2 ≤ 18 * N ^ 2 * rr ε p₁ q₁ p₃ q₃ t y := by
    have j0 := H.uby_nonneg ht0 y
    have j1 := H.uby_hi ht0 y
    calc _ ≤ (3 * N * P) ^ 2 := by gcongr
      _ = 9 * N ^ 2 * P ^ 2 := by ring
      _ ≤ 9 * N ^ 2 * (2 * rr ε p₁ q₁ p₃ q₃ t y) := by gcongr
      _ = _ := by ring
  have g2 : |ubt k w₁ p₁ w₃ p₃ t y + fP1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y| ≤
      N ^ 3 * (b * M / a ^ 2) * rr ε p₁ q₁ p₃ q₃ t y := by
    refine (H.r0_le ht y).trans ?_
    calc _ ≤ N ^ 3 * (b * M / a ^ 2 * (P / (ε * t) + 1 / (ε * (t ^ 2 + y ^ 2)))) := by
          gcongr; exact H.E_le ht0 y
      _ ≤ N ^ 3 * (b * M / a ^ 2 * rr ε p₁ q₁ p₃ q₃ t y) := by gcongr
      _ = _ := by ring
  have hD0 : 0 ≤ D := by positivity
  have hNN : N ≤ N ^ 3 := le_self_pow₀ hN1 (by norm_num)
  have g3 : S₁ + S₂ + S₃ ≤ 69 * N ^ 3 * (1 + b) ^ 2 * rr ε p₁ q₁ p₃ q₃ t y := by
    have j1 : 3 * N * (1 + b) ^ 2 * D ≤ 3 * N ^ 3 * (1 + b) ^ 2 * rr ε p₁ q₁ p₃ q₃ t y := by gcongr
    have j2 : 9 * N * (1 + b) ^ 2 * D ≤ 9 * N ^ 3 * (1 + b) ^ 2 * rr ε p₁ q₁ p₃ q₃ t y := by gcongr
    have j3 : 57 * N ^ 3 * (1 + b) ^ 2 * D ≤ 57 * N ^ 3 * (1 + b) ^ 2 * rr ε p₁ q₁ p₃ q₃ t y := by gcongr
    linarith
  unfold GG
  linarith

theorem isRef_mkRef (hC : ∀ l, 0 ≤ C l) (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃)
    (X : Expo a0 l₀ α ε t₀) (hst : s₀ < t₀) (hu : |u0| ≤ U) (T : ℝ) :
    IsRef (mkConst C M a b a' b' N U α l₀) t₀ T (mkRef k xm u0 s₀ w₁ w₃) (mkRef k xm u0 s₀ w₁ w₃).a
      (cut s₀ fun t y => GG a b M N * rr ε p₁ q₁ p₃ q₃ t y) := by
  have hs : ∀ {t : ℝ}, t ∈ Icc t₀ T → s₀ < t := fun ht => lt_of_lt_of_le hst ht.1
  have hp : ∀ {t : ℝ}, t ∈ Icc t₀ T → 0 < t := fun ht => H.tpos (hs ht)
  have ha := mkRef_a (u0 := u0) H
  have haa : ∀ {t : ℝ}, s₀ < t → ∀ y, (mkRef k xm u0 s₀ w₁ w₃).a t y = uby k w₁ p₁ w₃ p₃ t y := fun ht y => by
    rw [ha, cut_of ht]
  have hG := GG_pos H.ha H.hb H.hM H.hN
  have hN := H.N0
  have hN1 := H.hN
  have hb := H.b0
  have hC0 := hC 0
  have hC1 := hC 1
  have hN3 : 1 ≤ N ^ 3 := one_le_pow₀ hN1
  have hNN : N ≤ N ^ 3 := le_self_pow₀ hN1 (by norm_num)
  have hN2 : N ^ 2 ≤ N ^ 3 := pow_le_pow_right₀ hN1 (by norm_num)
  have hpi := Real.pi_pos
  obtain ⟨f1, f2, f3, hf, bf⟩ := H.tb_D2
  obtain ⟨g1, g2, g3, hg, bg⟩ := H.ub_D2 u0
  obtain ⟨h1, h2, h3, hh, bh⟩ := H.hb_D2
  have Dτ : D2 s₀ (mkRef k xm u0 s₀ w₁ w₃).τ _ _ _ _ _ :=
    (hf.mono H.hs.le).congr fun t ht y => cut_of ht (tb k xm w₁ w₃) y
  have Du : D2 s₀ (mkRef k xm u0 s₀ w₁ w₃).u _ _ _ _ _ :=
    (hg.mono H.hs.le).congr fun t ht y => cut_of ht (ub k u0 w₁ w₃) y
  have Dθ : D2 s₀ (mkRef k xm u0 s₀ w₁ w₃).θ _ _ _ _ _ :=
    hh.congr fun t ht y => cut_of ht (hbar k xm w₁ w₃) y
  have hpres : ∀ {t : ℝ}, s₀ < t → ∀ y, (mkRef k xm u0 s₀ w₁ w₃).pres t y =
      hbar k xm w₁ w₃ t y / tb k xm w₁ w₃ t y := fun ht y => by
    show cut s₀ (hbar k xm w₁ w₃) _ y / cut s₀ (tb k xm w₁ w₃) _ y = _
    rw [cut_of ht, cut_of ht]
  have hr0 : ∀ {t : ℝ}, s₀ < t → ∀ y, (mkRef k xm u0 s₀ w₁ w₃).r₀ t y =
      ubt k w₁ p₁ w₃ p₃ t y + fP1 k (tb k xm w₁ w₃ t y) * tby k w₁ p₁ w₃ p₃ t y := fun ht y => by
    unfold Ref.r₀
    rw [(Du.ht _ ht y).deriv, show (mkRef k xm u0 s₀ w₁ w₃).pres _ = _ from funext (hpres ht), (H.pres_deriv ht y).deriv]
  have hCC : (mkConst C M a b a' b' N U α l₀).C = 6 * N ^ 3 + N ^ 4 * b + GG a b M N * (9 + 4 * C 1 + 2 * C 0) := rfl
  have c1 : 0 ≤ N ^ 4 * b := by positivity
  have c2 : 0 ≤ GG a b M N * (9 + 4 * C 1 + 2 * C 0) := by positivity
  have hCl : ∀ l, (mkConst C M a b a' b' N U α l₀).Cl l = (2 * (3 * N)) ^ l * C l +
    GG a b M N * ((2 * C l ^ (1 / l) + Real.pi ^ (1 / l)) / |1 - 1 / l| + 2 * C l) := fun l => rfl
  refine
    { smooth_τ := fun t ht y => cut_contDiffAt (hs ht) y (H.tb_smooth (hp ht) y)
      smooth_u := fun t ht y => cut_contDiffAt (hs ht) y (H.ub_smooth (hp ht) y)
      smooth_θ := fun t ht y => cut_contDiffAt (hs ht) y (H.hb_smooth (hs ht) y)
      box_τ := ?_
      box_u := ?_
      box_θ := ?_
      mass := ?_
      energy := ?_
      A_meas := by rw [ha]; exact cut_meas H.uby_cont
      A_nonneg := fun t ht y => by rw [haa (hs ht)]; exact H.uby_nonneg (hp ht) y
      slopes := ?_
      A_le := ?_
      A_int := ?_
      r_meas := cut_meas (H.rr_cont _)
      r_lower := ?_
      r₀_le := ?_
      r_le := ?_
      r_int₁ := ?_
      r_sup := ?_
      r_int := ?_ }
  · intro t ht y
    show min a' N⁻¹ ≤ cut s₀ (tb k xm w₁ w₃) t y ∧ cut s₀ (tb k xm w₁ w₃) t y ≤ b' + 7 * N + U
    rw [cut_of (hs ht)]
    have := H.box t (hs ht) y
    exact ⟨(min_le_left _ _).trans this.1, by linarith [this.2, abs_le_of hu]⟩
  · intro t ht y
    show |cut s₀ (ub k u0 w₁ w₃) t y| ≤ b' + 7 * N + U
    rw [cut_of (hs ht)]
    have s1 := H.fb.S_hi _ (H.m1 (hp ht) y)
    have s3 := H.fb.S_hi _ (H.m3 (hp ht) y)
    have : |ub k u0 w₁ w₃ t y| ≤ 3 * |fS k (-w₁ t y)| + 3 * |fS k (w₃ t y)| + |u0| := by
      unfold ub
      refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (le_of_eq ?_)) le_rfl)
      rw [abs_mul, abs_mul]; norm_num
    linarith [H.hb']
  · intro t ht y
    show min a' N⁻¹ ≤ cut s₀ (hbar k xm w₁ w₃) t y ∧ cut s₀ (hbar k xm w₁ w₃) t y ≤ b' + 7 * N + U
    rw [cut_of (hs ht)]
    have hbx := H.box t (hs ht) y
    exact ⟨(min_le_right _ _).trans (H.fb.H_lo _ hbx), by
      have := (le_abs_self _).trans (H.fb.H_hi _ hbx)
      show fH k (tb k xm w₁ w₃ t y) ≤ _
      linarith [H.hb', abs_le_of hu]⟩
  · intro t ht y
    rw [haa (hs ht), (Dτ.ht t (hs ht) y).deriv]
    exact H.tbt_eq (hp ht) y
  · intro t ht y
    rw [haa (hs ht), (Dθ.ht t (hs ht) y).deriv, hpres (hs ht), mul_fH1 k (H.tbpos (hs ht) y), H.tbt_eq (hp ht) y]
    rfl
  · intro t ht y
    have j1 := H.tby_abs (hp ht) y
    have j2 := H.P_le_uby (hp ht) y
    have j3 := H.uby_nonneg (hp ht) y
    have j4 := H.fb.H1_hi _ (H.box t (hs ht) y)
    rw [show (mkRef k xm u0 s₀ w₁ w₃).b t y = _ from (Dθ.hy t (hs ht) y).deriv, (Dτ.hy t (hs ht) y).deriv, haa (hs ht), hCC,
      abs_of_nonneg j3, abs_mul]
    set A := uby k w₁ p₁ w₃ p₃ t y
    have j5 : |tby k w₁ p₁ w₃ p₃ t y| ≤ N ^ 2 * A := by
      calc _ ≤ N * (p₁ t y + p₃ t y) := j1
        _ ≤ N * (N * A) := by gcongr
        _ = _ := by ring
    have j6 : |fH1 k (tb k xm w₁ w₃ t y)| * |tby k w₁ p₁ w₃ p₃ t y| ≤ N ^ 3 * A := by
      calc _ ≤ N * (N ^ 2 * A) := by gcongr
        _ = _ := by ring
    have j7 : N ^ 2 * A ≤ N ^ 3 * A := by gcongr
    have j8 : A ≤ N ^ 3 * A := le_mul_of_one_le_left j3 hN3
    have j9 : 0 ≤ N ^ 4 * b * A := by positivity
    have j10 : 0 ≤ GG a b M N * (9 + 4 * C 1 + 2 * C 0) * A := by positivity
    have j11 : 0 ≤ N ^ 3 * A := by positivity
    linarith
  · intro t ht y
    have ht0 := hp ht
    rw [haa (hs ht), hCC]
    refine (H.uby_hi (hp ht) y).trans ?_
    have i1 := H.W1.p1 t ht0 y
    have i3 := H.W3.p1 t ht0 y
    calc 3 * N * (p₁ t y + p₃ t y) ≤ 3 * N * (1 / t + 1 / t) := by gcongr
      _ = 6 * N / t := by ring
      _ ≤ _ := by gcongr; linarith
  · intro t ht l hl
    have ht0 := hp ht
    have hl0 : 0 < l := by linarith [show (1 : ℝ) ≤ l from hl]
    have hCll := hC l
    simp_rw [haa (hs ht)]
    have j : ∀ y, ENNReal.ofReal (uby k w₁ p₁ w₃ p₃ t y ^ l) ≤ ENNReal.ofReal ((3 * N * (p₁ t y + p₃ t y)) ^ l) := by
      intro y
      have := H.uby_nonneg ht0 y
      have := H.uby_hi ht0 y
      exact ENNReal.ofReal_le_ofReal (by gcongr)
    refine (lintegral_mono j).trans ((pp_int hC H.W1 H.W3 hl (by positivity) ht0).trans ?_)
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hCl]
    have : 0 ≤ GG a b M N * ((2 * C l ^ (1 / l) + Real.pi ^ (1 / l)) / |1 - 1 / l| + 2 * C l) := by positivity
    gcongr
    linarith
  · intro t ht y
    rw [cut_of (hs ht), haa (hs ht), hr0 (hs ht), Dτ.second_eq (hs ht), Du.second_eq (hs ht), Dθ.second_eq (hs ht)]
    exact H.r_low X.ε1 (hs ht) y (bf t (hp ht) y) (bg t (hp ht) y) (bh t (hs ht) y)
  · intro t ht y
    rw [haa (hs ht), hr0 (hs ht), hCC]
    refine (H.r0_le (hs ht) y).trans ?_
    have j2 := H.P_le_uby (hp ht) y
    have j3 := H.uby_nonneg (hp ht) y
    set A := uby k w₁ p₁ w₃ p₃ t y
    calc _ ≤ N ^ 3 * (b * (N * A)) := by
          gcongr
          refine (H.E_le' (hp ht) y).trans ?_
          gcongr
      _ = N ^ 4 * b * A := by ring
      _ ≤ _ := by
          gcongr
          have : 0 ≤ 6 * N ^ 3 := by positivity
          linarith
  · intro t ht y
    rw [cut_of (hs ht), hCC]
    have j1 := mul_le_mul_of_nonneg_left (rr_le5 X H.W1 H.W3 ht.1 y) hG.le
    have j2 : GG a b M N * 5 ≤ GG a b M N * (9 + 4 * C 1 + 2 * C 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hG.le
    have : 0 ≤ 6 * N ^ 3 := by positivity
    linarith
  · intro t ht
    simp_rw [cut_of (hs ht)]
    refine (rr_int1 hC X H.W1 H.W3 hG.le ht.1).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hCC]
    have j2 : GG a b M N * (4 * C 1 + 4) ≤ GG a b M N * (9 + 4 * C 1 + 2 * C 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hG.le
    have : 0 ≤ 6 * N ^ 3 := by positivity
    linarith
  · obtain ⟨g, hgm, hgr, hgi⟩ := rr_sup (T := T) hC X H.W1 H.W3 hG.le
    refine ⟨g, hgm, fun t ht y => by rw [cut_of (hs ht)]; exact hgr t ht y, hgi.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    rw [hCC]
    have := X.t0
    show _ ≤ _ * t₀ ^ (-α)
    have j2 : GG a b M N * (3 + 2 * C 0) ≤ GG a b M N * (9 + 4 * C 1 + 2 * C 0) :=
      mul_le_mul_of_nonneg_left (by linarith) hG.le
    have : 0 ≤ 6 * N ^ 3 := by positivity
    gcongr
    linarith
  · intro l hl
    have hl' : l₀ ≤ l := hl
    refine le_trans (le_of_eq ?_) ((rr_int (T := T) hC X H.W1 H.W3 hl' hG.le).trans (ENNReal.ofReal_le_ofReal ?_))
    · refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      simp_rw [cut_of (hs ht)]
    · rw [hCl]
      have := X.t0
      have := hC l
      show _ ≤ _ * t₀ ^ (-α)
      have j3 : 0 ≤ (2 * (3 * N)) ^ l * C l := by positivity
      gcongr
      linarith

end main

/-! ### The states -/

theorem state_bounds {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ 1 ∧ 1 ≤ b ∧ ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B →
      (midState L R).InBox m B → L.ρ / L.sound ^ 3 ∈ Icc a b ∧ a ≤ L.ρ / L.sound ^ 3 * midSound L R ^ 4 ∧
        L.ρ / L.sound ^ 3 * L.sound ^ 4 ≤ b ∧ L.ρ / L.sound ^ 3 * R.sound ^ 4 ≤ b := by
  set s := Real.sqrt (5 / 3 * m) with hs
  set S := Real.sqrt (5 / 3 * B) with hS
  have hB0 : 0 < B := by linarith
  have s0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have S0 : 0 < S := Real.sqrt_pos.2 (by positivity)
  refine ⟨min 1 (min (m / S ^ 3) (m / S ^ 3 * s ^ 4)), max 1 (max (B / s ^ 3) (B / s ^ 3 * S ^ 4)),
    lt_min one_pos (lt_min (by positivity) (by positivity)), min_le_left _ _, le_max_left _ _, ?_⟩
  intro L R hC hL hR hM
  obtain ⟨l1, l2, -, l3, l4⟩ := hL
  obtain ⟨-, -, -, r3, r4⟩ := hR
  obtain ⟨-, -, -, m3, -⟩ := hM
  have cL1 : s ≤ L.sound := Real.sqrt_le_sqrt (by linarith)
  have cL2 : L.sound ≤ S := Real.sqrt_le_sqrt (by linarith)
  have cR2 : R.sound ≤ S := Real.sqrt_le_sqrt (by linarith)
  have cR0 : 0 ≤ R.sound := Real.sqrt_nonneg _
  have cL0 : 0 < L.sound := lt_of_lt_of_le s0 cL1
  have cm0 := hC.noVacuum
  have cm1 : s ≤ midSound L R := by
    have h1 : m ≤ 3 / 5 * midSound L R ^ 2 := m3
    exact Real.sqrt_le_iff.2 ⟨cm0.le, by linarith⟩
  have hρ : 0 ≤ L.ρ := by linarith
  have k1 : m / S ^ 3 ≤ L.ρ / L.sound ^ 3 := by gcongr
  have k2 : L.ρ / L.sound ^ 3 ≤ B / s ^ 3 := by gcongr
  have k0 : 0 < L.ρ / L.sound ^ 3 := lt_of_lt_of_le (by positivity) k1
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans ((min_le_left _ _).trans k1)
  · exact k2.trans ((le_max_left _ _).trans (le_max_right _ _))
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    gcongr
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    gcongr
  · refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
    gcongr

/-- The centered wave in the mass coordinate (the same formula as `massWave`). -/
noncomputable def mW (L R : State) (η : ℝ) : State :=
  let k := L.ρ / L.sound ^ 3
  let c₁ := max (midSound L R) (min L.sound ((max 0 (-η) / k) ^ (1 / 4 : ℝ)))
  let c₃ := max (midSound L R) (min R.sound ((max 0 η / k) ^ (1 / 4 : ℝ)))
  isentropic L (c₁ + c₃ - midSound L R) (L.u + 3 * (L.sound - c₁) + 3 * (c₃ - midSound L R))

theorem neg_clamp {x z : ℝ} (h : x ≤ z) (η : ℝ) : -clamp (-z) (-x) η = clamp x z (-η) := by
  unfold clamp
  simp only [max_def, min_def]
  split_ifs <;> linarith

theorem fS_clamp {k cm c : ℝ} (hk : 0 < k) (hm : 0 < cm) (hc : cm ≤ c) (η : ℝ) :
    fS k (clamp (k * cm ^ 4) (k * c ^ 4) η) = max cm (min c ((max 0 η / k) ^ (1 / 4 : ℝ))) := by
  have hc0 : 0 < c := lt_of_lt_of_le hm hc
  have hmono : MonotoneOn (fS k) (Ici 0) := by
    intro x hx z hz hxz
    have hx' : 0 ≤ x := hx
    rw [fS_eq hk hx, fS_eq hk hz]
    gcongr
  have xm0 : 0 < k * cm ^ 4 := by positivity
  have xc0 : 0 < k * c ^ 4 := by positivity
  have e1 : clamp (k * cm ^ 4) (k * c ^ 4) η = max (k * cm ^ 4) (min (k * c ^ 4) (max 0 η)) := by
    unfold clamp
    rcases le_total 0 η with h | h
    · rw [max_eq_right h]
    · rw [max_eq_left h, min_eq_right xc0.le, max_eq_left xm0.le, max_eq_left ((min_le_right _ _).trans (h.trans xm0.le))]
  have m0 : (0 : ℝ) ≤ max 0 η := le_max_left _ _
  rw [e1, hmono.map_max xm0.le (le_min xc0.le m0), hmono.map_min xc0.le m0, fS_mass hk hm, fS_mass hk hc0, fS_eq hk m0]

theorem clamp_left {x z η : ℝ} (h : η ≤ x) : clamp x z η = x := by
  unfold clamp; exact max_eq_left ((min_le_right _ _).trans h)

/-- The centered wave in terms of the mass speeds of sound. -/
theorem massWave_eq {L R : State} (hC : RarefactionConnected L R) {k xm xL xR : ℝ} (hk : k = L.ρ / L.sound ^ 3)
    (hxm : xm = k * midSound L R ^ 4) (hxL : xL = k * L.sound ^ 4) (hxR : xR = k * R.sound ^ 4) (η : ℝ) :
    mW L R η = ⟨(fT k (-clamp (-xL) (-xm) η) + fT k (clamp xm xR η) - fT k xm)⁻¹,
      -3 * fS k (-clamp (-xL) (-xm) η) + 3 * fS k (clamp xm xR η) + (L.u + 3 * L.sound - 3 * midSound L R),
      fH k (fT k (-clamp (-xL) (-xm) η) + fT k (clamp xm xR η) - fT k xm)⟩ ∧
    ∃ X, (X = -clamp (-xL) (-xm) η ∨ X = clamp xm xR η) ∧
      fT k (-clamp (-xL) (-xm) η) + fT k (clamp xm xR η) - fT k xm = fT k X := by
  have cL0 : 0 < L.sound := lt_of_lt_of_le hC.noVacuum hC.first
  have hm := hC.noVacuum
  have hρ := hC.ρL
  have k0 : 0 < k := by rw [hk]; positivity
  have xm0 : 0 < xm := by rw [hxm]; positivity
  have hmL : xm ≤ xL := by rw [hxm, hxL]; have := hC.first; gcongr
  have hmR : xm ≤ xR := by rw [hxm, hxR]; have := hC.third; gcongr
  have e1 : fS k (-clamp (-xL) (-xm) η) = max (midSound L R) (min L.sound ((max 0 (-η) / k) ^ (1 / 4 : ℝ))) := by
    rw [neg_clamp hmL, hxm, hxL]; exact fS_clamp k0 hm hC.first _
  have e3 : fS k (clamp xm xR η) = max (midSound L R) (min R.sound ((max 0 η / k) ^ (1 / 4 : ℝ))) := by
    rw [hxm, hxR]; exact fS_clamp k0 hm hC.third _
  have em : fS k xm = midSound L R := by rw [hxm]; exact fS_mass k0 hm
  have p1 : 0 < -clamp (-xL) (-xm) η := by rw [neg_clamp hmL]; exact lt_of_lt_of_le xm0 (clamp_mem hmL _).1
  have p3 : 0 < clamp xm xR η := lt_of_lt_of_le xm0 (clamp_mem hmR _).1
  have hX : ∃ X, 0 < X ∧ (X = -clamp (-xL) (-xm) η ∨ X = clamp xm xR η) ∧
      fT k (-clamp (-xL) (-xm) η) + fT k (clamp xm xR η) - fT k xm = fT k X ∧
      fS k (-clamp (-xL) (-xm) η) + fS k (clamp xm xR η) - fS k xm = fS k X := by
    rcases le_total η 0 with h | h
    · have h3 : clamp xm xR η = xm := clamp_left (h.trans xm0.le)
      exact ⟨_, p1, Or.inl rfl, by rw [h3]; ring, by rw [h3]; ring⟩
    · have h3 : -clamp (-xL) (-xm) η = xm := by rw [neg_clamp hmL]; exact clamp_left (by linarith)
      exact ⟨_, p3, Or.inr rfl, by rw [h3]; ring, by rw [h3]; ring⟩
  obtain ⟨X, X0, hXe, hT, hS⟩ := hX
  refine ⟨?_, X, hXe, hT⟩
  have hc0 : 0 < fS k X := by rw [fS_eq k0 X0.le]; positivity
  rw [hT, fT_eq k0 X0, fH_eq k0 hc0, inv_inv]
  have hmw : mW L R η = isentropic L (fS k X)
      (L.u + 3 * (L.sound - fS k (-clamp (-xL) (-xm) η)) + 3 * (fS k (clamp xm xR η) - midSound L R)) := by
    rw [← hS, e1, e3, em, hk]; rfl
  rw [hmw]
  unfold isentropic
  ext
  · show L.ρ * (fS k X / L.sound) ^ 3 = k * fS k X ^ 3
    rw [hk]; field_simp
  · show L.u + 3 * (L.sound - fS k (-clamp (-xL) (-xm) η)) + 3 * (fS k (clamp xm xR η) - midSound L R) = _
    ring
  · rfl

/-! ### The distance to the centered wave -/

/-- The factor in the bound for the distance. -/
noncomputable def KK (a' N : ℝ) : ℝ := N / a' ^ 2 + 3 * N + N ^ 2

/-- The bound for the distance. -/
noncomputable def dd (a' N xL xm xR : ℝ) (w₁ w₃ : ℝ → ℝ → ℝ) (t y : ℝ) : ℝ :=
  KK a' N * (|w₁ t y - clamp (-xL) (-xm) (y / t)| + |w₃ t y - clamp xm xR (y / t)|)

theorem inv_lip {a' x z : ℝ} (ha : 0 < a') (hx : a' ≤ x) (hz : a' ≤ z) : |x⁻¹ - z⁻¹| ≤ |x - z| / a' ^ 2 := by
  have x0 : 0 < x := by linarith
  have z0 : 0 < z := by linarith
  have e : x⁻¹ - z⁻¹ = (z - x) / (x * z) := by field_simp
  rw [e, abs_div, abs_sub_comm, abs_of_pos (mul_pos x0 z0)]
  have : a' ^ 2 ≤ x * z := by rw [sq]; gcongr
  gcongr

section main

variable {C : ℝ → ℝ} {M ε a b a' b' N k xL xm xR s₀ u0 U a0 l₀ α t₀ : ℝ} {w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ}

theorem KK_pos (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) : 0 < KK a' N := by
  have := H.ha'
  have := H.N0
  unfold KK; positivity

theorem Par.c1 (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) (η : ℝ) :
    -clamp (-xL) (-xm) η ∈ Icc a b := by
  have h := clamp_mem (wm := -xL) (wp := -xm) (by linarith [H.mL]) η
  exact ⟨by linarith [h.2, H.hm], by linarith [h.1, H.hL]⟩

theorem Par.c3 (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) (η : ℝ) :
    clamp xm xR η ∈ Icc a b := by
  have h := clamp_mem H.mR η
  exact ⟨by linarith [h.1, H.hm], by linarith [h.2, H.hR]⟩

theorem ub_diff (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) {t : ℝ} (ht : 0 < t) (y : ℝ) {x₁ x₃ : ℝ}
    (h1 : x₁ ∈ Icc a b) (h3 : x₃ ∈ Icc a b) :
    |ub k u0 w₁ w₃ t y - (-3 * fS k x₁ + 3 * fS k x₃ + u0)| ≤ 3 * N * (|-w₁ t y - x₁| + |w₃ t y - x₃|) := by
  have hS : ∀ x ∈ Icc a b, HasDerivAt (fS k) (fS1 k x) x := fun x hx => fS_deriv k (lt_of_lt_of_le H.ha hx.1)
  have g1 := lip_of_deriv hS H.fb.S1_hi (H.m1 ht y) h1
  have g3 := lip_of_deriv hS H.fb.S1_hi (H.m3 ht y) h3
  have e : ub k u0 w₁ w₃ t y - (-3 * fS k x₁ + 3 * fS k x₃ + u0) =
      -3 * (fS k (-w₁ t y) - fS k x₁) + 3 * (fS k (w₃ t y) - fS k x₃) := by unfold ub; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, show |(-3 : ℝ)| = 3 by norm_num, show |(3 : ℝ)| = 3 by norm_num]
  linarith

theorem dist_le (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) {L R : State}
    (hC : RarefactionConnected L R) (hk : k = L.ρ / L.sound ^ 3) (hxm : xm = k * midSound L R ^ 4)
    (hxL : xL = k * L.sound ^ 4) (hxR : xR = k * R.sound ^ 4) (hu0 : u0 = L.u + 3 * L.sound - 3 * midSound L R)
    {t : ℝ} (ht : s₀ < t) (y : ℝ) :
    stateDist ((mkRef k xm u0 s₀ w₁ w₃).state t y) (mW L R (y / t)) ≤ dd a' N xL xm xR w₁ w₃ t y := by
  have ht0 := H.tpos ht
  have hN := H.N0
  have ha' := H.ha'
  obtain ⟨hmw, X, hX, hT⟩ := massWave_eq hC hk hxm hxL hxR (y / t)
  have c1 := H.c1 (y / t)
  have c3 := H.c3 (y / t)
  have hXm : X ∈ Icc a b := by rcases hX with h | h <;> rw [h] <;> assumption
  set x₁ := -clamp (-xL) (-xm) (y / t) with hx₁
  set x₃ := clamp xm xR (y / t) with hx₃
  set τR := fT k x₁ + fT k x₃ - fT k xm with hτR
  have hτ : τR ∈ Icc a' b' := by
    rw [hT]; exact ⟨by linarith [H.fb.T_lo _ hXm], by linarith [H.fb.T_hi _ hXm, H.hb']⟩
  have hs : (mkRef k xm u0 s₀ w₁ w₃).state t y = ⟨(tb k xm w₁ w₃ t y)⁻¹, ub k u0 w₁ w₃ t y, fH k (tb k xm w₁ w₃ t y)⟩ := by
    show State.mk (cut s₀ (tb k xm w₁ w₃) t y)⁻¹ (cut s₀ (ub k u0 w₁ w₃) t y) (cut s₀ (hbar k xm w₁ w₃) t y) = _
    rw [cut_of ht, cut_of ht, cut_of ht]; rfl
  have e1 : |w₁ t y - clamp (-xL) (-xm) (y / t)| = |-w₁ t y - x₁| := by
    rw [hx₁, ← abs_neg]; congr 1; ring
  have g1 := lip_of_deriv H.T_deriv H.fb.T1_hi (H.m1 ht0 y) c1
  have g3 := lip_of_deriv H.T_deriv H.fb.T1_hi (H.m3 ht0 y) c3
  have hbx := H.box t ht y
  have gT : |tb k xm w₁ w₃ t y - τR| ≤ N * (|-w₁ t y - x₁| + |w₃ t y - x₃|) := by
    have e : tb k xm w₁ w₃ t y - τR = (fT k (-w₁ t y) - fT k x₁) + (fT k (w₃ t y) - fT k x₃) := by
      rw [hτR]; unfold tb; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  have hH : ∀ x ∈ Icc a' b', HasDerivAt (fH k) (fH1 k x) x := fun x hx => fH_deriv k (lt_of_lt_of_le ha' hx.1)
  have gH := lip_of_deriv hH H.fb.H1_hi hbx hτ
  have gI := inv_lip ha' hbx.1 hτ.1
  have gu := ub_diff (u0 := u0) H ht0 y c1 c3
  rw [hs, hmw, ← hu0]
  unfold dd stateDist
  rw [e1]
  show |(tb k xm w₁ w₃ t y)⁻¹ - τR⁻¹| + |ub k u0 w₁ w₃ t y - (-3 * fS k x₁ + 3 * fS k x₃ + u0)| +
    |fH k (tb k xm w₁ w₃ t y) - fH k τR| ≤ _
  set e := |-w₁ t y - x₁| + |w₃ t y - x₃| with he
  have gI' : |tb k xm w₁ w₃ t y - τR| / a' ^ 2 ≤ N * e / a' ^ 2 := by gcongr
  have gH' : N * |tb k xm w₁ w₃ t y - τR| ≤ N * (N * e) := by gcongr
  have e2 : KK a' N * e = N * e / a' ^ 2 + 3 * N * e + N * (N * e) := by unfold KK; ring
  rw [e2]
  linarith

theorem dd_cont (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) :
    ContinuousOn (Function.uncurry (dd a' N xL xm xR w₁ w₃)) (Ioi s₀ ×ˢ univ) := by
  rintro ⟨t, y⟩ ⟨ht, -⟩
  have ht0 := H.tpos ht
  have e1 : ContinuousAt (fun z : ℝ × ℝ => z.2 / z.1) (t, y) :=
    continuousAt_snd.div continuousAt_fst ht0.ne'
  have hcl : ∀ x z : ℝ, Continuous (clamp x z) := fun x z =>
    continuous_const.max (continuous_const.min continuous_id)
  have f1 : ContinuousAt (fun z : ℝ × ℝ => clamp (-xL) (-xm) (z.2 / z.1)) (t, y) :=
    ContinuousAt.comp (g := clamp (-xL) (-xm)) (hcl _ _).continuousAt e1
  have f3 : ContinuousAt (fun z : ℝ × ℝ => clamp xm xR (z.2 / z.1)) (t, y) :=
    ContinuousAt.comp (g := clamp xm xR) (hcl _ _).continuousAt e1
  exact (continuousAt_const.mul (((H.cw1 ht0 y).continuousAt.sub f1).abs.add
    ((H.cw3 ht0 y).continuousAt.sub f3).abs)).continuousWithinAt

theorem e_le (X : Expo a0 l₀ α ε t₀) (hM : 1 ≤ M) {t : ℝ} (ht : t₀ ≤ t) {e : ℝ} (he : 0 ≤ e) (h : e ^ 2 ≤ M / (ε * t)) :
    e ≤ M * t ^ (-(1 / 3) : ℝ) := by
  have ht0 : 0 < t := lt_of_lt_of_le X.t0 ht
  have hε := X.ε0
  have h1 := X.cube ht
  set z := t ^ (-(1 / 3) : ℝ) with hz
  have z0 : 0 < z := Real.rpow_pos_of_pos ht0 _
  have hz3 : z ^ 3 * t = 1 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
    rw [Real.rpow_neg_one]; exact inv_mul_cancel₀ ht0.ne'
  have hzε : z ≤ ε := by
    have : z ^ 3 ≤ ε ^ 3 := le_of_mul_le_mul_right (by rw [hz3]; exact h1) ht0
    exact le_of_pow_le_pow_left₀ (by norm_num) hε.le this
  have h2 : 1 / (ε * t) ≤ z ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    calc 1 = z ^ 2 * (z * t) := by rw [← hz3]; ring
      _ ≤ _ := by gcongr
  have h3 : e ^ 2 ≤ (M * z) ^ 2 := by
    calc e ^ 2 ≤ M * (1 / (ε * t)) := by rw [mul_one_div]; exact h
      _ ≤ M * z ^ 2 := by gcongr
      _ ≤ M ^ 2 * z ^ 2 := by gcongr; exact le_self_pow₀ hM (by norm_num)
      _ = _ := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h3

theorem dd_sup (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) (X : Expo a0 l₀ α ε t₀)
    {t : ℝ} (ht : t₀ ≤ t) (y : ℝ) : dd a' N xL xm xR w₁ w₃ t y ≤ 2 * KK a' N * M * t ^ (-(1 / 3) : ℝ) := by
  have ht0 : 0 < t := lt_of_lt_of_le X.t0 ht
  have h1 := e_le X H.hM ht (abs_nonneg _) (H.W1.fan t ht0 y)
  have h3 := e_le X H.hM ht (abs_nonneg _) (H.W3.fan t ht0 y)
  have hK := KK_pos H
  unfold dd
  calc _ ≤ KK a' N * (M * t ^ (-(1 / 3) : ℝ) + M * t ^ (-(1 / 3) : ℝ)) := by gcongr
    _ = _ := by ring

theorem dd_int (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) (X : Expo a0 l₀ α ε t₀)
    {t : ℝ} (ht : t₀ ≤ t) :
    (∫⁻ y, ENNReal.ofReal (dd a' N xL xm xR w₁ w₃ t y ^ 2)) ≤ ENNReal.ofReal (4 * KK a' N ^ 2 * M) := by
  have ht0 : 0 < t := lt_of_lt_of_le X.t0 ht
  have hK := KK_pos H
  have hε := X.ε0
  have hM : 0 < M := by linarith [H.hM]
  have hsq : Real.sqrt (t / ε) / (ε * t) ≤ 1 := by
    rw [div_le_one (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hε]
    have := X.cube ht
    calc t = 1 * t := (one_mul t).symm
      _ ≤ ε ^ 3 * t * t := by gcongr
      _ = _ := by ring
  have i : ∀ {wm wp : ℝ} {w p q : ℝ → ℝ → ℝ}, Wv C M ε wm wp w p q →
      (∫⁻ y, ENNReal.ofReal (|w t y - clamp wm wp (y / t)| ^ 2)) ≤ ENNReal.ofReal M := fun W =>
    (W.fan2 t ht0).trans (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hM.le hsq))
  have h1 : ∀ y, ENNReal.ofReal (dd a' N xL xm xR w₁ w₃ t y ^ 2) ≤ ENNReal.ofReal (2 * KK a' N ^ 2) *
      (ENNReal.ofReal (|w₁ t y - clamp (-xL) (-xm) (y / t)| ^ 2) + ENNReal.ofReal (|w₃ t y - clamp xm xR (y / t)| ^ 2)) := by
    intro y
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold dd
    set e := |w₁ t y - clamp (-xL) (-xm) (y / t)|
    set e' := |w₃ t y - clamp xm xR (y / t)|
    have : (e + e') ^ 2 ≤ 2 * (e ^ 2 + e' ^ 2) := by nlinarith [sq_nonneg (e - e')]
    calc (KK a' N * (e + e')) ^ 2 = KK a' N ^ 2 * (e + e') ^ 2 := by ring
      _ ≤ KK a' N ^ 2 * (2 * (e ^ 2 + e' ^ 2)) := by gcongr
      _ = _ := by ring
  refine (lintegral_mono h1).trans ?_
  have m1 : Measurable fun y => ENNReal.ofReal (|w₁ t y - clamp (-xL) (-xm) (y / t)| ^ 2) := by
    have c1 : Continuous (w₁ t) := continuous_iff_continuousAt.2 fun y => (H.W1.d2.hy t ht0 y).continuousAt
    unfold clamp
    refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
    fun_prop
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left m1]
  refine (mul_le_mul_right (add_le_add (i H.W1) (i H.W3)) _).trans ?_
  rw [← ENNReal.ofReal_add hM.le hM.le, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

theorem u_mid (H : Par C M ε a b a' b' N k xL xm xR s₀ w₁ p₁ q₁ w₃ p₃ q₃) (X : Expo a0 l₀ α ε t₀)
    (hst : s₀ < t₀) {t : ℝ} (ht : t₀ ≤ t) :
    |(mkRef k xm u0 s₀ w₁ w₃).u t 0 - u0| ≤ 6 * N * M / a * t₀ ^ (1 / 3 : ℝ) / t := by
  have ht0 : 0 < t := lt_of_lt_of_le X.t0 ht
  have h := ub_diff (u0 := u0) H ht0 0 H.mm H.mm
  have e : -3 * fS k xm + 3 * fS k xm + u0 = u0 := by ring
  rw [e] at h
  have g3 := (H.apart3 ht0 le_rfl).1
  have g1 := (H.apart1 ht0 le_rfl).1
  have h3 : 0 ≤ w₃ t 0 - xm := by linarith [H.W3.lo t ht0 0]
  have h1 : 0 ≤ -w₁ t 0 - xm := by linarith [H.W1.hi t ht0 0]
  rw [abs_of_nonneg h3, abs_of_nonneg h1] at h
  show |cut s₀ (ub k u0 w₁ w₃) t 0 - u0| ≤ _
  rw [cut_of (lt_of_lt_of_le hst ht)]
  have ha := H.ha
  have hN := H.N0
  have hM : 0 < M := by linarith [H.hM]
  have hε := X.ε0
  calc _ ≤ 3 * N * (M / (a * (ε * t)) + M / (a * (ε * t))) := by
        refine h.trans ?_
        gcongr
        linarith
    _ = 6 * N * M / a * (1 / ε) / t := by field_simp; ring
    _ ≤ _ := by gcongr; exact X.inv_ε_le

end main

/-- The specific volume of the reference stays in a compact set. -/
theorem box_of {C : ℝ → ℝ} {M ε a b a' b' N k xL xm xR s₀ : ℝ} {w₁ p₁ q₁ w₃ p₃ q₃ : ℝ → ℝ → ℝ}
    (ha : 0 < a) (hε : 0 < ε) (hM : 1 ≤ M) (ha' : 0 < a') (hN : 1 ≤ N) (hL : xL ≤ b) (hR : xR ≤ b)
    (hm : a ≤ xm) (mL : xm ≤ xL) (mR : xm ≤ xR) (fb : FB a b a' b' N k) (W1 : Wv C M ε (-xL) (-xm) w₁ p₁ q₁)
    (W3 : Wv C M ε xm xR w₃ p₃ q₃) (hs : 0 < s₀) (hΛ : ∀ t > s₀, N * M / (a * a') ≤ ε * t) :
    ∀ t > s₀, ∀ y, tb k xm w₁ w₃ t y ∈ Icc a' b' := by
  intro t ht y
  have ht0 : 0 < t := hs.trans ht
  have hN0 : 0 < N := by linarith
  have hM0 : 0 < M := by linarith
  have xm0 : 0 < xm := by linarith
  have m1 : -w₁ t y ∈ Icc a b := ⟨by linarith [W1.hi t ht0 y], by linarith [W1.lo t ht0 y]⟩
  have m3 : w₃ t y ∈ Icc a b := ⟨by linarith [W3.lo t ht0 y], by linarith [W3.hi t ht0 y]⟩
  have mm : xm ∈ Icc a b := ⟨hm, mL.trans hL⟩
  have hT : ∀ x ∈ Icc a b, HasDerivAt (fT k) (fT1 k x) x := fun x hx => fT_deriv k (lt_of_lt_of_le ha hx.1)
  have g1 := lip_of_deriv hT fb.T1_hi m1 mm
  have g3 := lip_of_deriv hT fb.T1_hi m3 mm
  have h3 : 0 ≤ w₃ t y - xm := by linarith [W3.lo t ht0 y]
  have h1 : 0 ≤ -w₁ t y - xm := by linarith [W1.hi t ht0 y]
  rw [abs_of_nonneg h1] at g1
  rw [abs_of_nonneg h3] at g3
  have hat : a * t ≤ xm * t := by gcongr
  have hat0 : 0 < a * t := by positivity
  have small : N * (M / (ε * (a * t))) ≤ a' := by
    have h := hΛ t ht
    rw [div_le_iff₀ (by positivity)] at h
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    calc N * M ≤ ε * t * (a * a') := h
      _ = _ := by ring
  have t1 := fb.T_lo _ m1
  have t3 := fb.T_lo _ m3
  have tm := fb.T_lo _ mm
  have t1' := fb.T_hi _ m1
  have t3' := fb.T_hi _ m3
  constructor
  · rcases le_total y 0 with hy | hy
    · have g := (W3.sideR xm0 t ht0 y hy).1
      have g' : M / (ε * (-y + xm * t)) ≤ M / (ε * (a * t)) := by gcongr; linarith
      have := (abs_le.1 (g3.trans (mul_le_mul_of_nonneg_left (g.trans g') hN0.le))).1
      unfold tb; linarith
    · have g := (W1.sideL (by linarith) t ht0 y hy).1
      rw [neg_neg] at g
      have g' : M / (ε * (y + xm * t)) ≤ M / (ε * (a * t)) := by gcongr; linarith
      have g'' : -w₁ t y - xm ≤ M / (ε * (a * t)) := by linarith
      have := (abs_le.1 (g1.trans (mul_le_mul_of_nonneg_left g'' hN0.le))).1
      unfold tb; linarith
  · unfold tb; linarith

end GasFollowsEuler.WaveAux
