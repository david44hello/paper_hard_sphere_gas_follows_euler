-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.MeansAuxVel

public import GasFollowsEuler.Steps.MassCoord

public import GasFollowsEuler.Steps.Global

public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

/-!
# Auxiliary lemmas for Proposition 4.5: the reference near a point `(t, a)` with a large `t`

Its slopes are at most `C / t`. So along a subsequence it converges to one Maxwellian, uniformly for bounded `(t, x)`.
-/

namespace GasFollowsEuler.MeansAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The constant in the bounds for the slopes. -/
noncomputable def slopeC (c : RefConst) : ℝ := c.C ^ 2 * (1 + c.B / c.m + c.B / c.m ^ 2)

lemma slopeC_nonneg {c : RefConst} (hc : c.Good) : 0 ≤ slopeC c := by
  have := hc.m_pos; have := hc.one_le_B
  unfold slopeC; positivity

section

variable {k : ℝ → ℝ → ℝ} {t₀ T : ℝ}

lemma diff_y (hk : ∀ t ∈ Icc t₀ T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) {t : ℝ} (ht : t ∈ Icc t₀ T) (y : ℝ) :
    DifferentiableAt ℝ (k t) y := by
  have h1 : DifferentiableAt ℝ (Function.uncurry k) (t, y) := (hk t ht y).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun y' : ℝ => (t, y')) y := by fun_prop
  exact h1.comp y h2

lemma diff_t (hk : ∀ t ∈ Icc t₀ T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) {t : ℝ} (ht : t ∈ Icc t₀ T) (y : ℝ) :
    DifferentiableAt ℝ (fun s => k s y) t := by
  have h1 : DifferentiableAt ℝ (Function.uncurry k) (t, y) := (hk t ht y).differentiableAt (by norm_num)
  have h2 : DifferentiableAt ℝ (fun s : ℝ => (s, y)) t := by fun_prop
  exact h1.comp t h2

lemma mvt_two (hk : ∀ t ∈ Icc t₀ T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) {t t' δ : ℝ} (ht : t ∈ Icc t₀ T)
    (ht' : t' ∈ Icc t₀ T) (htt : t ≤ t') (h1 : ∀ s ∈ Icc t t', ∀ y, |deriv (k s) y| ≤ δ)
    (h2 : ∀ s ∈ Icc t t', ∀ y, |deriv (fun s' => k s' y) s| ≤ δ) (y y' : ℝ) :
    |k t' y' - k t y| ≤ δ * (|t' - t| + |y' - y|) := by
  have e1 : |k t' y' - k t' y| ≤ δ * |y' - y| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := k t') (C := δ) (s := univ) (x := y) (y := y')
      (fun x _ => diff_y hk ht' x) (fun x _ => h1 t' ⟨htt, le_rfl⟩ x) convex_univ (mem_univ _) (mem_univ _)
    simpa [Real.norm_eq_abs] using this
  have e2 : |k t' y - k t y| ≤ δ * |t' - t| := by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s => k s y) (C := δ) (s := Icc t t') (x := t) (y := t')
      (fun x hx => diff_t hk ⟨ht.1.trans hx.1, hx.2.trans ht'.2⟩ y) (fun x hx => h2 x hx y) (convex_Icc _ _)
      ⟨le_rfl, htt⟩ ⟨htt, le_rfl⟩
    simpa [Real.norm_eq_abs] using this
  have e3 := abs_sub_le (k t' y') (k t' y) (k t y)
  linarith

end

/-- All first derivatives of the reference are at most `C / t`. -/
lemma slope_bounds {c : RefConst} (hc : c.Good) {t₀ T : ℝ} (ht₀ : 1 ≤ t₀) {F : Ref} {r : ℝ → ℝ → ℝ}
    (hR : IsRef c t₀ T F F.a r) {t : ℝ} (ht : t ∈ Icc t₀ T) (y : ℝ) :
    (|deriv (F.τ t) y| ≤ slopeC c / t ∧ |deriv (F.u t) y| ≤ slopeC c / t ∧ |deriv (F.θ t) y| ≤ slopeC c / t) ∧
    |deriv (fun s => F.τ s y) t| ≤ slopeC c / t ∧ |deriv (fun s => F.u s y) t| ≤ slopeC c / t ∧
      |deriv (fun s => F.θ s y) t| ≤ slopeC c / t := by
  have ht1 : 0 < t := by linarith [ht.1]
  have hm := hc.m_pos
  have hB : 0 < c.B := by linarith [hc.one_le_B]
  have hC : 0 < c.C := by linarith [hc.one_le_C]
  set S₀ := c.C ^ 2 / t with hS₀
  have hS : 0 ≤ S₀ := by positivity
  have hD : slopeC c / t = S₀ + S₀ * (c.B / c.m) + S₀ * (c.B / c.m ^ 2) := by rw [hS₀, slopeC]; ring
  have hq1 : 0 ≤ S₀ * (c.B / c.m) := by positivity
  have hq2 : 0 ≤ S₀ * (c.B / c.m ^ 2) := by positivity
  have hA : c.C * F.a t y ≤ S₀ := by
    have := mul_le_mul_of_nonneg_left (hR.A_le t ht y) hC.le
    calc _ ≤ c.C * (c.C / t) := this
      _ = S₀ := by rw [hS₀]; ring
  have hsl := (hR.slopes t ht y).trans hA
  have h1 := abs_nonneg (F.a t y)
  have h2 := abs_nonneg (deriv (F.τ t) y)
  have h3 := abs_nonneg (F.b t y)
  obtain ⟨hτ1, hτ2⟩ := hR.box_τ t ht y
  obtain ⟨hθ1, hθ2⟩ := hR.box_θ t ht y
  have hτ : 0 < F.τ t y := hm.trans_le hτ1
  have hθ : 0 < F.θ t y := hm.trans_le hθ1
  have hpres : |F.pres t y| ≤ c.B / c.m := by
    rw [Ref.pres, abs_of_pos (by positivity)]
    gcongr
  have hpy : |deriv (F.pres t) y| ≤ S₀ * (c.B / c.m ^ 2) := by
    have hd : HasDerivAt (F.pres t) ((deriv (F.θ t) y * F.τ t y - F.θ t y * deriv (F.τ t) y) / F.τ t y ^ 2) y :=
      (diff_y hR.smooth_θ ht y).hasDerivAt.div (diff_y hR.smooth_τ ht y).hasDerivAt hτ.ne'
    rw [hd.deriv, abs_div, abs_of_pos (by positivity : 0 < F.τ t y ^ 2)]
    have h4 : |deriv (F.θ t) y * F.τ t y - F.θ t y * deriv (F.τ t) y| ≤ S₀ * c.B := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hτ, abs_of_pos hθ]
      have h5 : |deriv (F.θ t) y| * F.τ t y ≤ |deriv (F.θ t) y| * c.B := by gcongr
      have h6 : F.θ t y * |deriv (F.τ t) y| ≤ c.B * |deriv (F.τ t) y| := by gcongr
      have h7 : |deriv (F.θ t) y| + |deriv (F.τ t) y| ≤ S₀ := by
        have : |deriv (F.θ t) y| = |F.b t y| := rfl
        rw [this]; linarith
      nlinarith
    calc _ ≤ S₀ * c.B / c.m ^ 2 := by gcongr
      _ = _ := by ring
  have hr₀ : |F.r₀ t y| ≤ S₀ := (hR.r₀_le t ht y).trans hA
  have ha : |deriv (F.u t) y| ≤ S₀ := by
    have : |deriv (F.u t) y| = |F.a t y| := rfl
    rw [this]; linarith
  have hb : |deriv (F.θ t) y| ≤ S₀ := by
    have : |deriv (F.θ t) y| = |F.b t y| := rfl
    rw [this]; linarith
  rw [hD]
  refine ⟨⟨by linarith, by linarith, by linarith⟩, ?_, ?_, ?_⟩
  · rw [hR.mass t ht y]; linarith
  · have h8 : deriv (fun s => F.u s y) t = F.r₀ t y - deriv (F.pres t) y := by rw [Ref.r₀]; ring
    rw [h8]
    refine (abs_sub _ _).trans ?_
    linarith
  · rw [hR.energy t ht y, abs_mul, abs_mul]
    have h9 : |-(2 / 3 : ℝ)| ≤ 1 := by rw [abs_neg, abs_of_pos] <;> norm_num
    have h10 : |F.a t y| ≤ S₀ := by linarith
    calc _ ≤ 1 * (c.B / c.m) * S₀ := by gcongr
      _ ≤ _ := by linarith

section

variable {c : RefConst} {m B K p W H₂ t₀ : ℝ} {L R : State} {F : Ref} {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

/-- The solution on a bounded time interval. -/
lemma sol_restrict (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) {T : ℝ} : IsSolution 1 p t₀ (Icc t₀ T) f f₀ where
  meas := hf.sol.meas
  nonneg t ht := hf.sol.nonneg t ht.1
  bounded T' hT' := hf.sol.bounded T' hT'.1
  init := hf.sol.init
  mild := hf.sol.mild.mono fun z hz t ht => hz t ht.1

lemma coord_restrict {x₀ : ℝ} (hy : IsMassCoord t₀ x₀ (Ici t₀) f y) {T : ℝ} : IsMassCoord t₀ x₀ (Icc t₀ T) f y where
  base := hy.base
  space t ht := hy.space t ht.1
  time := hy.time.mono fun x hx t ht => hx t ht.1
  cont := hy.cont.mono (prod_mono Icc_subset_Ici_self subset_rfl)

/-- The mass coordinate is Lipschitz continuous for all times. -/
lemma coord_lip (hp : 6 < p) (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) :
    ∃ Ky : ℝ, 0 ≤ Ky ∧ ∀ t ≥ t₀, ∀ t' ∈ Icc t (t + 1), ∀ x x' : ℝ, |y t' x' - y t x| ≤ Ky * (1 + |x' - x|) := by
  obtain ⟨Ky, hKy⟩ := massCoord_lipschitz hp (max W 0) (le_max_right _ _)
  refine ⟨Ky, Ky.2, fun t ht t' ht' x x' => ?_⟩
  have h1 := hKy t₀ t' _ f f₀ y (ht.le.trans ht'.1) (sol_restrict hf)
    (fun s hs => (hf.norm s hs.1).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) (coord_restrict hf.coord)
  have h2 := h1.dist_le_mul (t', x') ⟨⟨ht.le.trans ht'.1, le_rfl⟩, mem_univ _⟩ (t, x) ⟨⟨ht, ht'.1⟩, mem_univ _⟩
  rw [Real.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h2
  refine h2.trans (mul_le_mul_of_nonneg_left (max_le ?_ ?_) Ky.2)
  · rw [abs_of_nonneg (by linarith [ht'.1])]
    linarith [ht'.2, abs_nonneg (x' - x)]
  · linarith

/-- The parameters of the reference at `(t, x)`. -/
noncomputable def refPar (F : Ref) (y : ℝ → ℝ → ℝ) (t x : ℝ) : Par := ((F.τ t (y t x))⁻¹, F.u t (y t x) • e1, F.θ t (y t x))

lemma refGas_eq (F : Ref) (y : ℝ → ℝ → ℝ) (t : ℝ) (z : Phase) : refGas F y t z = mx (refPar F y t z.1) z.2 := rfl

/-- Along a subsequence the reference converges to one Maxwellian. -/
lemma ref_limit (hp : 6 < p) (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) {t a : ℕ → ℝ} (ht₀ : ∀ n, t₀ ≤ t n)
    (ht : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ zi : Par, 0 < zi.1 ∧ 0 < zi.2.2 ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Phase,
      Tendsto (fun n => refGas F y (t (φ n) + s) (a (φ n) + z.1, z.2)) atTop (𝓝 (mx zi z.2)) := by
  obtain ⟨r, hr⟩ := hf.ref
  obtain ⟨Ky, hKy0, hKy⟩ := coord_lip hp hf
  have hc := hf.good
  let w : ℝ → ℝ → ℝ × ℝ × ℝ := fun s x => (F.τ s (y s x), F.u s (y s x), F.θ s (y s x))
  have hbox : ∀ n, w (t n) (a n) ∈ Icc c.m c.B ×ˢ (Icc (-c.B) c.B ×ˢ Icc c.m c.B) := fun n =>
    ⟨(hr _ (ht₀ n)).box_τ _ ⟨ht₀ n, le_rfl⟩ _, abs_le.mp ((hr _ (ht₀ n)).box_u _ ⟨ht₀ n, le_rfl⟩ _),
      (hr _ (ht₀ n)).box_θ _ ⟨ht₀ n, le_rfl⟩ _⟩
  obtain ⟨wi, hwi, φ, hφ, hlim⟩ := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).tendsto_subseq hbox
  have h1 : 0 < wi.1 := hc.m_pos.trans_le hwi.1.1
  have h2 : 0 < wi.2.2 := hc.m_pos.trans_le hwi.2.2.1
  refine ⟨φ, hφ, (wi.1⁻¹, wi.2.1 • e1, wi.2.2), inv_pos.mpr h1, h2, fun s hs z => ?_⟩
  have htφ := ht.comp hφ.tendsto_atTop
  -- the distance to the value at the center
  let δ : ℕ → ℝ := fun n => slopeC c / t (φ n) * (1 + Ky * (1 + |z.1|))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := slopeC c)).div_atTop htφ).mul_const (1 + Ky * (1 + |z.1|))
    rwa [zero_mul] at this
  have hbd : ∀ (k : ℝ → ℝ → ℝ), (∀ T ≥ t₀, ∀ t ∈ Icc t₀ T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) →
      (∀ T ≥ t₀, ∀ t ∈ Icc t₀ T, ∀ y, |deriv (k t) y| ≤ slopeC c / t ∧ |deriv (fun s => k s y) t| ≤ slopeC c / t) →
      ∀ n, |k (t (φ n) + s) (y (t (φ n) + s) (a (φ n) + z.1)) - k (t (φ n)) (y (t (φ n)) (a (φ n)))| ≤ δ n := by
    intro k hk hd n
    set tn := t (φ n)
    have htn : t₀ ≤ tn := ht₀ _
    have htn0 : 0 < tn := by linarith [hf.t₀_ge]
    have hT : t₀ ≤ tn + s := by linarith [hs.1]
    have hle : ∀ q ∈ Icc tn (tn + s), slopeC c / q ≤ slopeC c / tn := fun q hq =>
      div_le_div_of_nonneg_left (slopeC_nonneg hc) htn0 hq.1
    have h3 := mvt_two (hk _ hT) (δ := slopeC c / tn) (t := tn) (t' := tn + s) ⟨htn, by linarith [hs.1]⟩ ⟨hT, le_rfl⟩
      (by linarith [hs.1]) (fun q hq y' => ((hd _ hT q ⟨htn.trans hq.1, hq.2⟩ y').1).trans (hle q hq))
      (fun q hq y' => ((hd _ hT q ⟨htn.trans hq.1, hq.2⟩ y').2).trans (hle q hq))
      (y tn (a (φ n))) (y (tn + s) (a (φ n) + z.1))
    refine h3.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (div_nonneg (slopeC_nonneg hc) htn0.le))
    · rw [add_sub_cancel_left, abs_of_nonneg hs.1]; exact hs.2
    · have := hKy tn htn (tn + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩ (a (φ n)) (a (φ n) + z.1)
      rwa [add_sub_cancel_left] at this
  have hconv : ∀ (k : ℝ → ℝ → ℝ) (l : ℝ), (∀ T ≥ t₀, ∀ t ∈ Icc t₀ T, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (t, y)) →
      (∀ T ≥ t₀, ∀ t ∈ Icc t₀ T, ∀ y, |deriv (k t) y| ≤ slopeC c / t ∧ |deriv (fun s => k s y) t| ≤ slopeC c / t) →
      Tendsto (fun n => k (t (φ n)) (y (t (φ n)) (a (φ n)))) atTop (𝓝 l) →
      Tendsto (fun n => k (t (φ n) + s) (y (t (φ n) + s) (a (φ n) + z.1))) atTop (𝓝 l) := by
    intro k l hk hd hl
    have h3 := (squeeze_zero_norm (hbd k hk hd) hδ).add hl
    rw [zero_add] at h3
    exact h3.congr fun n => sub_add_cancel _ _
  have hsb := fun T (hT : T ≥ t₀) t (ht : t ∈ Icc t₀ T) y => slope_bounds hc hf.t₀_ge (hr T hT) ht y
  have l1 := hconv F.τ wi.1 (fun T hT => (hr T hT).smooth_τ) (fun T hT t ht y => ⟨(hsb T hT t ht y).1.1, (hsb T hT t ht y).2.1⟩)
    ((continuous_fst.tendsto _).comp hlim)
  have l2 := hconv F.u wi.2.1 (fun T hT => (hr T hT).smooth_u) (fun T hT t ht y => ⟨(hsb T hT t ht y).1.2.1, (hsb T hT t ht y).2.2.1⟩)
    ((continuous_snd.fst.tendsto _).comp hlim)
  have l3 := hconv F.θ wi.2.2 (fun T hT => (hr T hT).smooth_θ) (fun T hT t ht y => ⟨(hsb T hT t ht y).1.2.2, (hsb T hT t ht y).2.2.2⟩)
    ((continuous_snd.snd.tendsto _).comp hlim)
  simp_rw [refGas_eq]
  exact tendsto_mx ((l1.inv₀ h1.ne').prodMk_nhds ((l2.smul_const e1).prodMk_nhds l3)) h2 z.2

/-- The reference at one time is measurable. -/
lemma measurable_refGas (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) {t : ℝ} (ht : t₀ ≤ t) : Measurable (refGas F y t) := by
  obtain ⟨r, hr⟩ := hf.ref
  have hR := hr t ht
  have hy : Continuous (y t) := by
    have h1 := hf.coord.cont.comp_continuous (f := fun x : ℝ => (t, x)) (by fun_prop) (fun x => ⟨ht, mem_univ _⟩)
    exact h1
  have hk : ∀ k : ℝ → ℝ → ℝ, (∀ s ∈ Icc t₀ t, ∀ y, ContDiffAt ℝ 2 (Function.uncurry k) (s, y)) →
      Measurable (fun x => k t (y t x)) := by
    intro k hk
    have h2 : Continuous (k t) := continuous_iff_continuousAt.mpr fun y' => (diff_y hk ⟨ht, le_rfl⟩ y').continuousAt
    exact (h2.comp hy).measurable
  have h3 : Measurable (refPar F y t) :=
    (hk _ hR.smooth_τ).inv.prodMk (((hk _ hR.smooth_u).smul_const e1).prodMk (hk _ hR.smooth_θ))
  have hmx : Measurable (fun q : Par × Vec3 => mx q.1 q.2) := by
    unfold mx maxwellian; fun_prop
  exact hmx.comp ((h3.comp measurable_fst).prodMk measurable_snd)

/-- One integrable function bounds the reference at all times and points. -/
lemma refGas_le (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) :
    ∃ G₀ : Vec3 → ℝ, Integrable (fun v => ang v ^ 2 * G₀ v) ∧
      ∀ t ≥ t₀, ∀ z : Phase, 0 ≤ refGas F y t z ∧ refGas F y t z ≤ G₀ z.2 := by
  obtain ⟨r, hr⟩ := hf.ref
  have hm := hf.good.m_pos
  have hB : 0 < c.B := by linarith [hf.good.one_le_B]
  set A₀ : ℝ := c.m⁻¹ * (2 * Real.pi * c.m) ^ (-(3 : ℝ) / 2) * Real.exp (c.B / 2)
  have hA₀ : 0 ≤ A₀ := by positivity
  refine ⟨fun v => A₀ * Real.exp (-(1 / (4 * c.B)) * ‖v‖ ^ 2), ?_, fun t ht z => ?_⟩
  · have h1 : Integrable (fun v : Vec3 => (A₀ * (1 + 8 * c.B)) * Real.exp (-(1 / (8 * c.B)) * ‖v‖ ^ 2)) :=
      (integrable_exp_neg_mul_sq_vec3 (by positivity)).const_mul _
    have hma : Measurable (ang : Vec3 → ℝ) := by unfold ang angR; fun_prop
    refine h1.mono' ((hma.pow_const 2).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (by positivity), ang_sq]
    have h2 : 1 + ‖v‖ ^ 2 ≤ (1 + 8 * c.B) * Real.exp (1 / (8 * c.B) * ‖v‖ ^ 2) := by
      have h3 := Real.add_one_le_exp (1 / (8 * c.B) * ‖v‖ ^ 2)
      have h4 : 0 ≤ 1 / (8 * c.B) * ‖v‖ ^ 2 := by positivity
      have h5 : ‖v‖ ^ 2 = 8 * c.B * (1 / (8 * c.B) * ‖v‖ ^ 2) := by field_simp
      nlinarith
    have h6 : Real.exp (-(1 / (4 * c.B)) * ‖v‖ ^ 2) =
        Real.exp (-(1 / (8 * c.B)) * ‖v‖ ^ 2) * Real.exp (-(1 / (8 * c.B)) * ‖v‖ ^ 2) := by
      rw [← Real.exp_add]; congr 1; field_simp; ring
    have h7 : Real.exp (1 / (8 * c.B) * ‖v‖ ^ 2) * Real.exp (-(1 / (8 * c.B)) * ‖v‖ ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    beta_reduce
    rw [h6]
    have h8 : 0 < Real.exp (-(1 / (8 * c.B)) * ‖v‖ ^ 2) := Real.exp_pos _
    set E := Real.exp (-(1 / (8 * c.B)) * ‖v‖ ^ 2)
    calc (1 + ‖v‖ ^ 2) * (A₀ * (E * E)) ≤ ((1 + 8 * c.B) * Real.exp (1 / (8 * c.B) * ‖v‖ ^ 2)) * (A₀ * (E * E)) := by gcongr
      _ = A₀ * (1 + 8 * c.B) * E * (Real.exp (1 / (8 * c.B) * ‖v‖ ^ 2) * E) := by ring
      _ = _ := by rw [h7, mul_one]
  · have hR := hr t ht
    obtain ⟨hτ1, -⟩ := hR.box_τ t ⟨ht, le_rfl⟩ (y t z.1)
    obtain ⟨hθ1, hθ2⟩ := hR.box_θ t ⟨ht, le_rfl⟩ (y t z.1)
    have hu := hR.box_u t ⟨ht, le_rfl⟩ (y t z.1)
    rw [refGas_eq]
    set τ := F.τ t (y t z.1)
    set θ := F.θ t (y t z.1)
    set u := F.u t (y t z.1)
    have hτ : 0 < τ := hm.trans_le hτ1
    have hθ : 0 < θ := hm.trans_le hθ1
    have hz : refPar F y t z.1 = (τ⁻¹, u • e1, θ) := rfl
    rw [hz]
    refine ⟨(mx_pos (inv_pos.mpr hτ) hθ _).le, ?_⟩
    have hU : ‖u • e1‖ ≤ c.B := by
      rw [norm_smul, e1, stdBasis_norm, mul_one]; exact hu
    have h1 : -‖z.2 - u • e1‖ ^ 2 / (2 * θ) ≤ c.B / 2 + -(1 / (4 * c.B)) * ‖z.2‖ ^ 2 := by
      have h2 : ‖z.2‖ ^ 2 ≤ 2 * ‖z.2 - u • e1‖ ^ 2 + 2 * c.B ^ 2 := by
        have h3 : ‖z.2‖ ≤ ‖z.2 - u • e1‖ + ‖u • e1‖ := by
          have := norm_add_le (z.2 - u • e1) (u • e1)
          rwa [sub_add_cancel] at this
        have h4 : ‖z.2‖ ≤ ‖z.2 - u • e1‖ + c.B := h3.trans (by linarith)
        nlinarith [norm_nonneg z.2, norm_nonneg (z.2 - u • e1), sq_nonneg (‖z.2 - u • e1‖ - c.B)]
      have h5 : ‖z.2 - u • e1‖ ^ 2 / (2 * c.B) ≤ ‖z.2 - u • e1‖ ^ 2 / (2 * θ) := by gcongr
      have h6 : ‖z.2‖ ^ 2 / (4 * c.B) ≤ ‖z.2 - u • e1‖ ^ 2 / (2 * c.B) + c.B / 2 := by
        have h7 : ‖z.2 - u • e1‖ ^ 2 / (2 * c.B) + c.B / 2 = (2 * ‖z.2 - u • e1‖ ^ 2 + 2 * c.B ^ 2) / (4 * c.B) := by
          field_simp; ring
        rw [h7]; gcongr
      rw [neg_div]
      have h8 : -(1 / (4 * c.B)) * ‖z.2‖ ^ 2 = -(‖z.2‖ ^ 2 / (4 * c.B)) := by ring
      rw [h8]
      linarith
    unfold mx maxwellian
    simp only
    have h9 : (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) ≤ (2 * Real.pi * c.m) ^ (-(3 : ℝ) / 2) := by
      refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by norm_num)
      gcongr
    calc τ⁻¹ * (2 * Real.pi * θ) ^ (-(3 : ℝ) / 2) * Real.exp (-‖z.2 - u • e1‖ ^ 2 / (2 * θ))
        ≤ c.m⁻¹ * (2 * Real.pi * c.m) ^ (-(3 : ℝ) / 2) * Real.exp (c.B / 2 + -(1 / (4 * c.B)) * ‖z.2‖ ^ 2) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring

/-- The bound for the entropy, for the square roots. -/
lemma ent_sqrt (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) :
    ∃ Hb : ℝ≥0∞, Hb ≠ ⊤ ∧ ∀ t ≥ t₀,
      (∫⁻ z : Phase, ENNReal.ofReal ((Real.sqrt (f t z) - Real.sqrt (refGas F y t z)) ^ 2)) ≤ Hb := by
  obtain ⟨r, hr⟩ := hf.ref
  have hm := hf.good.m_pos
  have hm' : ENNReal.ofReal c.m ≠ 0 := by simpa using hm
  refine ⟨(ENNReal.ofReal c.m)⁻¹ * ENNReal.ofReal H₂,
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr hm') ENNReal.ofReal_ne_top, fun t ht => ?_⟩
  have hR := hr t ht
  rw [← ENNReal.mul_le_iff_le_inv hm' ENNReal.ofReal_ne_top]
  refine le_trans ?_ (hf.ent t ht)
  have hms : Measurable fun z : Phase => ENNReal.ofReal ((Real.sqrt (f t z) - Real.sqrt (refGas F y t z)) ^ 2) :=
    (((hf.sol.meas.comp (measurable_const.prodMk measurable_id)).sqrt.sub (measurable_refGas hf ht).sqrt).pow_const 2).ennreal_ofReal
  rw [← lintegral_const_mul _ hms]
  refine lintegral_mono fun z => ?_
  rw [← ENNReal.ofReal_mul hm.le]
  apply ENNReal.ofReal_le_ofReal
  have hθ := (hR.box_θ t ⟨ht, le_rfl⟩ (y t z.1)).1
  have hτ := (hR.box_τ t ⟨ht, le_rfl⟩ (y t z.1)).1
  have hpos : 0 < refGas F y t z := mx_pos (z := refPar F y t z.1) (inv_pos.mpr (hm.trans_le hτ)) (hm.trans_le hθ) _
  have h1 := sqrt_sub_sq_le_relDensity (hf.sol.nonneg t ht z) hpos
  exact mul_le_mul hθ h1 (sq_nonneg _) (hm.le.trans hθ)

end

end GasFollowsEuler.MeansAux
