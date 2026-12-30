-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux8

public import Mathlib.Analysis.Calculus.MeanValue

public import Mathlib.MeasureTheory.Function.LpSpace.Basic

@[expose] public section

/-! # Tools for the initial layer, 11: the datum as a smooth function of `x` -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The space `L^∞(ℝ³)`. -/
noncomputable abbrev Linf := Lp ℝ ∞ (volume : Measure Vec3)

lemma wsup_eq (p : ℝ) {g : Vec3 → ℝ} (hg : Measurable g) :
    weightedSupENNVel p g = eLpNorm (fun v => ang v ^ p * g v) ∞ volume := by
  have hm : Measurable (fun v => ang v ^ p * g v) := (measurable_ang.pow_const p).mul hg
  rw [eLpNorm_exponent_top hm.aestronglyMeasurable]
  unfold weightedSupENNVel eLpNormEssSup
  congr 1; ext v
  rw [Real.enorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos (ang_pos v) p)]

lemma memLp_w {p : ℝ} {g : Vec3 → ℝ} (hg : Measurable g) (hb : weightedSupENNVel p g < ⊤) :
    MemLp (fun v => ang v ^ p * g v) ∞ (volume : Measure Vec3) :=
  (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr (by rw [← wsup_eq p hg]; exact hb)

/-- Differences of functions with values in `L^∞`. -/
def dE {E : Type*} [AddCommGroup E] : List ℝ → (ℝ → E) → ℝ → E
  | [], V => V
  | r :: rs, V => dE rs (fun x => V (x + r) - V x)

lemma dE_comm {E : Type*} [AddCommGroup E] (rs : List ℝ) (r : ℝ) : ∀ V : ℝ → E,
    dE rs (fun x => V (x + r) - V x) = fun x => dE rs V (x + r) - dE rs V x := by
  induction rs with
  | nil => intro V; rfl
  | cons s rs ih =>
    intro V
    change dE rs (fun x => (V (x + s + r) - V (x + s)) - (V (x + r) - V x)) = _
    have e : (fun x => (V (x + s + r) - V (x + s)) - (V (x + r) - V x)) =
        fun x => (fun x => V (x + s) - V x) (x + r) - (fun x => V (x + s) - V x) x := by
      ext x; dsimp only; rw [add_right_comm x s r]; abel
    rw [e]
    exact ih (fun x => V (x + s) - V x)

lemma dE_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (rs : List ℝ) : ∀ {V V' : ℝ → E},
    (∀ x, HasDerivAt V (V' x) x) → ∀ x, HasDerivAt (dE rs V) (dE rs V' x) x := by
  induction rs with
  | nil => intro V V' h; exact h
  | cons r rs ih =>
    intro V V' h
    refine ih fun x => ?_
    exact ((h (x + r)).comp_add_const x r).sub (h x)

lemma dE_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : ℕ → ℝ → E} (hV : ∀ n x, HasDerivAt (V n) (V (n + 1) x) x)
    {K : ℕ → ℝ} (hK : ∀ n x, ‖V n x‖ ≤ K n) (rs : List ℝ) (hr : ∀ r ∈ rs, r ∈ Icc (0 : ℝ) 1) :
    ∀ n x, ‖dE rs (V n) x‖ ≤ K (n + rs.length) := by
  induction rs with
  | nil => intro n x; exact hK n x
  | cons r rs ih =>
    intro n x
    have ih := ih fun s hs => hr s (List.mem_cons_of_mem _ hs)
    obtain ⟨h0, h1⟩ := hr r List.mem_cons_self
    change ‖dE rs (fun x => V n (x + r) - V n x) x‖ ≤ _
    rw [dE_comm]
    have h2 := dE_deriv rs (hV n)
    have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := dE rs (V n)) (f' := dE rs (V (n + 1))) (s := univ)
      (C := K (n + 1 + rs.length)) (fun y _ => (h2 y).hasDerivWithinAt) (fun y _ => ih (n + 1) y) convex_univ
      (mem_univ x) (mem_univ (x + r))
    have hK0 : 0 ≤ K (n + 1 + rs.length) := (norm_nonneg _).trans (ih (n + 1) x)
    have e : n + (r :: rs).length = n + 1 + rs.length := by rw [List.length_cons]; omega
    rw [e]
    refine h3.trans ?_
    rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_nonneg h0]
    exact mul_le_of_le_one_right hK0 h1

/-- The differences of `g` and the ones of the curve in `L^∞`. -/
lemma dE_dl {p : ℝ} (rs : List ℝ) : ∀ {g : Phase → ℝ} {V : ℝ → Linf}, (∀ x, V x =ᵐ[volume] fun v => ang v ^ p * g (x, v)) →
    ∀ x, dE rs V x =ᵐ[volume] fun v => ang v ^ p * dl rs g (x, v) := by
  induction rs with
  | nil => intro g V h; exact h
  | cons r rs ih =>
    intro g V h
    refine ih (g := df r g) fun x => ?_
    filter_upwards [Lp.coeFn_sub (V (x + r)) (V x), h (x + r), h x] with v h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]; unfold df; ring

lemma linf_ae (u : Linf) : ∀ᵐ v : Vec3, |u v| ≤ ‖u‖ := by
  have h := ae_le_eLpNormEssSup (f := u) (μ := (volume : Measure Vec3))
  have hfin : eLpNormEssSup u (volume : Measure Vec3) ≠ ⊤ := by
    rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
    exact ((memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mp (Lp.memLp u)).ne
  filter_upwards [h] with v hv
  have h1 := ENNReal.toReal_mono hfin hv
  rw [toReal_enorm, Real.norm_eq_abs] at h1
  rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
  exact h1

lemma vb_of_linf {p C : ℝ} {g : Vec3 → ℝ} {u : Linf} (h : u =ᵐ[volume] fun v => ang v ^ p * g v) (hu : ‖u‖ ≤ C) : VB p C g := by
  filter_upwards [h, linf_ae u] with v h1 h2
  have hpos := Real.rpow_pos_of_pos (ang_pos v) p
  rw [h1, abs_mul, abs_of_pos hpos] at h2
  rw [Real.rpow_neg (ang_pos v).le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact h2.trans hu

/-- The datum as a smooth curve in `L^∞` with bounded derivatives. -/
lemma far_curve {p L₀ : ℝ} {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) :
    ∃ (U : ℕ → ℝ → Linf) (K : ℕ → ℝ), (∀ x, U 0 x =ᵐ[volume] fun v => ang v ^ p * F x v) ∧
      (∀ n x, HasDerivAt (U n) (U (n + 1) x) x) ∧ ∀ n x, ‖U n x‖ ≤ K n := by
  obtain ⟨D, hD0, hDm, hDb, hDd⟩ := hF.smooth
  have hmem : ∀ n x, MemLp (fun v => ang v ^ p * D n x v) ∞ (volume : Measure Vec3) := fun n x =>
    memLp_w ((hDm n).comp (measurable_const.prodMk measurable_id)) (hDb n x)
  set U : ℕ → ℝ → Linf := fun n x => (hmem n x).toLp _ with hU
  have hUae : ∀ n x, U n x =ᵐ[volume] fun v => ang v ^ p * D n x v := fun n x => (hmem n x).coeFn_toLp
  have hderiv : ∀ n x, HasDerivAt (U n) (U (n + 1) x) x := by
    intro n x
    rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hDd n x)
    rw [ENNReal.toReal_zero] at h1
    refine h1.congr fun r => ?_
    simp only [Function.comp_apply]
    have hDn : ∀ n x, Measurable (D n x) := fun n x => (hDm n).comp (measurable_const.prodMk measurable_id)
    have hDq : Measurable (fun v => (D n (x + r) v - D n x v) / r - D (n + 1) x v) :=
      (((hDn n (x + r)).sub (hDn n x)).div_const r).sub (hDn (n + 1) x)
    rw [Lp.norm_def, wsup_eq p hDq]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (r⁻¹ • (U n (x + r) - U n x)) (U (n + 1) x), Lp.coeFn_smul r⁻¹ (U n (x + r) - U n x),
      Lp.coeFn_sub (U n (x + r)) (U n x), hUae n (x + r), hUae n x, hUae (n + 1) x] with v h2 h3 h4 h5 h6 h7
    rw [h2, Pi.sub_apply, h3, Pi.smul_apply, h4, Pi.sub_apply, h5, h6, h7, smul_eq_mul]
    ring
  set L : ℝ := max L₀ 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  have hLL : L₀ ≤ L := le_max_left _ _
  -- constant far away
  have hright : ∀ n, ∀ x > L, ∀ y > L, U n x = U n y := by
    intro n
    induction n with
    | zero =>
      intro x hx y hy
      obtain ⟨S, hS⟩ := hF.right
      refine Lp.ext ?_
      filter_upwards [hUae 0 x, hUae 0 y] with v h1 h2
      rw [h1, h2, hD0, hS x (by linarith), hS y (by linarith)]
    | succ n ih =>
      have hz : ∀ x > L, U (n + 1) x = 0 := fun x hx => by
        refine (hderiv n x).unique ?_
        refine (hasDerivAt_const x (U n x)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hx] with y hy
        exact ih y hy x hx
      intro x hx y hy
      rw [hz x hx, hz y hy]
  have hleft : ∀ n, ∀ x < -L, ∀ y < -L, U n x = U n y := by
    intro n
    induction n with
    | zero =>
      intro x hx y hy
      obtain ⟨S, hS⟩ := hF.left
      refine Lp.ext ?_
      filter_upwards [hUae 0 x, hUae 0 y] with v h1 h2
      rw [h1, h2, hD0, hS x (by linarith), hS y (by linarith)]
    | succ n ih =>
      have hz : ∀ x < -L, U (n + 1) x = 0 := fun x hx => by
        refine (hderiv n x).unique ?_
        refine (hasDerivAt_const x (U n x)).congr_of_eventuallyEq ?_
        filter_upwards [Iio_mem_nhds hx] with y hy
        exact ih y hy x hx
      intro x hx y hy
      rw [hz x hx, hz y hy]
  have hbd : ∀ n, ∃ K : ℝ, ∀ x, ‖U n x‖ ≤ K := by
    intro n
    have hc : ContinuousOn (U n) (Icc (-(L + 1)) (L + 1)) := fun x _ => (hderiv n x).continuousAt.continuousWithinAt
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    refine ⟨K, fun x => ?_⟩
    by_cases h1 : L < x
    · rw [hright n x h1 (L + 1) (by linarith)]; exact hK _ ⟨by linarith, le_rfl⟩
    · by_cases h2 : x < -L
      · rw [hleft n x h2 (-(L + 1)) (by linarith)]; exact hK _ ⟨le_rfl, by linarith⟩
      · exact hK x ⟨by linarith, by linarith⟩
  choose K hK using hbd
  exact ⟨U, K, fun x => by rw [← hD0]; exact hUae 0 x, hderiv, hK⟩

/-- The datum in the units of the mean free path. -/
noncomputable def scF (F : ℝ → Vec3 → ℝ) (t₀ : ℝ) (z : Phase) : ℝ := F (z.1 / t₀) z.2

lemma scF_meas {F : ℝ → Vec3 → ℝ} (hF : Measurable (Function.uncurry F)) (t₀ : ℝ) : Measurable (scF F t₀) :=
  hF.comp ((measurable_fst.div_const t₀).prodMk measurable_snd)

/-- **The differences of the datum**, and its Lipschitz bound. -/
lemma far_diff {p L₀ : ℝ} {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) :
    ∃ K : ℕ → ℝ, (∀ n, 0 ≤ K n) ∧ (∀ x, VB p (K 0) (F x)) ∧ (∀ x y, VB p (K 1 * |x - y|) (fun v => F x v - F y v)) ∧
      ∀ t₀ ≥ (1 : ℝ), ∀ k, DB p k (scF F t₀) (K k * (1 / t₀) ^ k) := by
  obtain ⟨U, K, hU0, hUd, hUK⟩ := far_curve hF
  have hK0 : ∀ n, 0 ≤ K n := fun n => (norm_nonneg _).trans (hUK n 0)
  refine ⟨K, hK0, fun x => vb_of_linf (hU0 x) (hUK 0 x), fun x y => ?_, ?_⟩
  · have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := U 0) (f' := U 1) (s := univ)
      (C := K 1) (fun y _ => (hUd 0 y).hasDerivWithinAt) (fun y _ => hUK 1 y) convex_univ (mem_univ y) (mem_univ x)
    refine vb_of_linf (u := U 0 x - U 0 y) ?_ h1
    filter_upwards [Lp.coeFn_sub (U 0 x) (U 0 y), hU0 x, hU0 y] with v h2 h3 h4
    rw [h2, Pi.sub_apply, h3, h4]; ring
  · intro t₀ ht₀ k rs h1 h2
    have ht : 0 < t₀ := by linarith
    set τ : ℝ := 1 / t₀ with hτ
    have hτ0 : 0 < τ := by positivity
    have hV : ∀ n x, HasDerivAt (fun x => τ ^ n • U n (τ * x)) (τ ^ (n + 1) • U (n + 1) (τ * x)) x := by
      intro n x
      have h3 : HasDerivAt (fun x : ℝ => τ * x) τ x := by simpa using (hasDerivAt_id x).const_mul τ
      have h4 := ((hUd n (τ * x)).scomp x h3).const_smul (τ ^ n)
      rw [smul_smul, ← pow_succ] at h4
      exact h4
    have hB : ∀ n x, ‖τ ^ n • U n (τ * x)‖ ≤ K n * τ ^ n := fun n x => by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
      exact mul_le_mul_of_nonneg_right (hUK n _) (by positivity)
    have h5 := dE_bound (V := fun n x => τ ^ n • U n (τ * x)) (K := fun n => K n * τ ^ n) hV hB rs h2 0
    have h6 : ∀ x, (fun x => τ ^ 0 • U 0 (τ * x)) x =ᵐ[volume] fun v => ang v ^ p * scF F t₀ (x, v) := fun x => by
      have e : (fun x => τ ^ 0 • U 0 (τ * x)) x = U 0 (x / t₀) := by
        dsimp only; rw [pow_zero, one_smul, hτ, one_div_mul_eq_div]
      rw [e]; exact hU0 (x / t₀)
    have h7 := dE_dl rs h6
    refine PB.of_slice (dl_meas rs (scF_meas hF.meas t₀)) (Eventually.of_forall fun x => ?_)
    refine vb_of_linf (h7 x) ((h5 x).trans (le_of_eq ?_))
    rw [zero_add, h1]

lemma GBox.mono {m B m' B' : ℝ} {g : Vec3 → ℝ} (h : GBox m B g) (hm : m' ≤ m) (hB : B ≤ B') : GBox m' B' g := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := h
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- The parameters of the datum lie in a box. -/
lemma far_box {p L₀ : ℝ} (hp : 6 < p) {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) :
    ∃ m B : ℝ, 0 < m ∧ m ≤ 1 ∧ 1 ≤ B ∧ ∀ x, GBox m B (F x) := by
  obtain ⟨K, hK, h0, h1, _⟩ := far_diff hF
  have hFm : ∀ x, Measurable (F x) := fun x => hF.meas.comp (measurable_const.prodMk measurable_id)
  -- continuity
  have hcont : ∀ x, Tendsto (fun y => |dens (F y) - dens (F x)| + ‖meanV (F y) - meanV (F x)‖ + |tempV (F y) - tempV (F x)|)
      (𝓝 x) (𝓝 0) := by
    intro x
    obtain ⟨hd, hθ⟩ := hF.pos x
    set m : ℝ := min 1 (min (dens (F x)) (tempV (F x))) with hm
    set B : ℝ := 1 + dens (F x) + ‖meanV (F x)‖ + tempV (F x) with hB
    have hm0 : 0 < m := lt_min one_pos (lt_min hd hθ)
    have hB1 : 1 ≤ B := by have := norm_nonneg (meanV (F x)); linarith
    have hbox : GBox m B (F x) := by
      have := norm_nonneg (meanV (F x))
      exact ⟨(min_le_right _ _).trans (min_le_left _ _), by linarith, by linarith, (min_le_right _ _).trans (min_le_right _ _), by linarith⟩
    obtain ⟨r, hr, C, hC, h⟩ := par_lip hp hm0 (min_le_left _ _) hB1
    have hlim : Tendsto (fun y => C * (K 1 * |y - x|)) (𝓝 x) (𝓝 0) := by
      have : Continuous fun y : ℝ => C * (K 1 * |y - x|) := by fun_prop
      have h2 := this.tendsto x
      simpa using h2
    refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_ hlim
    have hev : ∀ᶠ y in 𝓝 x, K 1 * |y - x| ≤ r := by
      have : Continuous fun y : ℝ => K 1 * |y - x| := by fun_prop
      have h2 := this.tendsto x
      simp only [sub_self, abs_zero, mul_zero] at h2
      exact (h2.eventually (gt_mem_nhds hr)).mono fun y hy => hy.le
    filter_upwards [hev] with y hy
    exact (h (F y) (F x) (K 0) _ (hFm y) (hFm x) (h0 y) (h0 x) hbox (h1 y x) hy).2
  have c1 : Continuous fun x => dens (F x) := continuous_iff_continuousAt.mpr fun x => by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) (hcont x))
    rw [Real.norm_eq_abs]; have := norm_nonneg (meanV (F y) - meanV (F x)); have := abs_nonneg (tempV (F y) - tempV (F x)); linarith
  have c2 : Continuous fun x => ‖meanV (F x)‖ := continuous_norm.comp (continuous_iff_continuousAt.mpr fun x => by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) (hcont x))
    have := abs_nonneg (dens (F y) - dens (F x)); have := abs_nonneg (tempV (F y) - tempV (F x)); linarith)
  have c3 : Continuous fun x => tempV (F x) := continuous_iff_continuousAt.mpr fun x => by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) (hcont x))
    rw [Real.norm_eq_abs]; have := norm_nonneg (meanV (F y) - meanV (F x)); have := abs_nonneg (dens (F y) - dens (F x)); linarith
  set L : ℝ := max L₀ 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  have hLL : L₀ ≤ L := le_max_left _ _
  have hne : (Icc (-L) L).Nonempty := ⟨0, by linarith, hL0⟩
  have hred : ∀ x, ∃ y ∈ Icc (-L) L, F x = F y := by
    intro x
    rcases le_total x (-L) with h | h
    · obtain ⟨S, hS⟩ := hF.left
      exact ⟨-L, ⟨le_rfl, by linarith⟩, by rw [hS x (by linarith), hS (-L) (by linarith)]⟩
    · rcases le_total L x with h' | h'
      · obtain ⟨S, hS⟩ := hF.right
        exact ⟨L, ⟨by linarith, le_rfl⟩, by rw [hS x (by linarith), hS L (by linarith)]⟩
      · exact ⟨x, ⟨h, h'⟩, rfl⟩
  obtain ⟨x₁, _, h₁⟩ := isCompact_Icc.exists_isMinOn hne (c1.min c3).continuousOn
  obtain ⟨x₂, _, h₂⟩ := isCompact_Icc.exists_isMaxOn hne ((c1.add c2).add c3).continuousOn
  have hp1 := hF.pos x₁
  have hp2 := hF.pos x₂
  refine ⟨min 1 (min (dens (F x₁)) (tempV (F x₁))), 1 + (dens (F x₂) + ‖meanV (F x₂)‖ + tempV (F x₂)),
    lt_min one_pos (lt_min hp1.1 hp1.2), min_le_left _ _, by have := norm_nonneg (meanV (F x₂)); linarith [hp2.1, hp2.2], fun x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := hred x
  rw [hxy]
  have e1 : min (dens (F x₁)) (tempV (F x₁)) ≤ min (dens (F y)) (tempV (F y)) := h₁ hy
  have e2 : dens (F y) + ‖meanV (F y)‖ + tempV (F y) ≤ dens (F x₂) + ‖meanV (F x₂)‖ + tempV (F x₂) := h₂ hy
  have e3 := hF.pos y
  have e4 := norm_nonneg (meanV (F y))
  have e5 := min_le_right (1 : ℝ) (min (dens (F x₁)) (tempV (F x₁)))
  exact ⟨e5.trans (e1.trans (min_le_left _ _)), by linarith, by linarith, e5.trans (e1.trans (min_le_right _ _)), by linarith⟩

/-- The state of the datum and its Maxwellian. -/
lemma far_state {p L₀ : ℝ} {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) (x : ℝ) : (gasState (F x)).gas = locMax (F x) := by
  unfold State.gas locMax gasState
  dsimp only
  rw [← hF.parallel x]

lemma far_inbox {p L₀ m B : ℝ} {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) {x : ℝ} (h : GBox m B (F x)) :
    (gasState (F x)).InBox m B := by
  obtain ⟨b1, b2, b3, b4, b5⟩ := h
  refine ⟨b1, b2, ?_, b4, b5⟩
  rw [hF.parallel x, norm_smul, e1_norm, mul_one, Real.norm_eq_abs] at b3
  exact b3

/-- The Maxwellians of the datum are Lipschitz functions of `x`. -/
lemma far_lip {p L₀ m B : ℝ} (hp : 6 < p) {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F) (hm : 0 < m) (hm1 : m ≤ 1) (hB : 1 ≤ B)
    (hbox : ∀ x, GBox m B (F x)) : ∃ C ≥ (1 : ℝ), ∀ x y v,
      |(gasState (F x)).gas v - (gasState (F y)).gas v| ≤ C * |x - y| * Real.exp (-bet B * ‖v‖ ^ 2) := by
  obtain ⟨K, hK, h0, h1, _⟩ := far_diff hF
  have hFm : ∀ x, Measurable (F x) := fun x => hF.meas.comp (measurable_const.prodMk measurable_id)
  obtain ⟨r, hr, C₁, hC₁, h⟩ := par_lip hp hm hm1 hB
  obtain ⟨C₂, hC₂, h'⟩ := mx_lip hm hB
  have hK1 := hK 1
  set c : ℝ := C₁ * K 1 + 4 * B * (K 1 / r) with hc
  have hB0 : 0 < B := by linarith
  have hc0 : 0 ≤ c := by positivity
  have key : ∀ x y, |dens (F x) - dens (F y)| + ‖meanV (F x) - meanV (F y)‖ + |tempV (F x) - tempV (F y)| ≤ c * |x - y| := by
    intro x y
    have hxy := abs_nonneg (x - y)
    rcases le_total (K 1 * |x - y|) r with h3 | h3
    · refine (h (F x) (F y) (K 0) _ (hFm x) (hFm y) (h0 x) (h0 y) (hbox y) (h1 x y) h3).2.trans ?_
      have : 0 ≤ 4 * B * (K 1 / r) * |x - y| := by positivity
      rw [hc]; nlinarith
    · obtain ⟨a1, a2, a3, a4, a5⟩ := hbox x
      obtain ⟨b1, b2, b3, b4, b5⟩ := hbox y
      have e1 : |dens (F x) - dens (F y)| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
      have e2 : |tempV (F x) - tempV (F y)| ≤ B := abs_le.mpr ⟨by linarith, by linarith⟩
      have e3 : ‖meanV (F x) - meanV (F y)‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith)
      have e4 : 1 ≤ K 1 / r * |x - y| := by rw [div_mul_eq_mul_div, one_le_div hr]; exact h3
      have e5 : 4 * B * 1 ≤ 4 * B * (K 1 / r * |x - y|) := mul_le_mul_of_nonneg_left e4 (by positivity)
      have e6 : 0 ≤ C₁ * K 1 * |x - y| := by positivity
      rw [hc]; nlinarith
  refine ⟨max 1 (C₂ * c), le_max_left _ _, fun x y v => ?_⟩
  rw [far_state hF x, far_state hF y]
  refine (h' _ _ _ _ _ _ (hbox x) (hbox y) v).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  calc _ ≤ C₂ * (c * |x - y|) := mul_le_mul_of_nonneg_left (key x y) (by linarith)
    _ = C₂ * c * |x - y| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)

end GasFollowsEuler.LayerAux
