-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux8

public import GasFollowsEuler.Steps.LayerEstimatesAux12

public import GasFollowsEuler.Steps.ChangeRef

public import GasFollowsEuler.Steps.SmoothFlow

public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-! # Tools for Theorem 1.1: change of the units, uniqueness, change of the reference, bounds for a smooth flow -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-! ### Shift in time -/

lemma sol_tshift {p a b : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (h : IsSolution 1 p a (Icc a b) f f₀) (c : ℝ) :
    IsSolution 1 p (a + c) (Icc (a + c) (b + c)) (fun t => f (t - c)) f₀ where
  meas := h.meas.comp ((measurable_fst.sub_const c).prodMk measurable_snd)
  nonneg := fun t ht z => h.nonneg _ ⟨by linarith [ht.1], by linarith [ht.2]⟩ z
  bounded := fun T hT => by
    obtain ⟨W, hW⟩ := h.bounded (T - c) ⟨by linarith [hT.1], by linarith [hT.2]⟩
    exact ⟨W, fun t ht => hW _ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  init := by rw [add_sub_cancel_right]; exact h.init
  mild := by
    filter_upwards [h.mild] with z hz t ht
    obtain ⟨h1, h2⟩ := hz (t - c) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have e : ∀ s : ℝ, z.1 + (s - (a + c)) * z.2 0 = z.1 + (s - c - a) * z.2 0 := fun s => by ring
    simp only [e, add_sub_cancel_right]
    constructor
    · have h3 := h1.comp_sub_right c
      rw [sub_add_cancel] at h3
      exact h3
    · have h3 := intervalIntegral.integral_comp_sub_right (a := a + c) (b := t)
        (fun s => Q (fun w => f s (z.1 + (s - a) * z.2 0, w)) z.2) c
      rw [add_sub_cancel_right] at h3
      rw [h2, ← h3]

/-! ### Change of the unit of length -/

/-- The scaling `(x, v) ↦ (c x, v)`. -/
noncomputable def scE (c : ℝ) (hc : c ≠ 0) : Phase ≃ᵐ Phase where
  toFun := fun z => (z.1 * c, z.2)
  invFun := fun z => (z.1 / c, z.2)
  left_inv := fun z => Prod.ext (by dsimp only; field_simp) rfl
  right_inv := fun z => Prod.ext (by dsimp only; field_simp) rfl
  measurable_toFun := by dsimp only [Equiv.coe_fn_mk]; fun_prop
  measurable_invFun := by dsimp only [Equiv.coe_fn_symm_mk]; fun_prop

lemma scE_map (c : ℝ) (hc : c ≠ 0) : Measure.map (scE c hc) (volume : Measure Phase) = ENNReal.ofReal |c⁻¹| • (volume : Measure Phase) := by
  ext A hA
  rw [Measure.map_apply (scE c hc).measurable hA, Measure.smul_apply, smul_eq_mul, Measure.volume_eq_prod,
    Measure.prod_apply_symm ((scE c hc).measurable hA), Measure.prod_apply_symm hA, ← lintegral_const_mul _ (measurable_measure_prodMk_right hA)]
  congr 1; ext v
  have h := Real.volume_preimage_mul_right hc ((fun x : ℝ => ((x, v) : Phase)) ⁻¹' A)
  rw [← h]; rfl

lemma ae_scale {P : Phase → Prop} (h : ∀ᵐ z : Phase, P z) {c : ℝ} (hc : c ≠ 0) : ∀ᵐ z : Phase, P (z.1 * c, z.2) := by
  have h1 : ∀ᵐ z ∂(Measure.map (scE c hc) (volume : Measure Phase)), P z := by
    rw [scE_map]; exact Measure.smul_absolutelyContinuous.ae_le h
  exact ae_of_ae_map (scE c hc).measurable.aemeasurable h1

lemma pb_scale {p A c : ℝ} (hc : c ≠ 0) {g : Phase → ℝ} (h : PB p A g) : PB p A (fun z => g (z.1 * c, z.2)) :=
  ae_scale (P := fun z => |g z| ≤ A * ang z.2 ^ (-p)) h hc

lemma relEnt_scale {c : ℝ} (hc : 0 < c) (g M : Phase → ℝ) :
    relEnt (fun z => g (z.1 * c, z.2)) (fun z => M (z.1 * c, z.2)) = ENNReal.ofReal c⁻¹ * relEnt g M := by
  unfold relEnt
  have h := lintegral_map_equiv (μ := (volume : Measure Phase)) (fun z => ENNReal.ofReal (relDensity (g z) (M z))) (scE c hc.ne')
  rw [scE_map, lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.mpr hc)] at h
  rw [h]; rfl

lemma to_eps {p T t₀ : ℝ} (ht₀ : 0 < t₀) (hT : 0 ≤ T) {G : ℝ → Phase → ℝ} {G₀ : Phase → ℝ}
    (h : IsSolution 1 p 0 (Icc 0 (T * t₀)) G G₀) :
    IsSolution t₀⁻¹ p 0 (Icc 0 T) (fun s z => G (s * t₀) (z.1 * t₀, z.2)) (fun z => G₀ (z.1 * t₀, z.2)) := by
  refine (solution_scaling ht₀ hT).mpr ?_
  have h1 := sol_tshift h t₀
  have e1 : (fun (t : ℝ) (z : Phase) => G ((t / t₀ - 1) * t₀) (z.1 / t₀ * t₀, z.2)) = fun t => G (t - t₀) := by
    ext t z
    rw [div_mul_cancel₀ _ ht₀.ne', show (t / t₀ - 1) * t₀ = t - t₀ by field_simp]
  have e2 : (fun z : Phase => G₀ (z.1 / t₀ * t₀, z.2)) = G₀ := by ext z; rw [div_mul_cancel₀ _ ht₀.ne']
  have e3 : (1 + T) * t₀ = T * t₀ + t₀ := by ring
  rw [zero_add] at h1
  dsimp only
  rw [e1, e2, e3]
  exact h1

lemma of_eps {p T t₀ : ℝ} (ht₀ : 0 < t₀) (hT : 0 ≤ T) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (h : IsSolution t₀⁻¹ p 0 (Icc 0 T) f f₀) :
    IsSolution 1 p 0 (Icc 0 (T * t₀)) (fun t z => f (t / t₀) (z.1 / t₀, z.2)) (fun z => f₀ (z.1 / t₀, z.2)) := by
  have h1 := sol_tshift ((solution_scaling ht₀ hT).mp h) (-t₀)
  have e1 : (fun (t : ℝ) => (fun (t : ℝ) (z : Phase) => f (t / t₀ - 1) (z.1 / t₀, z.2)) (t - -t₀)) =
      fun t z => f (t / t₀) (z.1 / t₀, z.2) := by
    ext t z
    dsimp only
    rw [show (t - -t₀) / t₀ - 1 = t / t₀ by field_simp; ring]
  have e2 : t₀ + -t₀ = 0 := by ring
  have e3 : (1 + T) * t₀ + -t₀ = T * t₀ := by ring
  rw [e1, e2, e3] at h1
  exact h1

/-- **Uniqueness** in the units of the theorems. -/
lemma uniq_eps {p T t₀ : ℝ} (hp : 6 < p) (ht₀ : 0 < t₀) (hT : 0 ≤ T) {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution t₀⁻¹ p 0 (Icc 0 T) f f₀) (hg : IsSolution t₀⁻¹ p 0 (Icc 0 T) g f₀) : ∀ t ∈ Icc 0 T, g t =ᵐ[volume] f t := by
  intro t ht
  have h1 := solution_unique hp (by positivity : 0 ≤ T * t₀) (of_eps ht₀ hT hg) (of_eps ht₀ hT hf) (t * t₀)
    ⟨by have := ht.1; positivity, mul_le_mul_of_nonneg_right ht.2 ht₀.le⟩
  have h2 := ae_scale h1 ht₀.ne'
  filter_upwards [h2] with z hz
  simpa [ht₀.ne'] using hz

/-! ### Another reference -/

/-- The entropy relative to other Maxwellians. -/
lemma relEnt_change {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) : ∃ C ≥ (1 : ℝ), ∀ (S S' : ℝ → State) (u : Phase → ℝ) (d X : ℝ),
    (∀ x, (S x).InBox m B) → (∀ x, (S' x).InBox m B) → Measurable (fun z : Phase => (S z.1).gas z.2) →
    Measurable (fun z : Phase => (S' z.1).gas z.2) → Measurable u → (∀ z, 0 ≤ u z) → 0 ≤ X →
    (∀ x, stateDist (S x) (S' x) ≤ d) → (∀ x, X ≤ |x| → S x = S' x) →
      relEnt u (fun z => (S' z.1).gas z.2) ≤ ENNReal.ofReal C * relEnt u (fun z => (S z.1).gas z.2) + ENNReal.ofReal (C * d ^ 2 * (2 * X)) := by
  obtain ⟨C, hC, h⟩ := change_reference hm hB
  refine ⟨C, hC, ?_⟩
  intro S S' u d X hS hS' hSm hSm' hu hu0 hX hd h0
  have hrm : ∀ {M : Phase → ℝ}, Measurable M → Measurable (fun z => ENNReal.ofReal (relDensity (u z) (M z))) := by
    intro M hM
    unfold relDensity
    exact (((hu.mul (hu.div hM).log).sub hu).add hM).ennreal_ofReal
  have hsd : ∀ x, 0 ≤ stateDist (S x) (S' x) := fun x => by unfold stateDist; positivity
  have e : ∀ {M : Phase → ℝ}, Measurable M → relEnt u M = ∫⁻ x : ℝ, ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (u (x, v)) (M (x, v))) := by
    intro M hM
    unfold relEnt
    rw [Measure.volume_eq_prod, lintegral_prod _ (hrm hM).aemeasurable]
  rw [e hSm', e hSm]
  have hIm : Measurable (fun x : ℝ => ∫⁻ v : Vec3, ENNReal.ofReal (relDensity (u (x, v)) ((S x).gas v))) :=
    (hrm hSm).lintegral_prod_right' (ν := (volume : Measure Vec3))
  have h1 : ∀ x : ℝ, (∫⁻ v : Vec3, ENNReal.ofReal (relDensity (u (x, v)) ((S' x).gas v))) ≤
      ENNReal.ofReal C * (∫⁻ v : Vec3, ENNReal.ofReal (relDensity (u (x, v)) ((S x).gas v))) +
        (Icc (-X) X).indicator (fun _ => ENNReal.ofReal (C * d ^ 2)) x := by
    intro x
    refine (h (S x) (S' x) (fun v => u (x, v)) (hS x) (hS' x) (slc hu x) (fun v => hu0 _)).1.trans (add_le_add le_rfl ?_)
    by_cases hx : x ∈ Icc (-X) X
    · rw [indicator_of_mem hx]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsd x) (hd x) 2) (by linarith))
    · have h2 : S x = S' x := h0 x (by
        by_contra h3
        exact hx (abs_le.mp (not_le.mp h3).le))
      rw [indicator_of_notMem hx, h2]
      have : stateDist (S' x) (S' x) = 0 := by unfold stateDist; simp
      rw [this]; simp
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_add_left (hIm.const_mul _), lintegral_const_mul _ hIm, lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
    ← ENNReal.ofReal_mul (by positivity)]
  refine add_le_add le_rfl (le_of_eq ?_)
  congr 1; ring

/-! ### Bounds for a smooth flow -/

lemma lip_flow_aux {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L) {g : ℝ → ℝ → ℝ} (hg : ContDiffOn ℝ 2 (fun q : ℝ × ℝ => g q.1 q.2) (Icc 0 T ×ˢ univ))
    (hl : ∀ t ∈ Icc 0 T, ∀ x ≤ -L, g t x = g t (-L)) (hr : ∀ t ∈ Icc 0 T, ∀ x ≥ L, g t x = g t L)
    (hlt : ∀ t ∈ Icc 0 T, ∀ x, ∃ y ∈ Icc (-L) L, g t x = g t y) :
    ∃ K ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x x', |g t x - g t' x'| ≤ K * (|t - t'| + |x - x'|) := by
  have hK : IsCompact (Icc 0 T ×ˢ Icc (-L) L) := isCompact_Icc.prod isCompact_Icc
  have hconv : Convex ℝ (Icc 0 T ×ˢ Icc (-L) L) := (convex_Icc _ _).prod (convex_Icc _ _)
  obtain ⟨K, hKl⟩ := (hg.mono (prod_mono_right (subset_univ _))).exists_lipschitzOnWith (by norm_num) hconv hK
  set cl : ℝ → ℝ := fun x => max (-L) (min x L) with hcl
  have hclm : ∀ x, cl x ∈ Icc (-L) L := fun x => ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hcle : ∀ t ∈ Icc 0 T, ∀ x, g t x = g t (cl x) := by
    intro t ht x
    rcases le_total x (-L) with h | h
    · rw [hl t ht x h]; congr 1; rw [hcl]; dsimp only
      rw [min_eq_left (by linarith), max_eq_left h]
    · rcases le_total L x with h' | h'
      · rw [hr t ht x h']; congr 1; rw [hcl]; dsimp only
        rw [min_eq_right h', max_eq_right (by linarith)]
      · congr 1; rw [hcl]; dsimp only
        rw [min_eq_left h', max_eq_right h]
  have hcl1 : ∀ x x', |cl x - cl x'| ≤ |x - x'| := by
    intro x x'
    rw [hcl]; dsimp only
    exact (abs_max_sub_max_le_max (-L) (min x L) (-L) (min x' L)).trans
      (max_le (by simp) ((abs_min_sub_min_le_max x L x' L).trans (max_le le_rfl (by simp))))
  refine ⟨K, K.2, fun t ht t' ht' x x' => ?_⟩
  rw [hcle t ht x, hcle t' ht' x']
  have h1 := hKl.dist_le_mul (t, cl x) ⟨ht, hclm x⟩ (t', cl x') ⟨ht', hclm x'⟩
  rw [Real.dist_eq] at h1
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (by have := abs_nonneg (x - x'); linarith) (by have := abs_nonneg (t - t'); linarith [hcl1 x x'])

/-- The states of a smooth flow lie in a box, and they are Lipschitz functions of `(t, x)`. -/
lemma flow_bounds {T L₀ : ℝ} {U : ℝ → ℝ → State} (hU : IsSmoothFlow T L₀ U) :
    ∃ m B K : ℝ, 0 < m ∧ m ≤ 1 ∧ 1 ≤ B ∧ 0 ≤ K ∧ (∀ t ∈ Icc 0 T, ∀ x, (U t x).InBox m B) ∧
      (∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x x', stateDist (U t x) (U t' x') ≤ K * (|t - t'| + |x - x'|)) ∧
      ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x, max L₀ 0 ≤ |x| → U t x = U t' x := by
  set L := max L₀ 0 with hL
  have hL0 : 0 ≤ L := le_max_right _ _
  have hLL : L₀ ≤ L := le_max_left _ _
  have hT := hU.T_pos
  obtain ⟨Sl, hSl⟩ := hU.left
  obtain ⟨Sr, hSr⟩ := hU.right
  have hl : ∀ t ∈ Icc 0 T, ∀ x ≤ -L, U t x = U t (-L) := fun t ht x hx => by rw [hSl t ht x (by linarith), hSl t ht (-L) (by linarith)]
  have hr : ∀ t ∈ Icc 0 T, ∀ x ≥ L, U t x = U t L := fun t ht x hx => by rw [hSr t ht x (by linarith), hSr t ht L (by linarith)]
  have hred : ∀ t ∈ Icc 0 T, ∀ x, ∃ y ∈ Icc (-L) L, U t x = U t y := by
    intro t ht x
    rcases le_total x (-L) with h | h
    · exact ⟨-L, ⟨le_rfl, by linarith⟩, hl t ht x h⟩
    · rcases le_total L x with h' | h'
      · exact ⟨L, ⟨by linarith, le_rfl⟩, hr t ht x h'⟩
      · exact ⟨x, ⟨h, h'⟩, rfl⟩
  have lipc : ∀ {π : State → ℝ}, ContDiffOn ℝ 2 (fun q : ℝ × ℝ => π (U q.1 q.2)) (Icc 0 T ×ˢ univ) →
      ∃ K ≥ (0 : ℝ), ∀ t ∈ Icc 0 T, ∀ t' ∈ Icc 0 T, ∀ x x', |π (U t x) - π (U t' x')| ≤ K * (|t - t'| + |x - x'|) := by
    intro π hπ
    exact lip_flow_aux hT hL0 (g := fun t x => π (U t x)) hπ (fun t ht x hx => by rw [hl t ht x hx]) (fun t ht x hx => by rw [hr t ht x hx])
      (fun t ht x => by obtain ⟨y, hy, h⟩ := hred t ht x; exact ⟨y, hy, by rw [h]⟩)
  obtain ⟨K1, hK1, h1⟩ := lipc (π := State.ρ) hU.smooth_ρ
  obtain ⟨K2, hK2, h2⟩ := lipc (π := State.u) hU.smooth_u
  obtain ⟨K3, hK3, h3⟩ := lipc (π := State.θ) hU.smooth_θ
  -- the box
  have hKc : IsCompact (Icc 0 T ×ˢ Icc (-L) L) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc 0 T ×ˢ Icc (-L) L).Nonempty := ⟨(0, 0), ⟨le_rfl, hT.le⟩, by linarith, hL0⟩
  have hsub : Icc 0 T ×ˢ Icc (-L) L ⊆ Icc 0 T ×ˢ univ := prod_mono_right (subset_univ _)
  have c1 := hU.smooth_ρ.continuousOn.mono hsub
  have c2 := hU.smooth_u.continuousOn.mono hsub
  have c3 := hU.smooth_θ.continuousOn.mono hsub
  have c4 : ContinuousOn (fun q : ℝ × ℝ => min (U q.1 q.2).ρ (U q.1 q.2).θ) (Icc 0 T ×ˢ Icc (-L) L) :=
    (continuous_fst.min continuous_snd).comp_continuousOn (c1.prodMk c3)
  have c5 : ContinuousOn (fun q : ℝ × ℝ => (U q.1 q.2).ρ + |(U q.1 q.2).u| + (U q.1 q.2).θ) (Icc 0 T ×ˢ Icc (-L) L) :=
    (c1.add (continuous_abs.comp_continuousOn c2)).add c3
  obtain ⟨q₁, hq₁, hmin⟩ := hKc.exists_isMinOn hne c4
  obtain ⟨q₂, hq₂, hmax⟩ := hKc.exists_isMaxOn hne c5
  have hp1 := hU.pos q₁.1 hq₁.1 q₁.2
  have hp2 := hU.pos q₂.1 hq₂.1 q₂.2
  refine ⟨min 1 (min (U q₁.1 q₁.2).ρ (U q₁.1 q₁.2).θ), 1 + ((U q₂.1 q₂.2).ρ + |(U q₂.1 q₂.2).u| + (U q₂.1 q₂.2).θ), K1 + K2 + K3,
    lt_min one_pos (lt_min hp1.1 hp1.2), min_le_left _ _, by have := abs_nonneg (U q₂.1 q₂.2).u; linarith [hp2.1, hp2.2], by linarith, ?_, ?_, ?_⟩
  · intro t ht x
    obtain ⟨y, hy, hxy⟩ := hred t ht x
    rw [hxy]
    have e1 : min (U q₁.1 q₁.2).ρ (U q₁.1 q₁.2).θ ≤ min (U t y).ρ (U t y).θ := hmin (show (t, y) ∈ Icc 0 T ×ˢ Icc (-L) L from ⟨ht, hy⟩)
    have e2 : (U t y).ρ + |(U t y).u| + (U t y).θ ≤ (U q₂.1 q₂.2).ρ + |(U q₂.1 q₂.2).u| + (U q₂.1 q₂.2).θ := hmax (show (t, y) ∈ Icc 0 T ×ˢ Icc (-L) L from ⟨ht, hy⟩)
    have e3 := hU.pos t ht y
    have e4 := abs_nonneg (U t y).u
    have e5 := min_le_right (1 : ℝ) (min (U q₁.1 q₁.2).ρ (U q₁.1 q₁.2).θ)
    exact ⟨e5.trans (e1.trans (min_le_left _ _)), by linarith, by linarith, e5.trans (e1.trans (min_le_right _ _)), by linarith⟩
  · intro t ht t' ht' x x'
    unfold stateDist
    have := h1 t ht t' ht' x x'; have := h2 t ht t' ht' x x'; have := h3 t ht t' ht' x x'
    rw [add_mul, add_mul]; linarith
  · intro t ht t' ht' x hx
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hx
      rw [hSr t ht x (by linarith), hSr t' ht' x (by linarith)]
    · rw [abs_of_nonpos h] at hx
      rw [hSl t ht x (by linarith), hSl t' ht' x (by linarith)]

end GasFollowsEuler.LayerAux
