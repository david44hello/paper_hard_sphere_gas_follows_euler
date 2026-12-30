-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoStart

public import GasFollowsEuler.Steps.TwoBalance

public import GasFollowsEuler.Steps.TwoNorm

public import GasFollowsEuler.Steps.TwoExist

public import GasFollowsEuler.Steps.Main

public import GasFollowsEuler.Steps.TwoDispAux

import Mathlib.Tactic

@[expose] public section

/-!
# Rarefaction waves of every age (Section 11.2, Theorem 1.10)

The bound for the entropy comes first, with constants that depend only on the box with the states of the waves. The bound for the norm
follows from it.
-/

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

private lemma age_enlarge_box {m B : ℝ} {S : State} (hS : S.InBox m B) :
    S.InBox m (max B 1) := by
  have hB : B ≤ max B 1 := le_max_left _ _
  cases hS
  repeat' constructor
  all_goals grind [Set.mem_Icc]

private lemma age_choose_K {A δ : ℝ} (hA : 1 ≤ A) (hδ : 0 < δ)
    (K₁ K₂ K₃ : ℝ) :
    ∃ K ≥ (1 : ℝ), K₁ ≤ K ∧ K₂ ≤ K ∧ K₃ ≤ K ∧
      A * K ^ (-(1 / 2) : ℝ) ≤ δ := by
  let K := max (max (max (max 1 K₁) K₂) K₃) ((A / δ) ^ 2)
  have hK : 1 ≤ K := by
    dsimp [K]
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _)) (le_max_left _ _)
  have hK₁ : K₁ ≤ K := by
    dsimp [K]
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_left _ _)) (le_max_left _ _)
  have hK₂ : K₂ ≤ K := by
    dsimp [K]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hK₃ : K₃ ≤ K := by
    dsimp [K]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  refine ⟨K, hK, hK₁, hK₂, hK₃, ?_⟩
  have hK0 : 0 < K := by linarith
  have hA0 : 0 < A := by linarith
  have hs := Real.sqrt_le_sqrt
    (show (A / δ) ^ 2 ≤ K from le_max_right _ _)
  rw [Real.sqrt_sq (by positivity : 0 ≤ A / δ)] at hs
  rw [Real.rpow_neg hK0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.sqrt_pos.2 hK0)).2
  rw [mul_comm]
  exact (div_le_iff₀ hδ).1 hs

private lemma age_choose_scale {D F A e : ℝ} (hD : 1 ≤ D) (hF : 1 ≤ F)
    (hA : 1 ≤ A) (he : e ∈ Ioc (0 : ℝ) 1) :
    ∃ C ≥ (1 : ℝ), A ≤ C ∧ ∀ h ≥ (0 : ℝ), ∃ ε ∈ Ioc (0 : ℝ) 1,
      ε ≤ e ∧ ε⁻¹ ≤ C * (h + 1) ∧
      F / ε ≤ C * (h + 1) ∧
      ε * (D * (h + ε⁻¹)) ≤ 2 * D ∧
      A * (D * (h + ε⁻¹) + ε⁻¹) ≤ C * (h + 1) := by
  let C := max (max (max (max 1 A) e⁻¹) (F * e⁻¹))
    (A * (D * (1 + e⁻¹) + e⁻¹))
  have hc1 : 1 ≤ C := by
    dsimp [C]
    exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _))
      (le_max_left _ _)) (le_max_left _ _)
  have hcA : A ≤ C := by
    dsimp [C]
    exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _))
      (le_max_left _ _)) (le_max_left _ _)
  have hce : e⁻¹ ≤ C := by
    dsimp [C]
    exact le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
  have hcF : F * e⁻¹ ≤ C := by
    dsimp [C]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hcD : A * (D * (1 + e⁻¹) + e⁻¹) ≤ C := le_max_right _ _
  refine ⟨C, hc1, hcA, ?_⟩
  intro h hh
  have he0 := he.1
  have he1 := he.2
  have hq : 0 < h + 1 := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hA0 : 0 ≤ A := by linarith
  let ε := e / (h + 1)
  have hε0 : 0 < ε := div_pos he0 hq
  have hεe : ε ≤ e := by
    apply (div_le_iff₀ hq).2
    nlinarith
  have hinv : ε⁻¹ = e⁻¹ * (h + 1) := by
    dsimp [ε]
    rw [inv_div, div_eq_mul_inv, mul_comm]
  have hεh : ε * h ≤ 1 := by
    have heq : ε * (h + 1) = e := div_mul_cancel₀ _ hq.ne'
    nlinarith
  refine ⟨ε, ⟨hε0, hεe.trans he1⟩, hεe, ?_, ?_, ?_, ?_⟩
  · rw [hinv]
    exact mul_le_mul_of_nonneg_right hce hq.le
  · rw [div_eq_mul_inv, hinv, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcF hq.le
  · calc
      ε * (D * (h + ε⁻¹)) = D * (ε * h + 1) := by
        rw [mul_left_comm ε D, mul_add, mul_inv_cancel₀ hε0.ne']
      _ ≤ D * 2 := mul_le_mul_of_nonneg_left (by linarith) hD0
      _ = 2 * D := mul_comm _ _
  · calc
      A * (D * (h + ε⁻¹) + ε⁻¹) ≤
          A * (D * ((h + 1) + ε⁻¹) + ε⁻¹) := by
            apply mul_le_mul_of_nonneg_left _ hA0
            exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) hD0) _
      _ = A * (D * (1 + e⁻¹) + e⁻¹) * (h + 1) := by
        rw [hinv]
        ring
      _ ≤ C * (h + 1) := mul_le_mul_of_nonneg_right hcD hq.le

private lemma age_ofReal_mul_mono {A C : ℝ} (hA : 0 ≤ A) (hAC : A ≤ C) (x : ℝ) :
    ENNReal.ofReal (A * x) ≤ ENNReal.ofReal (C * x) := by
  by_cases hx : 0 ≤ x
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAC hx)
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hA (le_of_not_ge hx))]
    exact bot_le

set_option maxHeartbeats 1000000 in
/-- The entropy relative to the smooth wave with the slope `ε = c₂ / (h + 1)`: the choice of the numbers `δ₁`, `K₂`, `C₀`, `ε₁`, `c₂` at the
beginning of Section 11.2. The list, `K₂` and `C` depend only on the box, and `ε` also on `h`. The solution lives on any interval `I` of
times after `t₀ ≥ 0`. -/
theorem age_balance (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ c : RefList, c.Good ∧ ∃ K₂ ≥ (1 : ℝ), ∃ C ≥ (1 : ℝ), ∀ h ≥ (0 : ℝ), ∃ ε ∈ Ioc (0 : ℝ) 1, ε⁻¹ ≤ C * (h + 1) ∧
      ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
        (∃ δ₁ : ℝ, IsAdmRef c δ₁ ε (Ici 0) (smoothWave L R K₂ ε)) ∧
        (∀ t ≥ 0, (∫⁻ y, ENNReal.ofReal (stateDist ((smoothWave L R K₂ ε).state t y) (agedMass L R t y) ^ 2)) ≤
          ENNReal.ofReal (C * (h + 1))) ∧
        ∀ (p t₀ : ℝ) (I : Set ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), 6 < p → 0 ≤ t₀ → I.OrdConnected →
          t₀ ∈ I → (∀ t ∈ I, t₀ ≤ t) → IsSolution 1 p t₀ I f f₀ → IsMassCoord t₀ (t₀ * (massWave L R 0).u) I f y →
          relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h →
            ∃ d : ℝ → ℝ≥0∞, Measurable d ∧
              (∀ t ∈ I, weightedEnt (smoothWave L R K₂ ε) y f t + (∫⁻ s in Icc t₀ t, d s) ≤ ENNReal.ofReal (C * (h + 1))) ∧
              ∀ᵐ t, t ∈ I → (∫⁻ x : ℝ, entProd (fun v => f t (x, v))) ≤ 2 * d t + ENNReal.ofReal (C * slopeA ε t) := by
  obtain ⟨c, hc, Ka, hKa, A, hA, hadm⟩ := smooth_wave_admissible hm hB
  obtain ⟨δ, hδ, hbal⟩ := entropy_balance_uniform H hc
  obtain ⟨Ks, hKs, hstart⟩ := start_entropy hm hB
  obtain ⟨Kf, hKf, hfan⟩ := fan_distance hm hB
  obtain ⟨K, hK, hKa', hKs', hKf', hsmall⟩ := age_choose_K hA hδ Ka Ks Kf
  obtain ⟨D, hD, hstart'⟩ := hstart K hKs'
  obtain ⟨F, hF, hfan'⟩ := hfan K hKf'
  obtain ⟨e, he, A', hA', hbal'⟩ := hbal (2 * D) (by linarith)
  obtain ⟨C, hC, hAC, hscale⟩ := age_choose_scale hD hF hA' he
  refine ⟨c, hc, K, hK, C, hC, ?_⟩
  intro h hh
  obtain ⟨ε, hε, hεe, hinv, hdist, hsmall', hbound⟩ := hscale h hh
  refine ⟨ε, hε, hinv, ?_⟩
  intro L R hLR hL hR hM
  have had := (hadm L R hLR hL hR hM K hKa' ε hε).1
  have had' : IsAdmRef c δ ε (Ici 0) (smoothWave L R K ε) :=
    had.mono_δ hsmall
  refine ⟨⟨δ, had'⟩, ?_, ?_⟩
  · intro t ht
    exact (hfan' L R hLR hL hR hM ε hε t ht).trans
      (ENNReal.ofReal_le_ofReal hdist)
  · intro p t₀ I f f₀ y hp ht₀ hI htI hafter hf hy hent
    have hinit := hstart' p h t₀ ε I L R y f f₀ hp hh ht₀ hε htI hLR hL hR hM hf hy hent
    have hIJ : I ⊆ Ici (0 : ℝ) := fun t ht => ht₀.trans (hafter t ht)
    have hD0 : 0 ≤ D := by linarith
    have hε0 := hε.1
    have hh₀ : 0 ≤ D * (h + ε⁻¹) := by positivity
    obtain ⟨d, hd, hest, hprod, _⟩ :=
      hbal' ε (D * (h + ε⁻¹)) p t₀ (t₀ * (massWave L R 0).u)
        (Ici 0) I (smoothWave L R K ε) f f₀ y had' hεe hh₀ hsmall'
        hp hI htI hIJ hafter hf hy hinit
    refine ⟨d, hd, ?_, ?_⟩
    · intro t ht
      exact (hest t ht).trans (ENNReal.ofReal_le_ofReal hbound)
    · filter_upwards [hprod] with t ht
      intro hti
      exact (ht hti).trans
        (add_le_add_right (age_ofReal_mul_mono (by linarith : 0 ≤ A') hAC (slopeA ε t)) _)

/-- An admissible reference with its points `X(t, y)`. -/
private lemma age_adm_disp {c : RefList} (hc : c.Good) {δ ε : ℝ} {F : Ref} (hF : IsAdmRef c δ ε (Ici 0) F)
    (a : ℝ) (ha : 0 ≤ a) (x₀ : ℝ) : Disp.DispRef c.m c.B a F (SpaceAux.refPos F a x₀) := by
  have hm := hc.m_pos
  have hC : 0 ≤ c.C := by linarith [hc.one_le_C]
  have h0 : ∀ t ≥ a, t ∈ Ici (0 : ℝ) := fun t ht => ha.trans ht
  refine Disp.dispRef_of_smooth (E := c.C) (fun t ht y => ⟨hF.smooth_τ t (h0 t ht) y, hF.smooth_u t (h0 t ht) y,
    hF.smooth_θ t (h0 t ht) y, hm.trans_le (hF.box_τ t (h0 t ht) y).1, hm.trans_le (hF.box_θ t (h0 t ht) y).1⟩)
    (fun t ht y => hF.mass t (h0 t ht) y) (fun t ht y => ?_) (fun t ht y => hF.box_τ t (h0 t ht) y)
    (fun t ht y => hF.box_u t (h0 t ht) y) (fun t ht y => hF.box_θ t (h0 t ht) y)
  rw [abs_of_nonneg (hF.a_nonneg t (h0 t ht) y)]
  refine (hF.a_le t (h0 t ht) y).trans (mul_le_of_le_one_right hC ?_)
  have he0 := hF.ε_pos
  have ht1 : 0 ≤ t := h0 t ht
  unfold slopeA
  rw [div_le_one (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact hF.ε_le.trans (le_max_left _ _)

private lemma age_adm_fields {c : RefList} (hc : c.Good) :
    ∃ a > (0 : ℝ), ∃ b ≥ (1 : ℝ), ∀ (δ ε : ℝ) (F : Ref) (y : ℝ → ℝ → ℝ),
      IsAdmRef c δ ε (Ici 0) F → Measurable (Function.uncurry y) →
      Measurable (fun q : ℝ × Phase =>
        (F.state (max q.1 0) (y q.1 q.2.1)).gas q.2.2) ∧
      ∀ t ≥ 0, ∀ x, (F.state t (y t x)).InBox a b ∧ a ≤ F.θ t (y t x) := by
  have hm := hc.m_pos
  have hB := hc.one_le_B
  refine ⟨min c.m c.B⁻¹, Disp.box_pos hm hB, max c.B c.m⁻¹, Disp.box_one hB, fun δ ε F y hF hy => ?_⟩
  have hD := age_adm_disp hc hF 0 le_rfl 0
  refine ⟨?_, fun t ht x => ⟨hD.box hm ht _, (min_le_left _ _).trans (hF.box_θ t ht _).1⟩⟩
  have hyp : Measurable fun q : ℝ × Phase => (q.1, y q.1 q.2.1) :=
    measurable_fst.prodMk (hy.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have h1 : Measurable fun q : ℝ × Phase => (F.state (max q.1 0) (y q.1 q.2.1)).ρ :=
    ((Disp.late_continuous hD.cτ).measurable.comp hyp).inv
  have h2 : Measurable fun q : ℝ × Phase => (F.state (max q.1 0) (y q.1 q.2.1)).u :=
    (Disp.late_continuous hD.cu).measurable.comp hyp
  have h3 : Measurable fun q : ℝ × Phase => (F.state (max q.1 0) (y q.1 q.2.1)).θ :=
    (Disp.late_continuous hD.cθ).measurable.comp hyp
  have h5 : Measurable fun q : ℝ × Phase => ‖q.2.2 - (F.state (max q.1 0) (y q.1 q.2.1)).u • e1‖ ^ 2 :=
    (((measurable_snd.comp measurable_snd).sub (h2.smul_const e1)).norm).pow_const 2
  unfold State.gas maxwellian
  exact (h1.mul ((h3.const_mul (2 * Real.pi)).pow_const (-(3 : ℝ) / 2))).mul
    (Real.measurable_exp.comp (h5.neg.div (h3.const_mul 2)))

private lemma age_unweight {a E t : ℝ} (ha : 0 < a) {F : Ref}
    {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hθ : ∀ x, a ≤ F.θ t (y t x))
    (he : weightedEnt F y f t ≤ ENNReal.ofReal E) :
    relEnt (f t) (fun z => (F.state t (y t z.1)).gas z.2) ≤
      ENNReal.ofReal (a⁻¹ * E) := by
  have ha' := inv_nonneg.mpr ha.le
  calc
    _ ≤ ENNReal.ofReal a⁻¹ * weightedEnt F y f t := by
      rw [← entOn_univ]
      simp only [entOn, mem_univ, setOf_true, Measure.restrict_univ]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      unfold relEnt
      apply lintegral_mono
      intro z
      change ENNReal.ofReal (relDensity (f t z) (refGas F y t z)) ≤
        ENNReal.ofReal a⁻¹ *
          ENNReal.ofReal (F.θ t (y t z.1) * relDensity (f t z) (refGas F y t z))
      by_cases hz : 0 ≤ relDensity (f t z) (refGas F y t z)
      · rw [← ENNReal.ofReal_mul ha', ← mul_assoc]
        apply ENNReal.ofReal_le_ofReal
        have h1 : 1 ≤ a⁻¹ * F.θ t (y t z.1) := by
          calc
            1 = a⁻¹ * a := (inv_mul_cancel₀ ha.ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (hθ z.1) ha'
        exact le_mul_of_one_le_left hz h1
      · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hz)]
        exact bot_le
    _ ≤ ENNReal.ofReal a⁻¹ * ENNReal.ofReal E :=
      mul_le_mul_right he _
    _ = _ := (ENNReal.ofReal_mul ha').symm

private lemma age_slope_size {ε t : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (ht : 0 ≤ t) :
    slopeA ε t ≤ 1 ∧ t * slopeA ε t ≤ 1 := by
  have he0 := hε.1
  have he1 := hε.2
  have hpos : 0 < max 1 (ε * t) := lt_of_lt_of_le one_pos (le_max_left _ _)
  unfold slopeA
  constructor
  · rw [div_le_one hpos]
    exact he1.trans (le_max_left _ _)
  · rw [← mul_div_assoc, div_le_one hpos, mul_comm]
    exact le_max_right _ _

private lemma age_slope_majorant {C ε κ : ℝ} (hC : 1 ≤ C)
    (hε : ε ∈ Ioc (0 : ℝ) 1) (hκ : 0 < κ) :
    ∃ M ≥ (0 : ℝ), ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      (∫⁻ r, g r) ≤ ENNReal.ofReal M ∧
      ∀ r ≥ 0, ENNReal.ofReal (C * slopeA ε r) ≤ g r + ENNReal.ofReal κ := by
  have hC0 : 0 < C := by linarith
  let U := C / κ
  have hU : 0 < U := div_pos hC0 hκ
  let g := (Icc (0 : ℝ) U).indicator (fun _ => ENNReal.ofReal C)
  refine ⟨C * U, by positivity, g, measurable_const.indicator measurableSet_Icc, ?_, ?_⟩
  · dsimp [g]
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      sub_zero, ENNReal.ofReal_mul hC0.le]
  · intro r hr
    obtain ⟨hs, hs'⟩ := age_slope_size hε hr
    by_cases hru : r ≤ U
    · have hmem : r ∈ Icc (0 : ℝ) U := ⟨hr, hru⟩
      rw [show g r = ENNReal.ofReal C from Set.indicator_of_mem hmem _]
      exact le_trans (ENNReal.ofReal_le_ofReal
        (show C * slopeA ε r ≤ C from mul_le_of_le_one_right hC0.le hs))
        (le_add_of_nonneg_right (bot_le))
    · have hlarge : C < r * κ := (div_lt_iff₀ hκ).1 (lt_of_not_ge hru)
      have hr0 : 0 < r := hU.trans (lt_of_not_ge hru)
      have hle : C * slopeA ε r ≤ κ := by
        apply (mul_le_mul_iff_right₀ hr0).1
        calc
          r * (C * slopeA ε r) = C * (r * slopeA ε r) := by ring
          _ ≤ C := mul_le_of_le_one_right hC0.le hs'
          _ ≤ r * κ := hlarge.le
      exact (ENNReal.ofReal_le_ofReal hle).trans (le_add_of_nonneg_left (bot_le))

private lemma age_integrate_prod {t₀ T C ε E M κ : ℝ}
    {f : ℝ → Phase → ℝ} {d g : ℝ → ℝ≥0∞}
    (ht₀ : 0 ≤ t₀) (hE : 0 ≤ E) (hM : 0 ≤ M) (hκ : 0 < κ)
    (hd : Measurable d) (hg : Measurable g)
    (hdI : (∫⁻ r in Icc t₀ T, d r) ≤ ENNReal.ofReal E)
    (hgI : (∫⁻ r, g r) ≤ ENNReal.ofReal M)
    (hslope : ∀ r ≥ 0, ENNReal.ofReal (C * slopeA ε r) ≤ g r + ENNReal.ofReal κ)
    (hp : ∀ᵐ r, r ∈ Icc t₀ T →
      (∫⁻ x : ℝ, entProd (fun v => f r (x, v))) ≤
        2 * d r + ENNReal.ofReal (C * slopeA ε r)) :
    ∃ k : ℝ → ℝ≥0∞, (∫⁻ r in Icc t₀ T, k r) ≤ ENNReal.ofReal (2 * E + M) ∧
      ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T →
        totalProd f s t ≤ (∫⁻ r in Icc s t, k r) + ENNReal.ofReal (κ * (t - s)) := by
  let k := fun r => 2 * d r + g r
  have h2d : Measurable (fun r => 2 * d r) := measurable_const.mul hd
  have hk : Measurable k := h2d.add hg
  refine ⟨k, ?_, ?_⟩
  · dsimp [k]
    rw [lintegral_add_left h2d, lintegral_const_mul _ hd]
    have hg' : (∫⁻ r in Icc t₀ T, g r) ≤ ENNReal.ofReal M :=
      (setLIntegral_le_lintegral _ _).trans hgI
    exact (add_le_add (mul_le_mul_right hdI 2) hg').trans
      (SFlow.two_mul_add_le hE hM le_rfl le_rfl)
  · intro s t hs hst ht
    calc
      totalProd f s t ≤ ∫⁻ r in Icc s t, (k r + ENNReal.ofReal κ) := by
        unfold totalProd
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae hp, ae_restrict_mem measurableSet_Icc] with r hr hmem
        have hr' : r ∈ Icc t₀ T := ⟨hs.trans hmem.1, hmem.2.trans ht⟩
        refine (hr hr').trans ?_
        dsimp [k]
        rw [add_assoc]
        exact add_le_add_right (hslope r (ht₀.trans hr'.1)) _
      _ = _ := by
        rw [lintegral_add_left hk, setLIntegral_const, Real.volume_Icc,
          ENNReal.ofReal_mul hκ.le]

set_option maxHeartbeats 1200000 in
private lemma age_control (H : CitedInputs) {p m B : ℝ} (hp : 6 < p)
    (hm : 0 < m) (h : ℝ) :
    ∃ a > (0 : ℝ), ∃ b ≥ (1 : ℝ), ∃ E ≥ (1 : ℝ), ∀ κ > (0 : ℝ),
      ∃ D ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R →
        L.InBox m B → R.InBox m B → (midState L R).InBox m B →
        ∀ (t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), 0 ≤ t₀ → t₀ ≤ T →
          IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
          relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h →
          (∃ S : ℝ → ℝ → State, EntropyHyp₂ a b E D κ t₀ T f S) ∧
          ∃ k : ℝ → ℝ≥0∞, (∫⁻ r in Icc t₀ T, k r) ≤ ENNReal.ofReal D ∧
            ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T →
              totalProd f s t ≤ (∫⁻ r in Icc s t, k r) + ENNReal.ofReal (κ * (t - s)) := by
  obtain ⟨c, hc, K, hK, C, hC, hbal⟩ :=
    age_balance H hm (le_max_right B 1)
  obtain ⟨a, ha, b, hb, hfields⟩ := age_adm_fields hc
  let h' := max h 0
  have hh' : 0 ≤ h' := le_max_right _ _
  obtain ⟨ε, hε, _, hbal'⟩ := hbal h' hh'
  let E₀ := C * (h' + 1)
  have hC0 : 0 < C := by linarith
  have hE₀ : 0 ≤ E₀ := by
    dsimp [E₀]
    positivity
  let E := max 1 (a⁻¹ * E₀)
  refine ⟨a, ha, b, hb, E, le_max_left _ _, ?_⟩
  intro κ hκ
  obtain ⟨M, hM, g, hg, hgI, hslope⟩ := age_slope_majorant hC hε hκ
  let D := max 1 (2 * E₀ + M)
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨D, hD, ?_⟩
  intro L R hLR hL hR hMid t₀ T f f₀ ht₀ hT hf he
  obtain ⟨y, hy, hym⟩ :=
    SFlow.exists_measCoord (t₀ * (massWave L R 0).u) hp hT hf
  obtain ⟨⟨δ, had⟩, _, hbnd⟩ :=
    hbal' L R hLR (age_enlarge_box hL) (age_enlarge_box hR) (age_enlarge_box hMid)
  have he' : relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h' :=
    he.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨d, hd, hdE, hprod⟩ :=
    hbnd p t₀ (Icc t₀ T) f f₀ y hp ht₀ ordConnected_Icc ⟨le_rfl, hT⟩
      (fun _ ht => ht.1) hf hy he'
  have hdI : (∫⁻ r in Icc t₀ T, d r) ≤ ENNReal.ofReal E₀ :=
    (le_add_of_nonneg_left (bot_le)).trans (hdE T ⟨hT, le_rfl⟩)
  obtain ⟨k, hkI, hk⟩ :=
    age_integrate_prod ht₀ hE₀ hM hκ hd hg hdI hgI hslope hprod
  have hkD : (∫⁻ r in Icc t₀ T, k r) ≤ ENNReal.ofReal D :=
    hkI.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  refine ⟨?_, ⟨k, hkD, hk⟩⟩
  let F := smoothWave L R K ε
  let S := fun t x => F.state (max t 0) (y t x)
  obtain ⟨hmeas, hbox⟩ := hfields δ ε F y had hym
  refine ⟨S, hmeas, ?_, ?_, ?_⟩
  · intro t ht x
    have ht' := ht₀.trans ht.1
    dsimp [S]
    rw [max_eq_left ht']
    exact (hbox t ht' x).1
  · intro t ht
    have ht' := ht₀.trans ht.1
    have heF : weightedEnt F y f t ≤ ENNReal.ofReal E₀ :=
      (le_add_of_nonneg_right (bot_le)).trans (hdE t ht)
    dsimp [S]
    rw [max_eq_left ht']
    exact (age_unweight ha (fun x => (hbox t ht' x).2) heF).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  · intro s t hs hst ht
    have hki : (∫⁻ r in Icc s t, k r) ≤ ENNReal.ofReal D :=
      (Global.lintegral_Icc_mono k hs ht).trans hkD
    have hD0 : 0 ≤ D := by linarith
    rw [ENNReal.ofReal_add hD0 (mul_nonneg hκ.le (sub_nonneg.mpr hst))]
    exact (hk s t hs hst ht).trans (add_le_add_left hki _)

private lemma age_bad_windows {t₀ T L δ D : ℝ} (hL : 0 < L) (hδ : 0 < δ)
    (hD : 0 ≤ D) (n : ℕ) (hn : 2 * D / (δ / 2) < (n : ℝ))
    {f : ℝ → Phase → ℝ} {k : ℝ → ℝ≥0∞}
    (hkI : (∫⁻ r in Icc t₀ T, k r) ≤ ENNReal.ofReal D)
    (hk : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T →
      totalProd f s t ≤ (∫⁻ r in Icc s t, k r) +
        ENNReal.ofReal (δ / 2 / (2 * L) * (t - s))) :
    ∃ J : Finset ℕ, J.card ≤ n ∧ ∀ j : ℕ, j ∉ J → t₀ + j * L ≤ T →
      totalProd f (t₀ + j * L) (min T (t₀ + (j + 2) * L)) ≤ ENNReal.ofReal δ := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_gt ((T - t₀) / L)
  let u := fun j : ℕ => t₀ + (j : ℝ) * L
  let v := fun j : ℕ => min T (t₀ + ((j : ℝ) + 2) * L)
  let J := (Finset.range N).filter fun j =>
    ENNReal.ofReal (δ / 2) ≤ ∫⁻ r in Icc (u j) (v j), k r
  have hhalf : 0 < δ / 2 := by positivity
  have hcard : (J.card : ℝ≥0∞) * ENNReal.ofReal (δ / 2) ≤
      2 * ENNReal.ofReal D := by
    refine (Global.card_mul_le (g := k) (t₀ := t₀) (T := T)
      hL J (ε := ENNReal.ofReal (δ / 2)) ?_).trans (mul_le_mul_right hkI 2)
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hcard' : (J.card : ℝ) * (δ / 2) ≤ 2 * D := by
    have h := ENNReal.toReal_mono
      (by finiteness : (2 : ℝ≥0∞) * ENNReal.ofReal D ≠ ⊤) hcard
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hhalf.le,
      ENNReal.toReal_ofReal hD] using h
  have hjn : (J.card : ℝ) ≤ (n : ℝ) :=
    ((le_div_iff₀ hhalf).2 hcard').trans hn.le
  refine ⟨J, by exact_mod_cast hjn, ?_⟩
  intro j hj hstart
  have hjN : j < N := by
    have h1 : (j : ℝ) ≤ (T - t₀) / L := (le_div_iff₀ hL).2 (by linarith)
    exact_mod_cast h1.trans_lt hN
  have hsmall : (∫⁻ r in Icc (u j) (v j), k r) ≤ ENNReal.ofReal (δ / 2) := by
    apply le_of_not_ge
    intro hge
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjN, hge⟩)
  have hu : t₀ ≤ u j := by
    dsimp [u]
    exact le_add_of_nonneg_right (by positivity)
  have huv : u j ≤ v j := by
    dsimp [u, v]
    apply le_min hstart
    nlinarith
  have hv : v j ≤ T := min_le_left _ _
  have hlen : v j - u j ≤ 2 * L := by
    have hv' : v j ≤ t₀ + ((j : ℝ) + 2) * L := min_le_right _ _
    dsimp [u]
    linarith
  have hterm : δ / 2 / (2 * L) * (v j - u j) ≤ δ / 2 := by
    calc
      _ ≤ δ / 2 / (2 * L) * (2 * L) :=
        mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  calc
    _ ≤ (∫⁻ r in Icc (u j) (v j), k r) +
        ENNReal.ofReal (δ / 2 / (2 * L) * (v j - u j)) :=
      hk (u j) (v j) hu huv hv
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) :=
      add_le_add hsmall (ENNReal.ofReal_le_ofReal hterm)
    _ = ENNReal.ofReal δ := by
      rw [← ENNReal.ofReal_add hhalf.le hhalf.le, add_halves]

set_option maxHeartbeats 1000000 in
/-- Step 1 in Section 11.2: the bound for the norm on every compact time interval on which the solution exists. It does not depend on
`t₀` and `T`. -/
theorem age_norm (H : CitedInputs) {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (P h : ℝ) :
    ∃ W ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      ∀ t₀ ≥ (0 : ℝ), ∀ T ≥ t₀, ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h →
          IsSolution 1 p t₀ (Icc t₀ T) f f₀ → ∀ t ∈ Icc t₀ T, phaseNorm p (f t) ≤ ENNReal.ofReal W := by
  obtain ⟨a, ha, b, hb, E, hE, hcontrol⟩ := age_control (B := B) H hp hm h
  obtain ⟨κ, hκ, hnorm⟩ := norm_bound_split H hp ha hb hE
  obtain ⟨D, hD, hcontrol₁⟩ := hcontrol κ hκ.1
  obtain ⟨δ, hδ, L₁, hL₁, Γ, hΓ, hnorm'⟩ := hnorm D hD
  have hL₁0 : 0 < L₁ := by linarith
  have hδ0 := hδ.1
  obtain ⟨D', hD', hcontrol₂⟩ :=
    hcontrol (δ / 2 / (2 * L₁)) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * D' / (δ / 2))
  let P' := max P 1
  have hP' : 1 ≤ P' := le_max_right _ _
  let W := Γ ^ (n + 2) * (P' + 1)
  have hW : 1 ≤ W := by
    have hpow : 1 ≤ Γ ^ (n + 2) := one_le_pow₀ hΓ
    exact one_le_mul_of_one_le_of_one_le hpow (by linarith)
  refine ⟨W, hW, ?_⟩
  intro L R hLR hL hR hM t₀ ht₀ T hT f f₀ _ _ hn₀ he hf
  obtain ⟨S, hS⟩ := (hcontrol₁ L R hLR hL hR hM t₀ T f f₀ ht₀ hT hf he).1
  obtain ⟨k, hkI, hk⟩ := (hcontrol₂ L R hLR hL hR hM t₀ T f f₀ ht₀ hT hf he).2
  obtain ⟨J, hJ, hgood⟩ :=
    age_bad_windows hL₁0 hδ0 (by linarith : 0 ≤ D') n hn hkI hk
  have hn₀' : phaseNorm p f₀ ≤ ENNReal.ofReal P' :=
    hn₀.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  exact (hnorm' t₀ T f f₀ S hT hf hS).2 n J hJ hgood P' hP' hn₀'

private lemma age_states_box {L R : State} (hLR : RarefactionConnected L R) :
    ∃ m > (0 : ℝ), ∃ B : ℝ, L.InBox m B ∧ R.InBox m B ∧ (midState L R).InBox m B := by
  have hr := hLR.riemannConnected
  have hLρ := hr.ρL
  have hLθ := hr.θL
  have hRρ := hr.ρR
  have hRθ := hr.θR
  have hc := hr.noVacuum
  have hMρ : 0 < (midState L R).ρ := by
    rw [← leftMid_eq_midState hLR]
    simp only [leftMid, isentropic, State.sound]
    positivity
  have hMθ : 0 < (midState L R).θ := by
    rw [← leftMid_eq_midState hLR]
    simp only [leftMid, isentropic, State.sound]
    positivity
  let M := midState L R
  let m := min (min L.ρ L.θ) (min (min R.ρ R.θ) (min M.ρ M.θ))
  let B := max (max (max L.ρ L.θ) |L.u|)
    (max (max (max R.ρ R.θ) |R.u|) (max (max M.ρ M.θ) |M.u|))
  have hm : 0 < m := by
    dsimp [m, M]
    positivity
  refine ⟨m, hm, B, ?_, ?_, ?_⟩
  all_goals
    repeat' constructor
    all_goals simp [m, B, M, min_le_iff, le_max_iff]

private lemma age_restrict {p t₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f f₀) (T : ℝ) :
    IsSolution 1 p t₀ (Icc t₀ T) f f₀ :=
  Global.isSolution_mono Icc_subset_Ici_self hf

private lemma age_unique {p t₀ : ℝ} (hp : 6 < p)
    {f g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f f₀)
    (hg : IsSolution 1 p t₀ (Ici t₀) g f₀) :
    ∀ t ≥ t₀, g t =ᵐ[volume] f t := by
  intro t ht
  exact solution_unique hp ht (age_restrict hg t) (age_restrict hf t) t ⟨ht, le_rfl⟩

/-- Step 2 in Section 11.2: there is exactly one solution for all times. The a-priori bound is the one of `age_balance`, and the existence
is `exists_solution_forever` in TwoExist. -/
theorem age_exists (H : CitedInputs) {p t₀ : ℝ} (hp : 6 < p) (ht₀ : 0 ≤ t₀) {L R : State} (hLR : RarefactionConnected L R)
    {f₀ : Phase → ℝ} (hf₀ : Measurable f₀) (h0 : ∀ z, 0 ≤ f₀ z) (hn : phaseNorm p f₀ < ⊤)
    (he : relEnt f₀ (agedGas L R t₀) < ⊤) :
    ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) f f₀ ∧
      ∀ g : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) g f₀ → ∀ t ≥ t₀, g t =ᵐ[volume] f t := by
  obtain ⟨m, hm, B, hL, hR, hM⟩ := age_states_box hLR
  let h := (relEnt f₀ (agedGas L R t₀)).toReal
  have he' : relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h :=
    (ENNReal.ofReal_toReal he.ne).symm.le
  obtain ⟨a, ha, b, hb, E, hE, hcontrol⟩ := age_control (B := B) H hp hm h
  obtain ⟨D, hD, hcontrol'⟩ := hcontrol 1 zero_lt_one
  have hap : ∀ T ≥ t₀, ∃ H₁ : ℝ, ∀ T' ∈ Icc t₀ T, ∀ f : ℝ → Phase → ℝ,
      IsSolution 1 p t₀ (Icc t₀ T') f f₀ → EntBdd a b H₁ t₀ T' f := by
    intro T hT
    refine ⟨max E (D + (T - t₀)), ?_⟩
    intro T' hT' f hf
    obtain ⟨S, hS⟩ :=
      (hcontrol' L R hLR hL hR hM t₀ T' f f₀ ht₀ hT'.1 hf he').1
    refine ⟨S, hS.meas, hS.box, ?_, ?_⟩
    · intro t ht
      exact (hS.ent t ht).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    · refine (hS.prod t₀ T' le_rfl hT'.1 le_rfl).trans
        (ENNReal.ofReal_le_ofReal ?_)
      exact le_trans (by linarith [hT'.2] : D + 1 * (T' - t₀) ≤ D + (T - t₀))
        (le_max_right _ _)
  obtain ⟨f, hf⟩ := exists_solution_forever (B := b) H hp ha hf₀ h0 hn hap
  exact ⟨f, hf, fun _ hg => age_unique hp hf hg⟩

private lemma age_log_sqrt {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ 2 * Real.sqrt x := by
  have hx' : 0 < 1 + x := by linarith
  have hs : Real.sqrt (1 + x) ≤ 1 + Real.sqrt x := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [Real.sq_sqrt hx, Real.sqrt_nonneg x]
  have hl := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx')
  have heq : Real.log (1 + x) = 2 * Real.log (Real.sqrt (1 + x)) := by
    calc
      Real.log (1 + x) = Real.log (Real.sqrt (1 + x) ^ 2) := by
        rw [Real.sq_sqrt hx'.le]
      _ = 2 * Real.log (Real.sqrt (1 + x)) := by
        rw [Real.log_pow]
        norm_num
  linarith

private lemma age_mid_error {ε C h t x : ℝ} (he : 0 < ε) (hC : 1 ≤ C)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hinv : ε⁻¹ ≤ C * (h + 1)) :
    ε⁻¹ * Real.log (1 + ε * t) ≤
      2 * Real.sqrt C * Real.sqrt ((h + 1) * (t + (h + 1) + |x|)) := by
  have hC0 : 0 ≤ C := by linarith
  have he' : 0 ≤ ε⁻¹ := by positivity
  have hq : 0 ≤ h + 1 := by linarith
  have htx : t ≤ t + (h + 1) + |x| := by linarith [abs_nonneg x]
  have hs : ε⁻¹ * Real.sqrt (ε * t) ≤
      Real.sqrt C * Real.sqrt ((h + 1) * (t + (h + 1) + |x|)) := by
    calc
      ε⁻¹ * Real.sqrt (ε * t) = Real.sqrt (ε⁻¹ * t) := by
        rw [show ε⁻¹ * t = (ε⁻¹) ^ 2 * (ε * t) by
          field_simp]
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq he']
      _ ≤ Real.sqrt (C * ((h + 1) * (t + (h + 1) + |x|))) := by
        apply Real.sqrt_le_sqrt
        calc
          ε⁻¹ * t ≤ (C * (h + 1)) * t := mul_le_mul_of_nonneg_right hinv ht
          _ ≤ (C * (h + 1)) * (t + (h + 1) + |x|) :=
            mul_le_mul_of_nonneg_left htx (mul_nonneg hC0 hq)
          _ = _ := by ring
      _ = _ := Real.sqrt_mul hC0 _
  calc
    _ ≤ ε⁻¹ * (2 * Real.sqrt (ε * t)) :=
      mul_le_mul_of_nonneg_left (age_log_sqrt (mul_nonneg he.le ht)) he'
    _ = 2 * (ε⁻¹ * Real.sqrt (ε * t)) := by ring
    _ ≤ 2 * (Real.sqrt C * Real.sqrt ((h + 1) * (t + (h + 1) + |x|))) :=
      mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by ring

/-- An integral is bounded by the length of the interval and the integral of the square. -/
private lemma age_cs {w : ℝ → ℝ} {J s : ℝ} (_hw : Measurable w) (hs : 0 < s) (hJ : 0 ≤ J)
    (h : (∫⁻ η, ENNReal.ofReal (w η ^ 2)) ≤ ENNReal.ofReal J) (y : ℝ) :
    |∫ η in (0 : ℝ)..y, w η| ≤ s * J + |y| / s := by
  have h1 := SFlow.ofReal_abs_integral_le w 0 y
  have h2 : (∫⁻ η in Icc (min 0 y) (max 0 y), ENNReal.ofReal |w η|) ≤ ENNReal.ofReal (s * J + |y| / s) := by
    calc _ ≤ ∫⁻ η in Icc (min 0 y) (max 0 y), (ENNReal.ofReal s * ENNReal.ofReal (w η ^ 2) + ENNReal.ofReal s⁻¹) := by
          refine lintegral_mono fun η => ?_
          beta_reduce
          rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : 0 ≤ s⁻¹ * (s * |w η| - 1) ^ 2 := by positivity
          have h4 : s⁻¹ * (s * |w η| - 1) ^ 2 = s * |w η| ^ 2 - 2 * |w η| + s⁻¹ := by field_simp; ring
          rw [h4, sq_abs] at h3
          have h5 := abs_nonneg (w η)
          have h6 : 0 ≤ s * w η ^ 2 + s⁻¹ := by positivity
          linarith
      _ = ENNReal.ofReal s * (∫⁻ η in Icc (min 0 y) (max 0 y), ENNReal.ofReal (w η ^ 2)) + ENNReal.ofReal s⁻¹ * ENNReal.ofReal |y| := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const,
            Real.volume_Icc, max_sub_min_eq_abs, sub_zero]
      _ ≤ ENNReal.ofReal s * ENNReal.ofReal J + ENNReal.ofReal s⁻¹ * ENNReal.ofReal |y| := by
          gcongr
          exact (setLIntegral_le_lintegral _ _).trans h
      _ = _ := by
          rw [← ENNReal.ofReal_mul hs.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
            div_eq_inv_mul]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (h1.trans h2)

private lemma age_shift_estimate {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B)
    {c : RefList} (hc : c.Good) {C D : ℝ} (hC : 1 ≤ C) (hD : 1 ≤ D) :
    ∃ A ≥ (1 : ℝ), ∀ (p h t₀ T ε δ : ℝ) (L R : State) (F : Ref)
      (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      6 < p → 0 ≤ h → 0 ≤ t₀ → t₀ ≤ T → ε ∈ Ioc (0 : ℝ) 1 →
      RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      IsAdmRef c δ ε (Ici 0) F →
      (∀ t ≥ 0, |F.u t 0 - (massWave L R 0).u| ≤ D / (1 + ε * t)) →
      (∀ t ≥ 0, (∫⁻ r, ENNReal.ofReal (stateDist (F.state t r) (agedMass L R t r) ^ 2)) ≤
        ENNReal.ofReal (C * (h + 1))) →
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
      IsMassCoord t₀ (t₀ * (massWave L R 0).u) (Icc t₀ T) f y →
      (∀ t ∈ Icc t₀ T, weightedEnt F y f t ≤ ENNReal.ofReal (C * (h + 1))) →
      ∀ t ∈ Icc t₀ T, 0 < t → ∀ x,
        |t * fanMap L R (y t x / t) - x| ≤
          A * Real.sqrt ((h + 1) * (t + (h + 1) + |x|)) +
          D * (ε⁻¹ * Real.log (1 + ε * t)) := by
  have hcm := hc.m_pos
  have hcB := hc.one_le_B
  obtain ⟨K₀, hK₀, hprops⟩ := centered_wave_props hm hB
  obtain ⟨C₁, hC₁, hmain⟩ := Disp.disp_main hcm hcB
  have hK₀p : 0 < K₀ := by linarith
  have hmK : 0 < m / K₀ := by positivity
  set c₁ := max 1 (c.m⁻¹ * C) with hc₁
  have hc₁1 : 1 ≤ c₁ := le_max_left _ _
  set M := 1 + K₀ * B with hM
  have hM0 : 1 ≤ M := by rw [hM]; have : 0 ≤ K₀ * B := by positivity
                         linarith
  set A₁ := C₁ * (c₁ + Real.sqrt (c₁ * M)) with hA₁
  have hA₁0 : 0 ≤ A₁ := by positivity
  set c₂ := c.m⁻¹ * (1 + A₁ + (K₀ * B + c.B)) with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  set m₁ := min c.B⁻¹ (m / K₀) with hm₁
  have hm₁0 : 0 < m₁ := lt_min (inv_pos.2 (by linarith)) hmK
  set J := (m₁ ^ 2)⁻¹ ^ 2 * C with hJ
  have hJ0 : 0 ≤ J := by positivity
  refine ⟨1 + A₁ + (J + c₂), by linarith [add_nonneg hJ0 hc₂0], ?_⟩
  intro p h t₀ T ε δ L R F f f₀ y hp hh ht₀ hT hε hLR hL hR hMid hF hmid hdist hf hy hent t ht ht' x
  obtain ⟨-, hbm, -, hlm, -, -, -, -, -⟩ := hprops L R hLR hL hR hMid
  set u₀ := (massWave L R 0).u with hu₀
  have hu₀b : |u₀| ≤ K₀ * B := (hbm 0).2.2.1
  set q := h + 1 with hq
  have hq0 : 0 < q := by linarith
  have hF' := age_adm_disp hc hF t₀ ht₀ (t₀ * u₀)
  set X := SpaceAux.refPos F t₀ (t₀ * u₀) with hX
  have hX0 : X t₀ 0 = t₀ * u₀ := Disp.refPos_start F t₀ (t₀ * u₀)
  have he0 : 0 < c₁ * q := by positivity
  have hent' : ∀ s ∈ Icc t₀ T, relEnt (f s) (refGas F y s) ≤ ENNReal.ofReal (c₁ * q) := by
    intro s hs
    refine (age_unweight hcm (fun x => (hF.box_θ s (ht₀.trans hs.1) _).1) (hent s hs)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hq0.le
  have hd := hmain t₀ T p (t₀ * u₀) (c₁ * q) F X f f₀ y hF' hp hX0 he0 hf hy hent' t ht x
  have hax := abs_nonneg x
  set Z := t + q + |x| with hZ
  have hZ0 : 0 < Z := by positivity
  have hqZ : q ≤ Z := by linarith
  set P := Real.sqrt (q * Z) with hP
  have hP0 : 0 < P := Real.sqrt_pos.2 (by positivity)
  have hPs : P ^ 2 = q * Z := Real.sq_sqrt (by positivity)
  have hPZ : P ≤ Z := by
    rw [hP, Real.sqrt_le_left hZ0.le]
    nlinarith
  have hqP : q ≤ P := Real.le_sqrt_of_sq_le (by nlinarith)
  have hx₀ : |t₀ * u₀| ≤ K₀ * B * t := by
    rw [abs_mul, abs_of_nonneg ht₀, mul_comm]
    exact mul_le_mul hu₀b ht.1 ht₀ (by positivity)
  have hd1 : |X t (y t x) - x| ≤ A₁ * P := by
    refine hd.trans ?_
    have h1 : t - t₀ + |x - t₀ * u₀| ≤ M * Z := by
      have h2 := abs_sub x (t₀ * u₀)
      have h3 : M * Z = Z + K₀ * B * t + K₀ * B * (q + |x|) := by rw [hM, hZ]; ring
      have h4 : 0 ≤ K₀ * B * (q + |x|) := by positivity
      rw [h3, hZ]
      linarith
    have h2 : Real.sqrt (c₁ * q * (t - t₀ + |x - t₀ * u₀|)) ≤ Real.sqrt (c₁ * M) * P := by
      rw [hP, ← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      calc _ ≤ c₁ * q * (M * Z) := mul_le_mul_of_nonneg_left h1 he0.le
        _ = _ := by ring
    have h3 : c₁ * q ≤ c₁ * P := mul_le_mul_of_nonneg_left hqP (by linarith)
    calc _ ≤ C₁ * (c₁ * P + Real.sqrt (c₁ * M) * P) := mul_le_mul_of_nonneg_left (add_le_add h3 h2) (by linarith)
      _ = _ := by rw [hA₁]; ring
  -- the two maps
  have hut : Continuous fun s : ℝ => F.u (max s t₀) 0 :=
    (Disp.late_continuous hF'.cu).comp (f := fun s : ℝ => (s, (0 : ℝ))) (by fun_prop)
  have hτt : Continuous (F.τ t) := (hF'.slice ht.1).1
  have hρc : Continuous fun η => (massWave L R η).ρ := (AgeStart.continuous_states hK₀p.le hlm).1
  have hρpos : ∀ η, 0 < (massWave L R η).ρ := fun η => hmK.trans_le (hbm η).1
  have hρi : Continuous fun η => ((massWave L R (η / t)).ρ)⁻¹ :=
    (hρc.comp (continuous_id.div_const t)).inv₀ fun η => (hρpos _).ne'
  set w : ℝ → ℝ := fun η => F.τ t η - ((massWave L R (η / t)).ρ)⁻¹ with hw
  have hwc : Continuous w := hτt.sub hρi
  have hmap : X t (y t x) - t * fanMap L R (y t x / t) =
      (∫ s in t₀..t, (F.u (max s t₀) 0 - u₀)) + ∫ η in (0 : ℝ)..(y t x), w η := by
    have h1 : t * (∫ η' in (0 : ℝ)..(y t x / t), ((massWave L R η').ρ)⁻¹) = ∫ η in (0 : ℝ)..(y t x), ((massWave L R (η / t)).ρ)⁻¹ := by
      have h2 := intervalIntegral.integral_comp_div (a := 0) (b := y t x) (fun η => ((massWave L R η).ρ)⁻¹) ht'.ne'
      rw [h2, zero_div, smul_eq_mul]
    have h3 : (∫ s in t₀..t, (F.u (max s t₀) 0 - u₀)) = (∫ s in t₀..t, F.u (max s t₀) 0) - (t - t₀) * u₀ := by
      have hcI : IntervalIntegrable (fun _ : ℝ => u₀) volume t₀ t := continuous_const.intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (hut.intervalIntegrable _ _) hcI, intervalIntegral.integral_const, smul_eq_mul]
    have h4 : (∫ η in (0 : ℝ)..(y t x), w η) = (∫ η in (0 : ℝ)..(y t x), F.τ t η) -
        ∫ η in (0 : ℝ)..(y t x), ((massWave L R (η / t)).ρ)⁻¹ :=
      intervalIntegral.integral_sub (hτt.intervalIntegrable _ _) (hρi.intervalIntegrable _ _)
    rw [h3, h4, ← h1, hX]
    unfold SpaceAux.refPos fanMap
    ring
  have hI1 : |∫ s in t₀..t, (F.u (max s t₀) 0 - u₀)| ≤ D * (ε⁻¹ * Real.log (1 + ε * t)) := by
    have hpos : ∀ s : ℝ, 0 ≤ s → 0 < 1 + ε * s := fun s hs => by have := mul_nonneg hε.1.le hs; linarith
    have hder : ∀ s ∈ uIcc t₀ t, HasDerivAt (fun s => D * (ε⁻¹ * Real.log (1 + ε * s))) (D / (1 + ε * s)) s := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have h1 : HasDerivAt (fun s : ℝ => 1 + ε * s) ε s := by simpa using ((hasDerivAt_id s).const_mul ε).const_add 1
      have h2 := ((h1.log (hpos s (ht₀.trans hs.1)).ne').const_mul ε⁻¹).const_mul D
      convert h2 using 1
      have := (hpos s (ht₀.trans hs.1)).ne'
      have := hε.1.ne'
      field_simp
    have hcD : ContinuousOn (fun s => D / (1 + ε * s)) (uIcc t₀ t) := by
      refine continuousOn_const.div (by fun_prop) fun s hs => ?_
      rw [uIcc_of_le ht.1] at hs
      exact (hpos s (ht₀.trans hs.1)).ne'
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcD.intervalIntegrable
    have h2 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) (f := fun s => F.u (max s t₀) 0 - u₀)
      (g := fun s => D / (1 + ε * s))
      ht.1 (Eventually.of_forall fun s hs => by
        rw [Real.norm_eq_abs, max_eq_left hs.1.le]
        exact hmid s (ht₀.trans hs.1.le)) hcD.intervalIntegrable
    rw [Real.norm_eq_abs, h1] at h2
    refine h2.trans (sub_le_self _ ?_)
    have h3 : 0 ≤ Real.log (1 + ε * t₀) := Real.log_nonneg (by have := mul_nonneg hε.1.le ht₀; linarith)
    have := hε.1
    positivity
  have hyb : |y t x| ≤ c₂ * Z := by
    have h1 := (hF'.X_dist hcm ht.1 (y t x) 0).1
    rw [sub_zero] at h1
    have h2 : |X t 0| ≤ (K₀ * B + c.B) * t := by
      have h3 : X t 0 = t₀ * u₀ + ∫ s in t₀..t, F.u (max s t₀) 0 := by
        rw [hX]; unfold SpaceAux.refPos; rw [intervalIntegral.integral_same, add_zero]
      have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t) (C := c.B)
        (f := fun s => F.u (max s t₀) 0) (fun s _ => hF.box_u _ (ht₀.trans (le_max_right _ _)) 0)
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [ht.1] : 0 ≤ t - t₀)] at h4
      rw [h3]
      refine (abs_add_le _ _).trans ?_
      have h5 : c.B * (t - t₀) ≤ c.B * t := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [add_mul]
      linarith
    have h3 : |X t (y t x) - X t 0| ≤ (1 + A₁ + (K₀ * B + c.B)) * Z := by
      have h4 : X t (y t x) - X t 0 = (X t (y t x) - x) + x + -(X t 0) := by ring
      rw [h4]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg]
      have h5 : A₁ * P ≤ A₁ * Z := mul_le_mul_of_nonneg_left hPZ hA₁0
      have h6 : (K₀ * B + c.B) * t ≤ (K₀ * B + c.B) * Z :=
        mul_le_mul_of_nonneg_left (by linarith) (by have : 0 ≤ K₀ * B := by positivity
                                                    linarith)
      have h7 : |x| ≤ Z := by linarith
      rw [add_mul, add_mul, one_mul]
      linarith
    have h4 := h1.trans h3
    rw [hc₂, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hcm]
    linarith
  have hI2 : |∫ η in (0 : ℝ)..(y t x), w η| ≤ (J + c₂) * P := by
    have hJi : (∫⁻ η, ENNReal.ofReal (w η ^ 2)) ≤ ENNReal.ofReal (J * q) := by
      have h1 : ∀ η, ENNReal.ofReal (w η ^ 2) ≤ ENNReal.ofReal ((m₁ ^ 2)⁻¹ ^ 2) *
          ENNReal.ofReal (stateDist (F.state t η) (agedMass L R t η) ^ 2) := by
        intro η
        rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, ← sq_abs (w η)]
        refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) ?_ 2)
        have e1 : agedMass L R t η = massWave L R (η / t) := ite_eq_right ht'.ne'
        have hτ := hF'.bτ t ht.1 η
        have hτ0 : 0 < F.τ t η := hcm.trans_le hτ.1
        have h2 := SpaceAux.abs_inv_sub_inv_le hm₁0 (x := (F.τ t η)⁻¹) (z := (massWave L R (η / t)).ρ)
          ((min_le_left _ _).trans (inv_anti₀ hτ0 hτ.2)) ((min_le_right _ _).trans (hbm _).1)
        rw [inv_inv, div_eq_inv_mul (|_|)] at h2
        change |F.τ t η - ((massWave L R (η / t)).ρ)⁻¹| ≤ _
        refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [e1]
        change |(F.state t η).ρ - (massWave L R (η / t)).ρ| ≤ _
        unfold stateDist
        have a1 := abs_nonneg ((F.state t η).u - (massWave L R (η / t)).u)
        have a2 := abs_nonneg ((F.state t η).θ - (massWave L R (η / t)).θ)
        linarith
      refine (lintegral_mono h1).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (hdist t ht'.le) _).trans (le_of_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity), hJ]
      congr 1; ring
    have h1 := age_cs (s := P / q) (J := J * q) hwc.measurable (by positivity) (by positivity) hJi (y t x)
    refine h1.trans ?_
    have h2 : P / q * (J * q) = J * P := by field_simp
    have h3 : |y t x| / (P / q) ≤ c₂ * P := by
      rw [div_le_iff₀ (by positivity)]
      calc |y t x| ≤ c₂ * Z := hyb
        _ = c₂ * (P ^ 2 / q) := by rw [hPs]; field_simp
        _ = _ := by ring
    have h4 : 0 ≤ J * P := by positivity
    have h5 : 0 ≤ c₂ * P := by positivity
    rw [h2, add_mul]
    linarith
  have hfin : t * fanMap L R (y t x / t) - x = (X t (y t x) - x) +
      -((∫ s in t₀..t, (F.u (max s t₀) 0 - u₀)) + ∫ η in (0 : ℝ)..(y t x), w η) := by rw [← hmap]; ring
  rw [hfin]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  have h6 := abs_add_le (∫ s in t₀..t, (F.u (max s t₀) 0 - u₀)) (∫ η in (0 : ℝ)..(y t x), w η)
  have h7 : (1 + A₁ + (J + c₂)) * P = P + A₁ * P + (J + c₂) * P := by ring
  rw [h7]
  linarith

/-- The functions `𝖸` and `X̄` in Step 3 of Section 11.2, (11.3) and (11.4) together: the point of the gas with the mass coordinate `y(t, x)`
is close to the point of the centered wave with this coordinate. -/
theorem age_displacement (H : CitedInputs) {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ C ≥ (1 : ℝ), ∀ (p h t₀ T : ℝ) (L R : State) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ), 6 < p → 0 ≤ h → 0 ≤ t₀ →
      t₀ ≤ T → RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ → IsMassCoord t₀ (t₀ * (massWave L R 0).u) (Icc t₀ T) f y →
      relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h → ∀ t ∈ Icc t₀ T, 0 < t → ∀ x,
        |t * fanMap L R (y t x / t) - x| ≤ C * Real.sqrt ((h + 1) * (t + (h + 1) + |x|)) := by
  obtain ⟨c, hc, K, hK, C, hC, hbal⟩ := age_balance H hm hB
  obtain ⟨D, hD, hmid⟩ := smooth_wave_mid hm hB
  obtain ⟨A, hA, hshift⟩ := age_shift_estimate hm hB hc hC hD
  have hD0 : 0 ≤ D := by linarith
  refine ⟨A + D * (2 * Real.sqrt C), ?_, ?_⟩
  · exact hA.trans (le_add_of_nonneg_right (by positivity))
  intro p h t₀ T L R f f₀ y hp hh ht₀ hT hLR hL hR hM hf hy he t ht ht' x
  obtain ⟨ε, hε, hinv, hbal'⟩ := hbal h hh
  obtain ⟨⟨δ, had⟩, hdist, hest⟩ := hbal' L R hLR hL hR hM
  obtain ⟨d, _, hd, _⟩ :=
    hest p t₀ (Icc t₀ T) f f₀ y hp ht₀ ordConnected_Icc ⟨le_rfl, hT⟩
      (fun _ hr => hr.1) hf hy he
  have hw : ∀ r ∈ Icc t₀ T,
      weightedEnt (smoothWave L R K ε) y f r ≤ ENNReal.ofReal (C * (h + 1)) :=
    fun r hr => (le_add_of_nonneg_right (bot_le)).trans (hd r hr)
  have h1 := hshift p h t₀ T ε δ L R (smoothWave L R K ε) f f₀ y
    hp hh ht₀ hT hε hLR hL hR hM had (hmid L R hLR hL hR hM K hK ε hε)
    hdist hf hy hw t ht ht' x
  have h2 := age_mid_error (x := x) hε.1 hC hh ht'.le hinv
  calc
    _ ≤ _ := h1
    _ ≤ A * Real.sqrt ((h + 1) * (t + (h + 1) + |x|)) +
        D * (2 * Real.sqrt C * Real.sqrt ((h + 1) * (t + (h + 1) + |x|))) :=
      add_le_add_right (mul_le_mul_of_nonneg_left h2 hD0) _
    _ = _ := by ring

private lemma age_centered_bounds {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ K ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B →
      R.InBox m B → (midState L R).InBox m B → ∀ a b : ℝ,
        stateDist (centeredWave L R a) (centeredWave L R b) ≤ K ∧
        stateDist (centeredWave L R a) (centeredWave L R b) ≤ K * |a - b| ∧
        (2 * K ≤ |b| → 2 * |a - b| ≤ |b| →
          centeredWave L R a = centeredWave L R b) := by
  obtain ⟨K, hK, hprops⟩ := centered_wave_props hm hB
  have hKB : 0 ≤ 4 * (K * B) := by positivity
  refine ⟨K + 4 * (K * B), by linarith, fun L R hLR hL hR hM a b => ?_⟩
  obtain ⟨-, -, hbox, -, hlip, -, -, hleft, hright⟩ := hprops L R hLR hL hR hM
  refine ⟨?_, ?_, fun hb hab => ?_⟩
  · have := AgeStart.stateDist_box (by positivity : 0 < m / K) (hbox a) (hbox b)
    linarith
  · exact (hlip a b).trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  · rcases le_total 0 b with h0 | h0
    · rw [abs_of_nonneg h0] at hb hab
      have h1 := neg_abs_le (a - b)
      rw [hright a (by linarith), hright b (by linarith)]
    · rw [abs_of_nonpos h0] at hb hab
      have h1 := le_abs_self (a - b)
      rw [hleft a (by linarith), hleft b (by linarith)]

private lemma age_distance_integral {m B C : ℝ} (hm : 0 < m) (hB : 1 ≤ B)
    (hC : 1 ≤ C) :
    ∃ D ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R →
      L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      ∀ (E t : ℝ) (z : ℝ → ℝ), 0 < E → 0 < t →
      (∀ x, |z x - x| ≤ C * Real.sqrt (E * (t + E + |x|))) →
      (∫⁻ x, ENNReal.ofReal
        (stateDist (centeredWave L R (z x / t)) (centeredWave L R (x / t)) ^ 2)) ≤
        ENNReal.ofReal (D * E) := by
  obtain ⟨K, hK, hcenter⟩ := age_centered_bounds hm hB
  obtain ⟨D, hD, hi⟩ := Disp.dist_int hK hC
  refine ⟨D, hD, fun L R hLR hL hR hMid E t z hE ht hz => ?_⟩
  have h1 := fun x => hcenter L R hLR hL hR hMid (z x / t) (x / t)
  exact hi E t z (fun x => stateDist (centeredWave L R (z x / t)) (centeredWave L R (x / t))) hE ht hz
    (fun x => AgeStart.stateDist_nonneg _ _) (fun x => (h1 x).1) (fun x => (h1 x).2.1)
    (fun x ha hb => by rw [(h1 x).2.2 ha hb]; exact AgeStart.stateDist_self _)

private lemma age_change_reference {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B)
    {c : RefList} (hc : c.Good) {C : ℝ} (hC : 1 ≤ C) :
    ∃ D ≥ (1 : ℝ), ∀ (p h t₀ T ε δ : ℝ) (L R : State) (F : Ref)
      (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) (y : ℝ → ℝ → ℝ),
      6 < p → 0 ≤ h → 0 ≤ t₀ → t₀ ≤ T → ε ∈ Ioc (0 : ℝ) 1 →
      RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      IsAdmRef c δ ε (Ici 0) F →
      IsSolution 1 p t₀ (Icc t₀ T) f f₀ →
      IsMassCoord t₀ (t₀ * (massWave L R 0).u) (Icc t₀ T) f y →
      ∀ t ∈ Icc t₀ T, 0 < t →
        weightedEnt F y f t ≤ ENNReal.ofReal (C * (h + 1)) →
        (∫⁻ r, ENNReal.ofReal (stateDist (F.state t r) (agedMass L R t r) ^ 2)) ≤
          ENNReal.ofReal (C * (h + 1)) →
        relEnt (f t) (waveGas L R t) ≤ ENNReal.ofReal (D * (h + 1)) +
          ENNReal.ofReal D * (∫⁻ x, ENNReal.ofReal
            (stateDist (centeredWave L R (fanMap L R (y t x / t)))
              (centeredWave L R (x / t)) ^ 2)) := by
  have hcm := hc.m_pos
  have hcB := hc.one_le_B
  obtain ⟨K₀, hK₀, hprops⟩ := centered_wave_props hm hB
  have hK₀p : 0 < K₀ := by linarith
  -- one box for all states
  set a := min (min c.m c.B⁻¹) (m / K₀) with ha
  set b := max (max c.B c.m⁻¹) (K₀ * B) with hb
  have ha0 : 0 < a := lt_min (Disp.box_pos hcm hcB) (by positivity)
  have hb1 : 1 ≤ b := (Disp.box_one (m := c.m) hcB).trans (le_max_left _ _)
  obtain ⟨Cr, hCr, hch⟩ := SFlow.relEnt_change ha0 hb1
  obtain ⟨Cp, hCp, hpull⟩ := Disp.pull_sq (K := 4 * b) ha0 hb1 (by linarith)
  set k := c.m⁻¹ * C with hk
  have hk0 : 0 ≤ k := by positivity
  have hCr0 : 0 < Cr := by linarith
  have hD1 : 1 ≤ Cr * k + Cr * (2 * (Cp * (C + k))) + 2 * Cr := by
    have n1 : 0 ≤ Cr * k := by positivity
    have n2 : 0 ≤ Cr * (2 * (Cp * (C + k))) := by positivity
    linarith
  refine ⟨Cr * k + Cr * (2 * (Cp * (C + k))) + 2 * Cr, hD1, ?_⟩
  intro p h t₀ T ε δ L R F f f₀ y hp hh ht₀ hT hε hLR hL hR hMid hF hf hy t ht ht' hent hdist
  obtain ⟨hfan, hbm, hbc, hlm, hlc, -, -, -, -⟩ := hprops L R hLR hL hR hMid
  have hF' := age_adm_disp hc hF t₀ ht₀ 0
  obtain ⟨y', hyc, hye, -⟩ := Disp.massCoord_clamp hT hy
  have hyt : Measurable (y t) := by
    rw [← hye t ht]
    exact hyc.measurable.comp measurable_prodMk_left
  have hq0 : 0 < h + 1 := by linarith
  have h1 : relEnt (f t) (fun z => (F.state t (y t z.1)).gas z.2) ≤ ENNReal.ofReal (k * (h + 1)) := by
    refine (age_unweight hcm (fun x => (hF.box_θ t ht'.le _).1) hent).trans (le_of_eq ?_)
    rw [hk, mul_assoc]
  have hbF : ∀ r, (F.state t r).InBox a b := fun r =>
    AgeStart.inBox_mono_two (min_le_left _ _) (le_max_left _ _) (hF'.box hcm ht.1 r)
  have hbW : ∀ ξ, (centeredWave L R ξ).InBox a b := fun ξ =>
    AgeStart.inBox_mono_two (min_le_right _ _) (le_max_right _ _) (hbc ξ)
  have hbM : ∀ r, (agedMass L R t r).InBox a b := fun r => by
    have e1 : agedMass L R t r = massWave L R (r / t) := ite_eq_right ht'.ne'
    rw [e1]
    exact AgeStart.inBox_mono_two (min_le_right _ _) (le_max_right _ _) (hbm _)
  have m1 : SFlow.StateMeas fun x => F.state t (y t x) := hF'.stateMeas ht.1 hyt
  have m2 : SFlow.StateMeas fun x => centeredWave L R (x / t) := by
    obtain ⟨c1, c2, c3⟩ := AgeStart.continuous_states hK₀p.le hlc
    have hd : Continuous fun x : ℝ => x / t := continuous_id.div_const t
    exact ⟨(c1.comp hd).measurable, (c2.comp hd).measurable, (c3.comp hd).measurable⟩
  have hfm : Measurable (f t) := hf.meas.comp measurable_prodMk_left
  have hf0 := hf.nonneg t ht
  set I := ∫⁻ x, ENNReal.ofReal (stateDist (centeredWave L R (fanMap L R (y t x / t))) (centeredWave L R (x / t)) ^ 2) with hI
  rcases eq_or_ne I ⊤ with hIt | hIt
  · rw [hIt, ENNReal.mul_top (by
      have : 0 < Cr * k + Cr * (2 * (Cp * (C + k))) + 2 * Cr := by positivity
      exact (ENNReal.ofReal_pos.2 this).ne')]
    simp
  · set i := I.toReal with hi
    have hIe : I = ENNReal.ofReal i := (ENNReal.ofReal_toReal hIt).symm
    have hi0 : 0 ≤ i := ENNReal.toReal_nonneg
    -- the part that comes from the reference
    have h2 : (∫⁻ x, ENNReal.ofReal (stateDist (F.state t (y t x)) (agedMass L R t (y t x)) ^ 2)) ≤
        ENNReal.ofReal (Cp * (C * (h + 1) + k * (h + 1))) := by
      have h3 := hpull (k * (h + 1)) 0 (C * (h + 1)) (fun x => F.state t (y t x)) (f t) (fun x => y t x - y t 0)
        (fun r => stateDist (F.state t (r + y t 0)) (agedMass L R t (r + y t 0))) (by positivity) (by positivity) m1
        (fun x => hbF _) hfm hf0 (sub_self _) (fun x x' => by rw [← hy.space t ht x x']; ring) h1
        (fun r => AgeStart.stateDist_nonneg _ _) (fun r => AgeStart.stateDist_box ha0 (hbF _) (hbM _))
        (by
          rw [lintegral_add_right_eq_self (fun r => ENNReal.ofReal (stateDist (F.state t r) (agedMass L R t r) ^ 2)) (y t 0)]
          exact hdist)
      simpa only [sub_add_cancel] using h3
    have h3 : (∫⁻ x, ENNReal.ofReal (stateDist (F.state t (y t x)) (centeredWave L R (x / t)) ^ 2)) ≤
        ENNReal.ofReal (2 * (Cp * (C * (h + 1) + k * (h + 1))) + 2 * i) := by
      have hmI : Measurable fun x => ENNReal.ofReal (2 * stateDist (centeredWave L R (fanMap L R (y t x / t)))
          (centeredWave L R (x / t)) ^ 2) := by
        obtain ⟨c1, c2, c3⟩ := AgeStart.continuous_states hK₀p.le hlm
        have hd : Measurable fun x : ℝ => y t x / t := hyt.div_const t
        obtain ⟨d1, d2, d3⟩ := m2
        simp only [hfan]
        have habs : ∀ {k k' : ℝ → ℝ}, Measurable k → Measurable k' → Measurable fun x => |k x - k' x| :=
          fun hk hk' => continuous_abs.measurable.comp (hk.sub hk')
        unfold stateDist
        exact (((((habs (c1.measurable.comp hd) d1).add (habs (c2.measurable.comp hd) d2)).add
          (habs (c3.measurable.comp hd) d3)).pow_const 2).const_mul 2).ennreal_ofReal
      calc _ ≤ ∫⁻ x, (ENNReal.ofReal 2 * ENNReal.ofReal (stateDist (F.state t (y t x)) (agedMass L R t (y t x)) ^ 2) +
            ENNReal.ofReal (2 * stateDist (centeredWave L R (fanMap L R (y t x / t))) (centeredWave L R (x / t)) ^ 2)) := by
            refine lintegral_mono fun x => ?_
            beta_reduce
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            have e1 : agedMass L R t (y t x) = centeredWave L R (fanMap L R (y t x / t)) := by
              rw [hfan]; exact ite_eq_right ht'.ne'
            have h4 := AgeStart.stateDist_triangle (F.state t (y t x)) (agedMass L R t (y t x)) (centeredWave L R (x / t))
            rw [← e1]
            have h5 := AgeStart.stateDist_nonneg (F.state t (y t x)) (centeredWave L R (x / t))
            nlinarith [sq_nonneg (stateDist (F.state t (y t x)) (agedMass L R t (y t x)) -
              stateDist (agedMass L R t (y t x)) (centeredWave L R (x / t)))]
        _ = ENNReal.ofReal 2 * (∫⁻ x, ENNReal.ofReal (stateDist (F.state t (y t x)) (agedMass L R t (y t x)) ^ 2)) +
              ENNReal.ofReal 2 * I := by
            have e2 : (∫⁻ x, ENNReal.ofReal (2 * stateDist (centeredWave L R (fanMap L R (y t x / t)))
                (centeredWave L R (x / t)) ^ 2)) = ENNReal.ofReal 2 * I := by
              rw [hI, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun x => ?_
              exact ENNReal.ofReal_mul (by norm_num)
            rw [lintegral_add_right _ hmI, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, e2]
        _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Cp * (C * (h + 1) + k * (h + 1))) + ENNReal.ofReal 2 * ENNReal.ofReal i := by
            rw [hIe]
            gcongr
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have h4 := hch (fun x => F.state t (y t x)) (fun x => centeredWave L R (x / t)) (f t) m1 m2 (fun x => hbF _) (fun x => hbW _)
      hfm hf0 (k * (h + 1)) (2 * (Cp * (C * (h + 1) + k * (h + 1))) + 2 * i) (by positivity) (by positivity) h1 h3
    have e2 : relEnt (f t) (waveGas L R t) = relEnt (f t) (fun z => (centeredWave L R (z.1 / t)).gas z.2) := rfl
    rw [e2, hIe, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine h4.trans (ENNReal.ofReal_le_ofReal ?_)
    have n1 : 0 ≤ Cr * k * i := by positivity
    have n2 : 0 ≤ Cr * (2 * (Cp * (C + k))) * i := by positivity
    have n3 : 0 ≤ 2 * Cr * (h + 1) := by positivity
    nlinarith

set_option maxHeartbeats 1000000 in
/-- Step 3 in Section 11.2, (1.9): the entropy relative to the centered wave. The constant depends only on the box. -/
theorem age_entropy (H : CitedInputs) {m B : ℝ} (hm : 0 < m) :
    ∃ C ≥ (1 : ℝ), ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      ∀ (p h t₀ T : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), 6 < p → 0 ≤ h → 0 ≤ t₀ → t₀ ≤ T →
        IsSolution 1 p t₀ (Icc t₀ T) f f₀ → relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h → ∀ t ∈ Icc t₀ T, 0 < t →
          relEnt (f t) (waveGas L R t) ≤ ENNReal.ofReal (C * (h + 1)) := by
  have hB : 1 ≤ max B 1 := le_max_right _ _
  obtain ⟨c, hc, K, hK, C, hC, hbal⟩ := age_balance H hm hB
  obtain ⟨A, hA, hdisp⟩ := age_displacement H hm hB
  obtain ⟨D, hD, hdist⟩ := age_distance_integral hm hB hA
  obtain ⟨G, hG, hchange⟩ := age_change_reference hm hB hc hC
  have hG0 : 0 < G := by linarith
  have hD0 : 0 < D := by linarith
  refine ⟨G + G * D, hG.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  intro L R hLR hL hR hM p h t₀ T f f₀ hp hh ht₀ hT hf he t ht ht'
  have hL' := age_enlarge_box hL
  have hR' := age_enlarge_box hR
  have hM' := age_enlarge_box hM
  obtain ⟨y, hy, _⟩ :=
    SFlow.exists_measCoord (t₀ * (massWave L R 0).u) hp hT hf
  obtain ⟨ε, hε, _, hbal'⟩ := hbal h hh
  obtain ⟨⟨δ, had⟩, hfan, hest⟩ := hbal' L R hLR hL' hR' hM'
  obtain ⟨d, _, hd, _⟩ :=
    hest p t₀ (Icc t₀ T) f f₀ y hp ht₀ ordConnected_Icc ⟨le_rfl, hT⟩
      (fun _ hr => hr.1) hf hy he
  have hw : weightedEnt (smoothWave L R K ε) y f t ≤ ENNReal.ofReal (C * (h + 1)) :=
    (le_add_of_nonneg_right (bot_le)).trans (hd t ht)
  have hcmp := hchange p h t₀ T ε δ L R (smoothWave L R K ε) f f₀ y
    hp hh ht₀ hT hε hLR hL' hR' hM' had hf hy t ht ht' hw (hfan t ht'.le)
  let z := fun x => t * fanMap L R (y t x / t)
  have hz : ∀ x, |z x - x| ≤ A * Real.sqrt ((h + 1) * (t + (h + 1) + |x|)) :=
    hdisp p h t₀ T L R f f₀ y hp hh ht₀ hT hLR hL' hR' hM' hf hy he t ht ht'
  have hq : 0 < h + 1 := by linarith
  have hi := hdist L R hLR hL' hR' hM' (h + 1) t z hq ht' hz
  have hz' : ∀ x, z x / t = fanMap L R (y t x / t) := by
    intro x
    dsimp [z]
    exact mul_div_cancel_left₀ _ ht'.ne'
  simp only [hz'] at hi
  calc
    _ ≤ _ := hcmp
    _ ≤ ENNReal.ofReal (G * (h + 1)) +
        ENNReal.ofReal G * ENNReal.ofReal (D * (h + 1)) :=
      add_le_add_right (mul_le_mul_right hi _) _
    _ = ENNReal.ofReal ((G + G * D) * (h + 1)) := by
      rw [← ENNReal.ofReal_mul hG0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

/-- The remark after **Theorem 1.10**, `theorem_1_10_norm` in Theorems.lean. -/
theorem age_theorem_norm (H : CitedInputs) {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (P h : ℝ) :
    ∃ W : ℝ, ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      ∀ t₀ ≥ (0 : ℝ), ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ ≤ ENNReal.ofReal P → relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h →
          IsSolution 1 p t₀ (Ici t₀) f f₀ → ∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal W := by
  obtain ⟨W, _, hW⟩ := age_norm (B := B) H hp hm P h
  refine ⟨W, ?_⟩
  intro L R hLR hL hR hM t₀ ht₀ f f₀ hf₀ h0 hn he hf t ht
  exact hW L R hLR hL hR hM t₀ ht₀ t ht f f₀ hf₀ h0 hn he
    (age_restrict hf t) t ⟨ht, le_rfl⟩

private lemma age_convergence (H : CitedInputs) {p m B t₀ W E : ℝ}
    {L R : State} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hp : 6 < p) (hm : 0 < m) (hLR : RarefactionConnected L R)
    (hL : L.InBox m B) (hR : R.InBox m B) (hM : (midState L R).InBox m B)
    (hf : IsSolution 1 p t₀ (Ici t₀) f f₀)
    (hn : ∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal W)
    (he : ∀ t ≥ t₀, 0 < t → relEnt (f t) (waveGas L R t) ≤ ENNReal.ofReal E) :
    Tendsto (fun t => phaseNorm p (fun z => f t z - waveGas L R t z)) atTop (𝓝 0) := by
  have hW : 0 < max W 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hE : 0 < max E 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨ts, hts, W', hsurv⟩ := rarefaction_survives (B := B) H hp hm hW hE
  let s := max t₀ ts
  have hs : t₀ ≤ s := le_max_left _ _
  have hss : ts ≤ s := le_max_right _ _
  have hs0 : 0 < s := by linarith
  have hmeas : Measurable (f s) := by
    have hm' : Measurable (fun z : Phase => (s, z)) :=
      measurable_const.prodMk measurable_id
    exact hf.meas.comp hm'
  have hpos : ∀ z, 0 ≤ f s z := hf.nonneg s hs
  have hns : phaseNorm p (f s) ≤ ENNReal.ofReal (max W 1) :=
    (hn s hs).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have hes : relEnt (f s) (waveGas L R s) ≤ ENNReal.ofReal (max E 1) :=
    (he s hs hs0).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨g, hg, _, _, hconv⟩ :=
    hsurv L R hLR hL hR hM s hss (f s) hmeas hpos hns hes
  apply hconv.congr'
  filter_upwards [eventually_ge_atTop s] with t ht
  have hfr := solution_restart hp hs ht (age_restrict hf t)
  have heq : g t =ᵐ[volume] f t :=
    solution_unique hp ht (age_restrict hg t) hfr t ⟨ht, le_rfl⟩
  apply SFlow.phaseNorm_congr
  filter_upwards [heq] with z hz
  exact congrArg (fun a => a - waveGas L R t z) hz

/-- **Theorem 1.10**, `theorem_1_10` in Theorems.lean. -/
theorem age_theorem (H : CitedInputs) {m B : ℝ} (hm : 0 < m) :
    ∃ C : ℝ, ∀ L R : State, RarefactionConnected L R → L.InBox m B → R.InBox m B → (midState L R).InBox m B →
      ∀ p > (6 : ℝ), ∀ t₀ ≥ (0 : ℝ), ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        phaseNorm p f₀ < ⊤ → relEnt f₀ (agedGas L R t₀) < ⊤ →
          ∃ f : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) g f₀ → ∀ t ≥ t₀, g t =ᵐ[volume] f t) ∧
            (∃ W : ℝ, ∀ t ≥ t₀, phaseNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => phaseNorm p (fun z => f t z - waveGas L R t z)) atTop (𝓝 0) ∧
            ∀ t ≥ t₀, 0 < t → relEnt (f t) (waveGas L R t) ≤
              ENNReal.ofReal C * (relEnt f₀ (agedGas L R t₀) + 1) := by
  obtain ⟨C, hC, hent⟩ := age_entropy (B := B) H hm
  refine ⟨C, ?_⟩
  intro L R hLR hL hR hM p hp t₀ ht₀ f₀ hf₀ h0 hn he
  let h := (relEnt f₀ (agedGas L R t₀)).toReal
  let P := (phaseNorm p f₀).toReal
  have hh : 0 ≤ h := ENNReal.toReal_nonneg
  have heq : ENNReal.ofReal h = relEnt f₀ (agedGas L R t₀) :=
    ENNReal.ofReal_toReal he.ne
  have hpeq : ENNReal.ofReal P = phaseNorm p f₀ :=
    ENNReal.ofReal_toReal hn.ne
  have he' : relEnt f₀ (agedGas L R t₀) ≤ ENNReal.ofReal h := heq.symm.le
  have hn' : phaseNorm p f₀ ≤ ENNReal.ofReal P := hpeq.symm.le
  obtain ⟨f, hf, huniq⟩ := age_exists H hp ht₀ hLR hf₀ h0 hn he
  obtain ⟨W, hnorm⟩ := age_theorem_norm (B := B) H hp hm P h
  have hnall := hnorm L R hLR hL hR hM t₀ ht₀ f f₀ hf₀ h0 hn' he' hf
  have heall : ∀ t ≥ t₀, 0 < t →
      relEnt (f t) (waveGas L R t) ≤ ENNReal.ofReal (C * (h + 1)) := by
    intro t ht ht'
    exact hent L R hLR hL hR hM p h t₀ t f f₀ hp hh ht₀ ht
      (age_restrict hf t) he' t ⟨ht, le_rfl⟩ ht'
  have hconv := age_convergence H hp hm hLR hL hR hM hf hnall heall
  refine ⟨f, hf, huniq, ⟨W, hnall⟩, hconv, ?_⟩
  intro t ht ht'
  have hC0 : 0 ≤ C := by linarith
  have hfinal := heall t ht ht'
  rw [ENNReal.ofReal_mul hC0, ENNReal.ofReal_add hh zero_le_one,
    ENNReal.ofReal_one, heq] at hfinal
  exact hfinal

end GasFollowsEuler
