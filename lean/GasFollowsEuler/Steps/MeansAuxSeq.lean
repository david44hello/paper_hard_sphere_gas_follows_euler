-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.MeansAuxQ

public import GasFollowsEuler.Steps.MeansAuxRigid

public import GasFollowsEuler.Steps.MeansAuxRef

@[expose] public section

/-!
# Auxiliary lemmas for Proposition 4.5: the gas near points `(t_n, a_n)` with `t_n → ∞`
-/

namespace GasFollowsEuler.MeansAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The gas at the time `t`, seen from the point `a`. -/
def sh (f : ℝ → Phase → ℝ) (t a : ℝ) : Phase → ℝ := fun z => f t (a + z.1, z.2)

/-- The integral of `|Q(f, f)|` along a free path in the time interval `[t, t + 1]`. -/
noncomputable def pathQ (f : ℝ → Phase → ℝ) (t a : ℝ) (z : Phase) : ℝ≥0∞ :=
  ∫⁻ r in Icc (0 : ℝ) 1, ENNReal.ofReal |Q (sl (sh f (t + r) a) (z.1 + r * z.2 0)) z.2|

lemma trans_mp (a : ℝ) : MeasurePreserving (fun z : Phase => (a + z.1, z.2)) volume volume := by
  rw [Measure.volume_eq_prod]
  exact (measurePreserving_add_left volume a).prod (MeasurePreserving.id volume)

lemma lintegral_unit_shift (g : ℝ → ℝ≥0∞) (t : ℝ) : (∫⁻ r in Icc t (t + 1), g r) = ∫⁻ r in Icc (0 : ℝ) 1, g (t + r) := by
  have h1 := (measurePreserving_add_left volume t).setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft t) g (Icc t (t + 1))
  rw [← h1]
  congr 2
  ext r
  simp

lemma totalProd_eq (f : ℝ → Phase → ℝ) (t a : ℝ) :
    totalProd f t (t + 1) = ∫⁻ r in Icc (0 : ℝ) 1, ∫⁻ x : ℝ, entProd (sl (sh f (t + r) a) x) := by
  rw [totalProd, lintegral_unit_shift]
  refine lintegral_congr fun r => ?_
  exact (lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun x => entProd (fun v => f (t + r) (x, v))) a).symm

/-- A sequence with bounds of the kind of Young's inequality tends to zero. -/
lemma tendsto_young {u d : ℕ → ℝ≥0∞} {C₁ : ℝ≥0∞} (hC : C₁ ≠ ⊤)
    (h : ∀ n, ∀ η : ℝ, 0 < η → u n ≤ ENNReal.ofReal η * C₁ + ENNReal.ofReal (4 / η) * d n) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨η, hη, h1⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal η * C₁ ≤ ε / 2 := by
    have hl : Tendsto (fun η : ℝ => ENNReal.ofReal η * C₁) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
        have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        rwa [ENNReal.ofReal_zero] at this
      simpa using ENNReal.Tendsto.mul_const h2 (Or.inr hC)
    obtain ⟨η, h3, h4⟩ := ((hl.eventually (ge_mem_nhds hε2)).and self_mem_nhdsWithin).exists
    exact ⟨η, h4, h3⟩
  have h2 : Tendsto (fun n => ENNReal.ofReal (4 / η) * d n) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hd (Or.inr ENNReal.ofReal_ne_top)
  filter_upwards [h2.eventually (ge_mem_nhds hε2)] with n hn
  calc u n ≤ _ := h n η hη
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 hn
    _ = ε := ENNReal.add_halves ε

section

variable {c : RefConst} {m B K p W H₂ t₀ : ℝ} {L R : State} {F : Ref} {y : ℝ → ℝ → ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}

lemma measurable_sh (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) (t a : ℝ) : Measurable (sh f t a) :=
  hf.sol.meas.comp (by fun_prop : Measurable fun z : Phase => (t, (a + z.1, z.2)))

lemma bound_sh (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) {t : ℝ} (ht : t₀ ≤ t) (a : ℝ) :
    ∀ᵐ z : Phase, ang z.2 ^ p * sh f t a z ≤ max W 1 := by
  have h1 : ∀ᵐ z : Phase, ang z.2 ^ p * f t z ≤ max W 1 := by
    filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
      (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f t z|))] with z hz
    have h2 := (hz.trans (hf.norm t ht)).trans (ENNReal.ofReal_le_ofReal (le_max_left W 1))
    rw [abs_of_nonneg (hf.sol.nonneg t ht z)] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (zero_le_one.trans (le_max_right _ _))).mp h2
  exact (trans_mp a).quasiMeasurePreserving.ae h1

lemma velAdm_sh (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) {t : ℝ} (ht : t₀ ≤ t) (a : ℝ) :
    ∀ᵐ x : ℝ, VelAdm p (max W 1) (sl (sh f t a) x) := by
  filter_upwards [ae_ae_phase (bound_sh hf ht a)] with x hx
  exact velAdm_of_ae ((measurable_sh hf t a).comp (measurable_const.prodMk measurable_id)) (fun v => hf.sol.nonneg t ht _) hx

/-- The change of the gas along the free paths. -/
lemma transport_bound (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) {t : ℝ} (ht : t₀ ≤ t) (a : ℝ) :
    ∀ᵐ z : Phase, ∀ s ∈ Icc (0 : ℝ) 1,
      ENNReal.ofReal |sh f (t + s) a (z.1 + s * z.2 0, z.2) - sh f t a z| ≤ pathQ f t a z := by
  have h0 := (trans_mp a).quasiMeasurePreserving.ae ((shift_mp (-(t - t₀))).quasiMeasurePreserving.ae hf.sol.mild)
  filter_upwards [h0] with z hz s hs
  have hts : t₀ ≤ t + s := by linarith [hs.1]
  obtain ⟨i1, e1⟩ := hz (t + s) hts
  obtain ⟨i2, e2⟩ := hz t ht
  set g : ℝ → ℝ := fun q => Q (fun w => f q (a + z.1 + -(t - t₀) * z.2 0 + (q - t₀) * z.2 0, w)) z.2
  have x1 : a + z.1 + -(t - t₀) * z.2 0 + (t + s - t₀) * z.2 0 = a + (z.1 + s * z.2 0) := by ring
  have x2 : a + z.1 + -(t - t₀) * z.2 0 + (t - t₀) * z.2 0 = a + z.1 := by ring
  rw [x1] at e1
  rw [x2] at e2
  have h3 : sh f (t + s) a (z.1 + s * z.2 0, z.2) - sh f t a z = ∫ q in t..(t + s), g q := by
    have h4 := intervalIntegral.integral_interval_sub_left i1 i2
    simp only [sh]
    rw [e1, e2, ← h4]
    ring
  have hle : t ≤ t + s := by linarith [hs.1]
  rw [h3, intervalIntegral.integral_of_le hle, ← Real.enorm_eq_ofReal_abs]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  calc (∫⁻ q in Ioc t (t + s), ‖g q‖ₑ) ≤ ∫⁻ q in Icc t (t + 1), ‖g q‖ₑ :=
        lintegral_mono_set fun q hq => ⟨hq.1.le, hq.2.trans (by linarith [hs.2])⟩
    _ = ∫⁻ r in Icc (0 : ℝ) 1, ‖g (t + r)‖ₑ := lintegral_unit_shift _ t
    _ = pathQ f t a z := by
        refine lintegral_congr fun r => ?_
        rw [Real.enorm_eq_ofReal_abs]
        have x3 : a + z.1 + -(t - t₀) * z.2 0 + (t + r - t₀) * z.2 0 = a + (z.1 + r * z.2 0) := by ring
        simp only [g, x3]
        rfl

/-- Bounded `x` and `v₁`. -/
def boxSet (k : ℕ) : Set Phase := {z | |z.1| ≤ k ∧ |z.2 0| ≤ k}

lemma measurableSet_boxSet (k : ℕ) : MeasurableSet (boxSet k) :=
  (measurableSet_le (by fun_prop : Measurable fun z : Phase => |z.1|) measurable_const).inter
    (measurableSet_le (by fun_prop : Measurable fun z : Phase => |z.2 0|) measurable_const)

lemma measurable_Q_sh (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) (t a : ℝ) :
    Measurable (fun q : ℝ × Phase => ENNReal.ofReal |Q (sl (sh f (t + q.1) a) (q.2.1 + q.1 * q.2.2 0)) q.2.2|) := by
  have h1 := measurable_Q_line hf.sol.meas
  have h2 : Measurable (fun q : ℝ × Phase => (t + q.1, (a + (q.2.1 + q.1 * q.2.2 0), q.2.2))) := by fun_prop
  exact (continuous_abs.measurable.comp (h1.comp h2)).ennreal_ofReal

lemma measurable_pathQ (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) (t a : ℝ) : Measurable (pathQ f t a) := by
  have h1 := (measurable_Q_sh hf t a).comp (measurable_swap (α := Phase) (β := ℝ))
  exact h1.lintegral_prod_right' (ν := volume.restrict (Icc (0 : ℝ) 1))

lemma pathQ_box (hp : 6 < p) (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (k : ℕ) (t : ℝ), t₀ ≤ t → ∀ (a η : ℝ), 0 < η →
      (∫⁻ z in boxSet k, pathQ f t a z) ≤
        ENNReal.ofReal η * (C * ENNReal.ofReal (4 * k)) + ENNReal.ofReal (4 / η) * totalProd f t (t + 1) := by
  obtain ⟨C, hC, hQ⟩ := lintegral_abs_Q_le (p := p) (W := max W 1) hp (zero_le_one.trans (le_max_right _ _))
  refine ⟨C, hC, fun k t ht a η hη => ?_⟩
  have hswap : (∫⁻ z in boxSet k, pathQ f t a z) = ∫⁻ r in Icc (0 : ℝ) 1, ∫⁻ z in boxSet k,
      ENNReal.ofReal |Q (sl (sh f (t + r) a) (z.1 + r * z.2 0)) z.2| := by
    unfold pathQ
    exact lintegral_lintegral_swap
      (f := fun (z : Phase) (r : ℝ) => ENNReal.ofReal |Q (sl (sh f (t + r) a) (z.1 + r * z.2 0)) z.2|)
      ((measurable_Q_sh hf t a).comp measurable_swap).aemeasurable
  have hinner : ∀ r ∈ Icc (0 : ℝ) 1, (∫⁻ z in boxSet k, ENNReal.ofReal |Q (sl (sh f (t + r) a) (z.1 + r * z.2 0)) z.2|) ≤
      ENNReal.ofReal η * (C * ENNReal.ofReal (4 * k)) + ENNReal.ofReal (4 / η) * ∫⁻ x : ℝ, entProd (sl (sh f (t + r) a) x) := by
    intro r hr
    have htr : t₀ ≤ t + r := by linarith [hr.1]
    let S : Set Phase := Icc (-(2 * (k : ℝ))) (2 * k) ×ˢ univ
    have hS : MeasurableSet S := measurableSet_Icc.prod MeasurableSet.univ
    let G : Phase → ℝ≥0∞ := fun z => ENNReal.ofReal |Q (sl (sh f (t + r) a) z.1) z.2|
    have hG : Measurable G := by
      have h1 := measurable_Q_line hf.sol.meas
      have h2 : Measurable (fun z : Phase => (t + r, (a + z.1, z.2))) := by fun_prop
      exact (continuous_abs.measurable.comp (h1.comp h2)).ennreal_ofReal
    have hsub : boxSet k ⊆ (fun z : Phase => (z.1 + r * z.2 0, z.2)) ⁻¹' S := by
      intro z hz
      refine ⟨abs_le.mp ?_, mem_univ _⟩
      have h1 : |r * z.2 0| ≤ k := by
        rw [abs_mul, abs_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hr.2).trans hz.2
      calc |z.1 + r * z.2 0| ≤ |z.1| + |r * z.2 0| := abs_add_le _ _
        _ ≤ 2 * k := by linarith [hz.1]
    calc (∫⁻ z in boxSet k, ENNReal.ofReal |Q (sl (sh f (t + r) a) (z.1 + r * z.2 0)) z.2|)
        ≤ ∫⁻ z in (fun z : Phase => (z.1 + r * z.2 0, z.2)) ⁻¹' S, G (z.1 + r * z.2 0, z.2) := lintegral_mono_set hsub
      _ = ∫⁻ z in S, G z := (shift_mp r).setLIntegral_comp_preimage hS hG
      _ = ∫⁻ x in Icc (-(2 * (k : ℝ))) (2 * k), ∫⁻ v, G (x, v) := by
          rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hG.aemeasurable]
      _ ≤ ∫⁻ x in Icc (-(2 * (k : ℝ))) (2 * k), (ENNReal.ofReal η * C + ENNReal.ofReal (4 / η) * entProd (sl (sh f (t + r) a) x)) := by
          refine lintegral_mono_ae (ae_restrict_of_ae ?_)
          filter_upwards [velAdm_sh hf htr a] with x hx using hQ _ hx η hη
      _ = ENNReal.ofReal η * C * ENNReal.ofReal (4 * k) +
            ENNReal.ofReal (4 / η) * ∫⁻ x in Icc (-(2 * (k : ℝ))) (2 * k), entProd (sl (sh f (t + r) a) x) := by
          have hm : Measurable fun x => entProd (sl (sh f (t + r) a) x) :=
            (measurable_entProd hf.sol.meas).comp (by fun_prop : Measurable fun x : ℝ => (t + r, a + x))
          rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
            lintegral_const_mul _ hm]
          congr 3; ring
      _ ≤ _ := by
          rw [mul_assoc]
          gcongr
          exact Measure.restrict_le_self
  rw [hswap, totalProd_eq f t a]
  have hm2 : Measurable fun r => ∫⁻ x : ℝ, entProd (sl (sh f (t + r) a) x) := by
    have h1 : Measurable fun q : ℝ × ℝ => entProd (sl (sh f (t + q.1) a) q.2) :=
      (measurable_entProd hf.sol.meas).comp (by fun_prop : Measurable fun q : ℝ × ℝ => (t + q.1, a + q.2))
    exact h1.lintegral_prod_right'
  calc (∫⁻ r in Icc (0 : ℝ) 1, ∫⁻ z in boxSet k, ENNReal.ofReal |Q (sl (sh f (t + r) a) (z.1 + r * z.2 0)) z.2|)
      ≤ ∫⁻ r in Icc (0 : ℝ) 1, (ENNReal.ofReal η * (C * ENNReal.ofReal (4 * k)) +
          ENNReal.ofReal (4 / η) * ∫⁻ x : ℝ, entProd (sl (sh f (t + r) a) x)) :=
        setLIntegral_mono' measurableSet_Icc hinner
    _ = _ := by
        rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc,
          lintegral_const_mul _ hm2]
        simp

/-- Along a subsequence the gas is constant along the free paths in the limit. -/
lemma transport_limit (hp : 6 < p) (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) {t a : ℕ → ℝ} (ht₀ : ∀ n, t₀ ≤ t n)
    (ht : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z : Phase, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n => sh f (t (φ n) + s) (a (φ n)) (z.1 + s * z.2 0, z.2) - sh f (t (φ n)) (a (φ n)) z) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := pathQ_box hp hf
  have hprod := (hf.prod 1 one_pos).comp ht
  obtain ⟨φ, hφ, hae⟩ := exists_subseq_ae (μ := (volume : Measure Phase)) (B := boxSet) (F := fun n => pathQ f (t n) (a n))
    (fun i j hij z hz => ⟨hz.1.trans (by exact_mod_cast hij), hz.2.trans (by exact_mod_cast hij)⟩) measurableSet_boxSet
    (fun z => by
      obtain ⟨k, hk⟩ := exists_nat_ge (max |z.1| |z.2 0|)
      exact ⟨k, (le_max_left _ _).trans hk, (le_max_right _ _).trans hk⟩)
    (fun n => (measurable_pathQ hf _ _).aemeasurable)
    (fun k => tendsto_young (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top) (fun n η hη => hb k (t n) (ht₀ n) (a n) η hη) hprod)
  refine ⟨φ, hφ, ?_⟩
  have h1 : ∀ᵐ z : Phase, ∀ n, ∀ s ∈ Icc (0 : ℝ) 1,
      ENNReal.ofReal |sh f (t n + s) (a n) (z.1 + s * z.2 0, z.2) - sh f (t n) (a n) z| ≤ pathQ f (t n) (a n) z :=
    ae_all_iff.mpr fun n => transport_bound hf (ht₀ n) (a n)
  filter_upwards [hae, h1] with z h2 h3 s hs
  have h4 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le) (fun n => h3 (φ n) s hs)
  have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h4
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine h5.congr fun n => ?_
  simp [ENNReal.toReal_ofReal (abs_nonneg _)]

/-- Along a subsequence there are two times at which the entropy production tends to zero at almost every point. -/
lemma two_good_times (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) {t a : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, s₁ ≠ s₂ ∧
      (∀ᵐ x : ℝ, Tendsto (fun n => entProd (sl (sh f (t (φ n) + s₁) (a (φ n))) x)) atTop (𝓝 0)) ∧
      ∀ᵐ x : ℝ, Tendsto (fun n => entProd (sl (sh f (t (φ n) + s₂) (a (φ n))) x)) atTop (𝓝 0) := by
  have hprod := (hf.prod 1 one_pos).comp ht
  have hm1 : ∀ n, Measurable fun q : ℝ × ℝ => entProd (sl (sh f (t n + q.1) (a n)) q.2) := fun n =>
    (measurable_entProd hf.sol.meas).comp (by fun_prop : Measurable fun q : ℝ × ℝ => (t n + q.1, a n + q.2))
  have hm2 : ∀ n s, Measurable fun x : ℝ => entProd (sl (sh f (t n + s) (a n)) x) := fun n s =>
    (hm1 n).comp (measurable_const.prodMk measurable_id)
  obtain ⟨φ₁, hφ₁, h1⟩ := exists_subseq_ae (μ := volume.restrict (Icc (0 : ℝ) 1)) (B := fun _ => univ)
    (F := fun n s => ∫⁻ x : ℝ, entProd (sl (sh f (t n + s) (a n)) x)) monotone_const (fun _ => MeasurableSet.univ)
    (fun z => ⟨0, mem_univ _⟩) (fun n => (hm1 n).lintegral_prod_right'.aemeasurable)
    (fun _ => by
      refine hprod.congr fun n => ?_
      rw [Measure.restrict_univ]
      exact totalProd_eq f (t n) (a n))
  have hpt : ∀ u w : ℝ, 0 ≤ u → u < w → w ≤ 1 → ∃ s ∈ Icc u w,
      Tendsto (fun n => ∫⁻ x : ℝ, entProd (sl (sh f (t (φ₁ n) + s) (a (φ₁ n))) x)) atTop (𝓝 0) := by
    intro u w hu huw hw
    refine Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume) ?_ (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hu hw) h1)
    rw [Real.volume_Icc]
    simpa using huw
  obtain ⟨s₁, hs₁, g1⟩ := hpt 0 (1 / 3) le_rfl (by norm_num) (by norm_num)
  obtain ⟨s₂, hs₂, g2⟩ := hpt (2 / 3) 1 (by norm_num) (by norm_num) le_rfl
  obtain ⟨φ₂, hφ₂, h2⟩ := exists_subseq_ae (μ := (volume : Measure ℝ)) (B := fun _ => univ)
    (F := fun n x => entProd (sl (sh f (t (φ₁ n) + s₁) (a (φ₁ n))) x)) monotone_const (fun _ => MeasurableSet.univ)
    (fun z => ⟨0, mem_univ _⟩) (fun n => (hm2 _ _).aemeasurable) (fun _ => by simpa using g1)
  obtain ⟨φ₃, hφ₃, h3⟩ := exists_subseq_ae (μ := (volume : Measure ℝ)) (B := fun _ => univ)
    (F := fun n x => entProd (sl (sh f (t (φ₁ (φ₂ n)) + s₂) (a (φ₁ (φ₂ n)))) x)) monotone_const (fun _ => MeasurableSet.univ)
    (fun z => ⟨0, mem_univ _⟩) (fun n => (hm2 _ _).aemeasurable) (fun _ => by
      simp only [Measure.restrict_univ]
      exact g2.comp hφ₂.tendsto_atTop)
  refine ⟨fun n => φ₁ (φ₂ (φ₃ n)), hφ₁.comp (hφ₂.comp hφ₃), s₁, ⟨hs₁.1, by linarith [hs₁.2]⟩, s₂,
    ⟨by linarith [hs₂.1], hs₂.2⟩, by linarith [hs₁.2, hs₂.1] |> fun (h : s₁ < s₂) => h.ne, ?_, h3⟩
  exact h2.mono fun x hx => hx.comp hφ₃.tendsto_atTop

/-- The hypotheses of the rigidity lemma at the times `t_n + s`. -/
lemma timeSeq_sh (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) {Hb : ℝ≥0∞}
    (hHb : ∀ t ≥ t₀, (∫⁻ z : Phase, ENNReal.ofReal ((Real.sqrt (f t z) - Real.sqrt (refGas F y t z)) ^ 2)) ≤ Hb)
    {t a : ℕ → ℝ} (ht₀ : ∀ n, t₀ ≤ t n) {zi : Par} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hlim : ∀ z : Phase, Tendsto (fun n => refGas F y (t n + s) (a n + z.1, z.2)) atTop (𝓝 (mx zi z.2))) :
    TimeSeq p (max W 1) Hb zi (fun n => sh f (t n + s) (a n)) (fun n z => refGas F y (t n + s) (a n + z.1, z.2)) := by
  have hts : ∀ n, t₀ ≤ t n + s := fun n => by linarith [ht₀ n, hs.1]
  refine ⟨fun n => measurable_sh hf _ _, fun n z => hf.sol.nonneg _ (hts n) _, fun n => bound_sh hf (hts n) _,
    fun n => (measurable_refGas hf (hts n)).comp (trans_mp (a n)).measurable, hlim, fun n => ?_⟩
  refine le_trans (le_of_eq ?_) (hHb _ (hts n))
  have hm : Measurable fun z : Phase => ENNReal.ofReal ((Real.sqrt (f (t n + s) z) - Real.sqrt (refGas F y (t n + s) z)) ^ 2) :=
    (((hf.sol.meas.comp (measurable_const.prodMk measurable_id)).sqrt.sub (measurable_refGas hf (hts n)).sqrt).pow_const 2).ennreal_ofReal
  exact (trans_mp (a n)).lintegral_comp hm

/-- Along a subsequence the gas near `(t_n, a_n)` converges almost everywhere to the limit of the reference. -/
lemma gas_limit (H : CitedInputs) (hp : 6 < p) (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) {t a : ℕ → ℝ}
    (ht₀ : ∀ n, t₀ ≤ t n) (ht : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ zi : Par, (∀ z : Phase,
      Tendsto (fun n => refGas F y (t (φ n)) (a (φ n) + z.1, z.2)) atTop (𝓝 (mx zi z.2))) ∧
      ∀ᵐ z : Phase, Tendsto (fun n => sh f (t (φ n)) (a (φ n)) z) atTop (𝓝 (mx zi z.2)) := by
  obtain ⟨Hb, hHb, hent⟩ := ent_sqrt hf
  obtain ⟨φ₁, hφ₁, zi, hρi, hθi, hN⟩ := ref_limit (a := a) hp hf ht₀ ht
  have ht1 := ht.comp hφ₁.tendsto_atTop
  obtain ⟨φ₂, hφ₂, htr⟩ := transport_limit (a := fun n => a (φ₁ n)) hp hf (fun n => ht₀ (φ₁ n)) ht1
  have ht2 := ht1.comp hφ₂.tendsto_atTop
  obtain ⟨φ₃, hφ₃, s₁, hs₁, s₂, hs₂, hne, hD₁, hD₂⟩ := two_good_times (a := fun n => a (φ₁ (φ₂ n))) hf ht2
  let ψ : ℕ → ℕ := fun n => φ₁ (φ₂ (φ₃ n))
  have h23 : StrictMono (fun n => φ₂ (φ₃ n)) := hφ₂.comp hφ₃
  have hψ : StrictMono ψ := hφ₁.comp h23
  have hN' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : Phase,
      Tendsto (fun n => refGas F y (t (ψ n) + s) (a (ψ n) + z.1, z.2)) atTop (𝓝 (mx zi z.2)) :=
    fun s hs z => (hN s hs z).comp h23.tendsto_atTop
  have hA := timeSeq_sh (t := fun n => t (ψ n)) (a := fun n => a (ψ n)) hf hent (fun n => ht₀ _) hs₁ (hN' s₁ hs₁)
  have hB := timeSeq_sh (t := fun n => t (ψ n)) (a := fun n => a (ψ n)) hf hent (fun n => ht₀ _) hs₂ (hN' s₂ hs₂)
  have htr' : ∀ᵐ z : Phase, ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n => sh f (t (ψ n) + s) (a (ψ n)) (z.1 + s * z.2 0, z.2) - sh f (t (ψ n)) (a (ψ n)) z) atTop (𝓝 0) :=
    htr.mono fun z hz s hs => (hz s hs).comp hφ₃.tendsto_atTop
  have hAB : ∀ᵐ z : Phase, Tendsto (fun n => sh f (t (ψ n) + s₁) (a (ψ n)) z -
      sh f (t (ψ n) + s₂) (a (ψ n)) (z.1 + (s₂ - s₁) * z.2 0, z.2)) atTop (𝓝 0) := by
    filter_upwards [(shift_mp (-s₁)).quasiMeasurePreserving.ae htr'] with z hz
    have h1 := (hz s₁ hs₁).sub (hz s₂ hs₂)
    rw [sub_zero] at h1
    refine h1.congr fun n => ?_
    have x1 : z.1 + -s₁ * z.2 0 + s₁ * z.2 0 = z.1 := by ring
    have x2 : z.1 + -s₁ * z.2 0 + s₂ * z.2 0 = z.1 + (s₂ - s₁) * z.2 0 := by ring
    simp only [x1, x2]
    ring
  obtain ⟨φ₄, hφ₄, hlim⟩ := two_times H hp (le_max_right W 1) hHb hρi hθi hA hB hD₁ hD₂ (sub_ne_zero.mpr hne.symm) hAB
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨fun n => ψ (φ₄ n), hψ.comp hφ₄, zi, fun z => ?_, ?_⟩
  · have h1 := (hN' 0 hzero z).comp hφ₄.tendsto_atTop
    refine h1.congr fun n => ?_
    simp only [Function.comp, add_zero]
  · filter_upwards [(shift_mp s₁).quasiMeasurePreserving.ae hlim, htr'] with z h1 h2
    have h3 := h1.sub ((h2 s₁ hs₁).comp hφ₄.tendsto_atTop)
    rw [sub_zero] at h3
    refine h3.congr fun n => ?_
    simp only [Function.comp]
    ring

/-- The integral in the theorem tends to zero along a subsequence. -/
lemma mean_limit (H : CitedInputs) (hp : 6 < p) (hf : TracksWave c m B K p W H₂ t₀ L R F y f f₀) (Λ : ℝ) {t a : ℕ → ℝ}
    (ht₀ : ∀ n, t₀ ≤ t n) (ht : Tendsto t atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun n => ∫⁻ z in Icc (a (φ n) - Λ) (a (φ n) + Λ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang z.2 ^ 2 * |f (t (φ n)) z - refGas F y (t (φ n)) z|)) atTop (𝓝 0) := by
  obtain ⟨φ, hφ, zi, hN, hA⟩ := gas_limit (a := a) H hp hf ht₀ ht
  obtain ⟨G₀, hG₀, hG⟩ := refGas_le hf
  refine ⟨φ, hφ, ?_⟩
  have hma : Measurable (ang : Vec3 → ℝ) := by unfold ang angR; fun_prop
  have hW : 0 ≤ max W 1 := zero_le_one.trans (le_max_right _ _)
  have hms : ∀ n, Measurable fun z : Phase => ENNReal.ofReal (ang z.2 ^ 2 * |f (t n) z - refGas F y (t n) z|) := fun n =>
    (((hma.comp measurable_snd).pow_const 2).mul (continuous_abs.measurable.comp
      ((hf.sol.meas.comp (measurable_const.prodMk measurable_id)).sub (measurable_refGas hf (ht₀ n))))).ennreal_ofReal
  have hshift : ∀ n, (∫⁻ z in Icc (a n - Λ) (a n + Λ) ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang z.2 ^ 2 * |f (t n) z - refGas F y (t n) z|)) =
      ∫⁻ z in Icc (-Λ) Λ ×ˢ (univ : Set Vec3),
        ENNReal.ofReal (ang z.2 ^ 2 * |sh f (t n) (a n) z - refGas F y (t n) (a n + z.1, z.2)|) := by
    intro n
    rw [← (trans_mp (a n)).setLIntegral_comp_preimage (measurableSet_Icc.prod MeasurableSet.univ) (hms n)]
    have hset : (fun z : Phase => (a n + z.1, z.2)) ⁻¹' (Icc (a n - Λ) (a n + Λ) ×ˢ (univ : Set Vec3)) =
        Icc (-Λ) Λ ×ˢ (univ : Set Vec3) := by
      ext z
      simp only [mem_preimage, mem_prod, mem_Icc, mem_univ, and_true]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    rw [hset]
    rfl
  simp_rw [hshift]
  let g : Vec3 → ℝ := fun v => max W 1 * ang v ^ (-(p - 2)) + ang v ^ 2 * G₀ v
  have hg : Integrable g := ((integrable_ang_rpow_neg (by linarith)).const_mul _).add hG₀
  have hlim : Tendsto (fun n => ∫⁻ z in Icc (-Λ) Λ ×ˢ (univ : Set Vec3),
      ENNReal.ofReal (ang z.2 ^ 2 * |sh f (t (φ n)) (a (φ n)) z - refGas F y (t (φ n)) (a (φ n) + z.1, z.2)|)) atTop
      (𝓝 (∫⁻ _z in Icc (-Λ) Λ ×ˢ (univ : Set Vec3), 0)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun z : Phase => ENNReal.ofReal (g z.2)) (fun n => ?_) (fun n => ?_) ?_ ?_
    · exact (hms (φ n)).comp (trans_mp (a (φ n))).measurable
    · refine ae_restrict_of_ae ?_
      filter_upwards [bound_sh hf (ht₀ (φ n)) (a (φ n))] with z hz
      apply ENNReal.ofReal_le_ofReal
      have h0 : 0 ≤ sh f (t (φ n)) (a (φ n)) z := hf.sol.nonneg _ (ht₀ _) _
      obtain ⟨k1, k2⟩ := hG _ (ht₀ (φ n)) (a (φ n) + z.1, z.2)
      have h1 : sh f (t (φ n)) (a (φ n)) z ≤ max W 1 * ang z.2 ^ (-p) := by
        have h2 : 0 < ang z.2 ^ p := Real.rpow_pos_of_pos (ang_pos _) _
        rw [Real.rpow_neg (ang_pos _).le, ← div_eq_mul_inv, le_div_iff₀ h2]
        linarith
      have h3 := ang_sq_mul_le (g := fun _ => sh f (t (φ n)) (a (φ n)) z) h1
      have h4 : |sh f (t (φ n)) (a (φ n)) z - refGas F y (t (φ n)) (a (φ n) + z.1, z.2)| ≤
          sh f (t (φ n)) (a (φ n)) z + G₀ z.2 := by
        rw [abs_le]
        constructor <;> linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (ang z.2))
      simp only [g]
      linarith
    · have hgm : AEMeasurable (fun z : Phase => ENNReal.ofReal (g z.2)) ((volume.restrict (Icc (-Λ) Λ)).prod volume) :=
        hg.aestronglyMeasurable.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hgm]
      simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.mul_ne_top hg.lintegral_lt_top.ne ENNReal.ofReal_ne_top
    · refine ae_restrict_of_ae ?_
      filter_upwards [hA] with z hz
      have h1 := (((hz.sub (hN z)).abs).const_mul (ang z.2 ^ 2))
      rw [sub_self, abs_zero, mul_zero] at h1
      have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
      rw [ENNReal.ofReal_zero] at h2
      exact h2
  simpa using hlim

end

end GasFollowsEuler.MeansAux
