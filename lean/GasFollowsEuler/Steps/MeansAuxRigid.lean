-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.MeansAuxVel

@[expose] public section

/-!
# Auxiliary lemmas for Proposition 4.5: rigidity

Two sequences `A n` and `B n` of states of the gas at two different times, for which the entropy production and the error in the
free transport from the one to the other tend to zero, and whose entropy relative to a reference that converges to a Maxwellian
is bounded on the whole line. Then along a subsequence both converge to this Maxwellian almost everywhere. The parameters of the
local Maxwellians at `(x, v₁)` and `(x + T v₁, v₁)` are compared, with `v₁ → ∞` along points where the entropy is small.
-/

namespace GasFollowsEuler.MeansAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The function of the velocity at the point `x`. -/
def sl (g : Phase → ℝ) (x : ℝ) : Vec3 → ℝ := fun v => g (x, v)

/-- The local Maxwellian as a function of `(x, v)`. -/
noncomputable def lm (g : Phase → ℝ) (z : Phase) : ℝ := mx (par (sl g z.1)) z.2

/-- What is known at one time: the bound for the norm and the entropy relative to a converging reference `N`. -/
structure TimeSeq (p W : ℝ) (Hb : ℝ≥0∞) (zi : Par) (A N : ℕ → Phase → ℝ) : Prop where
  meas : ∀ n, Measurable (A n)
  nonneg : ∀ n z, 0 ≤ A n z
  bound : ∀ n, ∀ᵐ z : Phase, ang z.2 ^ p * A n z ≤ W
  Nmeas : ∀ n, Measurable (N n)
  Nlim : ∀ z : Phase, Tendsto (fun n => N n z) atTop (𝓝 (mx zi z.2))
  ent : ∀ n, (∫⁻ z : Phase, ENNReal.ofReal ((Real.sqrt (A n z) - Real.sqrt (N n z)) ^ 2)) ≤ Hb

section

variable {p W C : ℝ} {Hb : ℝ≥0∞} {zi : Par} {A B N N' : ℕ → Phase → ℝ}

lemma TimeSeq.comp (h : TimeSeq p W Hb zi A N) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    TimeSeq p W Hb zi (fun n => A (φ n)) (fun n => N (φ n)) :=
  ⟨fun n => h.meas _, fun n => h.nonneg _, fun n => h.bound _, fun n => h.Nmeas _,
    fun z => (h.Nlim z).comp hφ.tendsto_atTop, fun n => h.ent _⟩

lemma ae_ae_phase {P : Phase → Prop} (h : ∀ᵐ z : Phase, P z) : ∀ᵐ x : ℝ, ∀ᵐ v : Vec3, P (x, v) := by
  rw [Measure.volume_eq_prod] at h
  exact Measure.ae_ae_of_ae_prod h

lemma ae_slice {P : Vec3 → Prop} (h : ∀ᵐ v : Vec3, P v) :
    ∀ᵐ α : ℝ, ∀ᵐ q : ℝ × ℝ, P (vec3EquivProd.symm (α, q)) := by
  have h1 : ∀ᵐ r : ℝ × (ℝ × ℝ), P (vec3EquivProd.symm r) :=
    (vec3EquivProd_mp.symm vec3EquivProd).quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at h1
  exact Measure.ae_ae_of_ae_prod h1

lemma ae_affine {P : ℝ → Prop} (h : ∀ᵐ y : ℝ, P y) {T : ℝ} (hT : T ≠ 0) (x : ℝ) : ∀ᵐ α : ℝ, P (x + T * α) := by
  have h1 : ∀ᵐ y : ℝ, P (x + y) := (measurePreserving_add_left volume x).quasiMeasurePreserving.ae h
  have h2 : QuasiMeasurePreserving (fun α : ℝ => T * α) volume volume := by
    refine ⟨(measurable_const_mul T).aemeasurable, ?_⟩
    rw [Real.map_volume_mul_left hT]
    exact Measure.smul_absolutelyContinuous
  exact h2.ae h1

/-- Free transport preserves the measure. -/
lemma shift_mp (T : ℝ) : MeasurePreserving (fun z : Phase => (z.1 + T * z.2 0, z.2)) volume volume := by
  have hmeas : Measurable (fun z : Phase => (z.1 + T * z.2 0, z.2)) := by fun_prop
  refine ⟨hmeas, ?_⟩
  ext S hS
  rw [Measure.map_apply hmeas hS, Measure.volume_eq_prod, Measure.prod_apply_symm (hmeas hS), Measure.prod_apply_symm hS]
  congr 1; ext v
  have hpre : (fun x : ℝ => (x, v)) ⁻¹' ((fun z : Phase => (z.1 + T * z.2 0, z.2)) ⁻¹' S) =
      (fun x : ℝ => x + T * v 0) ⁻¹' ((fun x : ℝ => (x, v)) ⁻¹' S) := by
    ext x; rfl
  rw [hpre]
  exact (measurePreserving_add_right (volume : Measure ℝ) (T * v 0)).measure_preimage
    ((hS.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

lemma TimeSeq.velAdm (h : TimeSeq p W Hb zi A N) : ∀ᵐ x : ℝ, ∀ n, VelAdm p W (sl (A n) x) := by
  rw [ae_all_iff]
  intro n
  filter_upwards [ae_ae_phase (h.bound n)] with x hx
  exact velAdm_of_ae ((h.meas n).comp (measurable_const.prodMk measurable_id)) (fun v => h.nonneg n _) hx

lemma measurable_par {g : Phase → ℝ} (hg : Measurable g) : Measurable (fun x => par (sl g x)) := by
  have h1 : Measurable (fun x : ℝ => dens (sl g x)) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure Vec3))).measurable
  have h2 : Measurable (fun x : ℝ => meanV (sl g x)) := by
    have h3 : StronglyMeasurable (fun z : ℝ × Vec3 => g z • z.2) := (hg.smul measurable_snd).stronglyMeasurable
    exact h1.inv.smul (h3.integral_prod_right' (ν := (volume : Measure Vec3))).measurable
  have h4 : Measurable (fun x : ℝ => tempV (sl g x)) := by
    have h5 : StronglyMeasurable (fun z : ℝ × Vec3 => ‖z.2 - meanV (sl g z.1)‖ ^ 2 * g z) :=
      (((measurable_snd.sub (h2.comp measurable_fst)).norm.pow_const 2).mul hg).stronglyMeasurable
    exact (h1.const_mul 3).inv.mul (h5.integral_prod_right' (ν := (volume : Measure Vec3))).measurable
  exact h1.prodMk (h2.prodMk h4)

lemma measurable_mx : Measurable (fun q : Par × Vec3 => mx q.1 q.2) := by
  unfold mx maxwellian; fun_prop

lemma measurable_lm {g : Phase → ℝ} (hg : Measurable g) : Measurable (lm g) :=
  measurable_mx.comp (((measurable_par hg).comp measurable_fst).prodMk measurable_snd)

lemma tendsto_of_sq {d : ℕ → ℝ} (h : Tendsto (fun n => ENNReal.ofReal (d n ^ 2)) atTop (𝓝 0)) : Tendsto d atTop (𝓝 0) := by
  have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  have h2 : Tendsto (fun n => d n ^ 2) atTop (𝓝 0) := by
    refine h1.congr fun n => ?_
    simp [ENNReal.toReal_ofReal (sq_nonneg (d n))]
  have h3 := h2.sqrt
  simp only [Real.sqrt_zero, Real.sqrt_sq_eq_abs] at h3
  exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h3

/-- Where the entropy production tends to zero, the gas is close to its local Maxwellian. -/
lemma close_lm (H : CitedInputs) (hp : 6 < p) (hW : 1 ≤ W) (hA : TimeSeq p W Hb zi A N)
    (hD : ∀ᵐ x : ℝ, Tendsto (fun n => entProd (sl (A n) x)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ z : Phase, Tendsto (fun n => Real.sqrt (A (φ n) z) - Real.sqrt (lm (A (φ n)) z)) atTop (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := adm_par hp hW
  let Bk : ℕ → Set Phase := fun k => Icc (-(k : ℝ)) k ×ˢ univ
  let F : ℕ → Phase → ℝ≥0∞ := fun n z => ENNReal.ofReal ((Real.sqrt (A n z) - Real.sqrt (lm (A n) z)) ^ 2)
  have hFm : ∀ n, Measurable (F n) := fun n =>
    (((hA.meas n).sqrt.sub (measurable_lm (hA.meas n)).sqrt).pow_const 2).ennreal_ofReal
  have hlim : ∀ k, Tendsto (fun n => ∫⁻ z in Bk k, F n z) atTop (𝓝 0) := by
    intro k
    have h1 : ∀ n, (∫⁻ z in Bk k, F n z) = ∫⁻ x in Icc (-(k : ℝ)) k, hell (sl (A n) x) := by
      intro n
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ (hFm n).aemeasurable]
      rfl
    simp_rw [h1]
    have h2 : Tendsto (fun n => ∫⁻ x in Icc (-(k : ℝ)) k, hell (sl (A n) x)) atTop
        (𝓝 (∫⁻ _x in Icc (-(k : ℝ)) k, 0)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => 2 * ENNReal.ofReal C) (fun n => ?_) (fun n => ?_) ?_ ?_
      · exact (hFm n).lintegral_prod_right'
      · refine ae_restrict_of_ae ?_
        filter_upwards [hA.velAdm] with x hx
        refine (hell_le hp hW (hx n)).trans ?_
        gcongr
        exact (hC _ (hx n)).ρC
      · rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Icc]
        exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
      · refine ae_restrict_of_ae ?_
        filter_upwards [hA.velAdm, hD] with x hx hDx
        exact hell_tendsto H hp hW hx hDx
    simpa using h2
  obtain ⟨φ, hφ, hae⟩ := exists_subseq_ae (μ := (volume : Measure Phase)) (B := Bk) (F := F)
    (fun i j hij => prod_mono (Icc_subset_Icc (neg_le_neg (by exact_mod_cast hij)) (by exact_mod_cast hij)) subset_rfl)
    (fun k => measurableSet_Icc.prod MeasurableSet.univ)
    (fun z => by
      obtain ⟨k, hk⟩ := exists_nat_ge |z.1|
      exact ⟨k, ⟨abs_le.mp hk, mem_univ _⟩⟩)
    (fun n => (hFm n).aemeasurable) hlim
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hae] with z hz using tendsto_of_sq hz

/-- At a generic point far away the entropy is small, and there the parameters converge along a subsequence. -/
lemma far_point (hC : ∀ g, VelAdm p W g → Adm C (par g)) (hHb : Hb ≠ ⊤) (hρi : 0 < zi.1) (hθi : 0 < zi.2.2)
    (hB : TimeSeq p W Hb zi B N')
    (cB : ∀ᵐ z : Phase, Tendsto (fun n => Real.sqrt (B n z) - Real.sqrt (lm (B n) z)) atTop (𝓝 0))
    {T : ℝ} (hT : T ≠ 0) (x : ℝ) {P : ℝ → Prop} (hP : ∀ᵐ x', P x') {R : ℝ → Prop} (hR : ∀ᵐ α, R α) {Θ : ℕ → ℕ}
    (hΘ : StrictMono Θ) {ε : ℝ≥0∞} (hε : 0 < ε) (hερ : ε < ENNReal.ofReal zi.1) (K : ℝ) :
    ∃ α, K < α ∧ R α ∧ P (x + T * α) ∧ ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ z' : Par, 0 < z'.1 ∧ 0 < z'.2.2 ∧ Adm C z' ∧
      Tendsto (fun n => par (sl (B (Θ (χ n))) (x + T * α))) atTop (𝓝 z') ∧
      (∫⁻ v, ENNReal.ofReal ((Real.sqrt (mx z' v) - Real.sqrt (mx zi v)) ^ 2)) ≤ ε := by
  let e : ℕ → ℝ → ℝ≥0∞ := fun n x' =>
    ∫⁻ v, ENNReal.ofReal ((Real.sqrt (B (Θ n) (x', v)) - Real.sqrt (N' (Θ n) (x', v))) ^ 2)
  have hm2 : ∀ n, Measurable fun z : Phase => ENNReal.ofReal ((Real.sqrt (B (Θ n) z) - Real.sqrt (N' (Θ n) z)) ^ 2) :=
    fun n => (((hB.meas _).sqrt.sub (hB.Nmeas _).sqrt).pow_const 2).ennreal_ofReal
  have hem : ∀ n, Measurable (e n) := fun n => (hm2 n).lintegral_prod_right'
  have hE : (∫⁻ x', liminf (fun n => e n x') atTop) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hHb ((lintegral_liminf_le hem).trans ?_)
    have h1 : ∀ n, (∫⁻ x', e n x') ≤ Hb := fun n => by
      refine le_trans (le_of_eq ?_) (hB.ent (Θ n))
      rw [Measure.volume_eq_prod, lintegral_prod _ (hm2 n).aemeasurable]
    refine (liminf_le_liminf (Eventually.of_forall h1)).trans ?_
    simp
  have hgen : ∀ᵐ α : ℝ, R α ∧ P (x + T * α) ∧ (∀ n, VelAdm p W (sl (B n) (x + T * α))) ∧
      ∀ᵐ v : Vec3, Tendsto (fun n => Real.sqrt (B n (x + T * α, v)) - Real.sqrt (lm (B n) (x + T * α, v))) atTop (𝓝 0) := by
    filter_upwards [hR, ae_affine hP hT x, ae_affine hB.velAdm hT x, ae_affine (ae_ae_phase cB) hT x] with α h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨α, hKα, ⟨hRα, hPα, hV, hcl⟩, hEα⟩ := pick (Measurable.liminf hem) hE hT x hgen hε K
  refine ⟨α, hKα, hRα, hPα, ?_⟩
  set x' := x + T * α
  obtain ⟨χ₁, hχ₁, hsm⟩ := extraction_of_frequently_atTop (frequently_lt_of_liminf_lt (by isBoundedDefault) hEα)
  obtain ⟨χ₂, hχ₂, hcase⟩ := par_compact (fun n => hC _ (hV (Θ (χ₁ n))))
  have hχ : StrictMono (fun n => χ₁ (χ₂ n)) := hχ₁.comp hχ₂
  have hΘχ : StrictMono (fun n => Θ (χ₁ (χ₂ n))) := hΘ.comp hχ
  -- Fatou's lemma for any limit of the local Maxwellians
  have hfat : ∀ G : Vec3 → ℝ,
      (∀ᵐ v, Tendsto (fun n => Real.sqrt (mx (par (sl (B (Θ (χ₁ (χ₂ n)))) x')) v)) atTop (𝓝 (Real.sqrt (G v)))) →
      (∫⁻ v, ENNReal.ofReal ((Real.sqrt (G v) - Real.sqrt (mx zi v)) ^ 2)) ≤ ε := by
    intro G hG
    refine fatou_sq (g := fun n => sl (B (Θ (χ₁ (χ₂ n)))) x') (N := fun n => sl (N' (Θ (χ₁ (χ₂ n)))) x')
      (fun n => (hB.meas _).comp (measurable_const.prodMk measurable_id))
      (fun n => (hB.Nmeas _).comp (measurable_const.prodMk measurable_id)) ?_ ?_ ?_
    · filter_upwards [hcl, hG] with v h1 h2
      have h3 := (h1.comp hΘχ.tendsto_atTop).add h2
      rw [zero_add] at h3
      refine h3.congr fun n => ?_
      simp [lm, sl]
    · exact Eventually.of_forall fun v =>
        (Real.continuous_sqrt.tendsto _).comp ((hB.Nlim (x', v)).comp hΘχ.tendsto_atTop)
    · exact Eventually.frequently (Eventually.of_forall fun n => (hsm (χ₂ n)).le)
  refine ⟨fun n => χ₁ (χ₂ n), hχ, ?_⟩
  rcases hcase with ⟨U₀, hU⟩ | ⟨z', h1, h2, h3, h4⟩
  · exfalso
    have h5 := hfat (fun _ => 0) (by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := (volume : Measure Vec3)) U₀)] with v hv
      exact (Real.continuous_sqrt.tendsto _).comp (hU v hv))
    have h6 : (∫⁻ v, ENNReal.ofReal (mx zi v)) ≤ ε := by
      refine le_trans (le_of_eq (lintegral_congr fun v => ?_)) h5
      congr 1
      rw [Real.sqrt_zero, zero_sub, neg_sq, Real.sq_sqrt (mx_pos hρi hθi v).le]
    rw [lintegral_mx hρi.le hθi] at h6
    exact absurd h6 (not_le.mpr hερ)
  · exact ⟨z', h1, h2, h3, h4, hfat (mx z') (Eventually.of_forall fun v =>
      (Real.continuous_sqrt.tendsto _).comp (tendsto_mx h4 h2 v))⟩

/-- The conclusion of `link`: the parameters `z` are linked with ones that are close to those of the limit, at a point that has the
property `P` and is reached with a large velocity `α`. -/
def Linked (C : ℝ) (zi : Par) (B : ℕ → Phase → ℝ) (P : ℝ → Prop) (z : Par) : Prop :=
  ∀ k : ℕ, ∃ α : ℝ, (k : ℝ) < α ∧ ∃ x', P x' ∧ ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∃ z' : Par, 0 < z'.1 ∧ 0 < z'.2.2 ∧ Adm C z' ∧
    Tendsto (fun n => par (sl (B (χ n)) x')) atTop (𝓝 z') ∧
    (∫⁻ v, ENNReal.ofReal ((Real.sqrt (mx z' v) - Real.sqrt (mx zi v)) ^ 2)) ≤ 1 / ((k : ℝ≥0∞) + 1) ∧
    z.2.2 = z'.2.2 ∧ z.2.1 1 = z'.2.1 1 ∧ z.2.1 2 = z'.2.1 2 ∧
    2 * z.2.2 * (Real.log z.1 - Real.log z'.1) = (α - z.2.1 0) ^ 2 - (α - z'.2.1 0) ^ 2

/-- The parameters at almost every point converge along a subsequence, and the limit is linked with points far away. -/
lemma link (hC : ∀ g, VelAdm p W g → Adm C (par g)) (hHb : Hb ≠ ⊤) (hρi : 0 < zi.1) (hθi : 0 < zi.2.2)
    (hA : TimeSeq p W Hb zi A N) (hB : TimeSeq p W Hb zi B N')
    (cB : ∀ᵐ z : Phase, Tendsto (fun n => Real.sqrt (B n z) - Real.sqrt (lm (B n) z)) atTop (𝓝 0))
    {T : ℝ} (hT : T ≠ 0)
    (hrel : ∀ᵐ z : Phase, Tendsto (fun n => Real.sqrt (lm (A n) z) - Real.sqrt (lm (B n) (z.1 + T * z.2 0, z.2))) atTop (𝓝 0))
    {P : ℝ → Prop} (hP : ∀ᵐ x', P x') :
    ∀ᵐ x : ℝ, ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ z : Par, 0 < z.1 ∧ 0 < z.2.2 ∧
      Tendsto (fun n => par (sl (A (φ (ψ n))) x)) atTop (𝓝 z) ∧ Linked C zi B P z := by
  filter_upwards [hA.velAdm, ae_ae_phase hrel] with x hx hrx φ hφ
  have hR := ae_slice hrx
  obtain ⟨ψ, hψ, hcase⟩ := par_compact (fun n => hC _ (hx (φ n)))
  have hΘ : StrictMono (fun n => φ (ψ n)) := hφ.comp hψ
  have hfar := fun (ε : ℝ≥0∞) (h1 : 0 < ε) (h2 : ε < ENNReal.ofReal zi.1) (K : ℝ) =>
    far_point hC hHb hρi hθi hB cB hT x hP hR hΘ h1 h2 K
  have hzi : (0 : ℝ≥0∞) < ENNReal.ofReal zi.1 := by simpa using hρi
  have hhalf : ENNReal.ofReal zi.1 / 2 < ENNReal.ofReal zi.1 := ENNReal.half_lt_self hzi.ne' ENNReal.ofReal_ne_top
  refine ⟨ψ, hψ, ?_⟩
  rcases hcase with ⟨U₀, hU⟩ | ⟨z, h1, h2, h3, h4⟩
  · exfalso
    obtain ⟨α, hα, hRα, -, χ, hχ, z', k1, k2, -, k4, -⟩ := hfar _ (ENNReal.half_pos hzi.ne') hhalf (U₀ 0)
    obtain ⟨q, hq⟩ := hRα.exists
    set v := vec3EquivProd.symm (α, q)
    have hv0 : v 0 = α := (vec3EquivProd_symm_apply (α, q)).1
    have hne : v ≠ U₀ := fun h => by rw [h] at hv0; linarith
    have e1 : Tendsto (fun n => Real.sqrt (lm (A (φ (ψ (χ n)))) (x, v))) atTop (𝓝 0) := by
      have := ((Real.continuous_sqrt.tendsto _).comp (hU v hne)).comp hχ.tendsto_atTop
      rw [Real.sqrt_zero] at this
      exact this
    have e2 : Tendsto (fun n => Real.sqrt (lm (B (φ (ψ (χ n)))) (x + T * v 0, v))) atTop (𝓝 (Real.sqrt (mx z' v))) := by
      rw [hv0]
      exact (Real.continuous_sqrt.tendsto _).comp (tendsto_mx k4 k2 v)
    have e3 := tendsto_nhds_unique (hq.comp (hΘ.comp hχ).tendsto_atTop) (e1.sub e2)
    have e4 : 0 < Real.sqrt (mx z' v) := Real.sqrt_pos.mpr (mx_pos k1 k2 v)
    linarith
  · refine ⟨z, h1, h2, h4, fun k => ?_⟩
    have hε : 0 < min (ENNReal.ofReal zi.1 / 2) (1 / ((k : ℝ≥0∞) + 1)) := by
      refine lt_min (ENNReal.half_pos hzi.ne') ?_
      exact ENNReal.div_pos one_ne_zero (by simp)
    obtain ⟨α, hα, hRα, hPα, χ, hχ, z', k1, k2, k3, k4, k5⟩ := hfar _ hε ((min_le_left _ _).trans_lt hhalf) k
    refine ⟨α, hα, _, hPα, fun n => φ (ψ (χ n)), hΘ.comp hχ, z', k1, k2, k3, k4, k5.trans (min_le_right _ _), ?_⟩
    refine slice_eq h1 h2 k1 k2 (α := α) ?_
    filter_upwards [hRα] with q hq
    set v := vec3EquivProd.symm (α, q)
    have hv0 : v 0 = α := (vec3EquivProd_symm_apply (α, q)).1
    have e1 : Tendsto (fun n => Real.sqrt (lm (A (φ (ψ (χ n)))) (x, v))) atTop (𝓝 (Real.sqrt (mx z v))) :=
      ((Real.continuous_sqrt.tendsto _).comp (tendsto_mx h4 h2 v)).comp hχ.tendsto_atTop
    have e2 : Tendsto (fun n => Real.sqrt (lm (B (φ (ψ (χ n)))) (x + T * v 0, v))) atTop (𝓝 (Real.sqrt (mx z' v))) := by
      rw [hv0]
      exact (Real.continuous_sqrt.tendsto _).comp (tendsto_mx k4 k2 v)
    have e3 := tendsto_nhds_unique (hq.comp (hΘ.comp hχ).tendsto_atTop) (e1.sub e2)
    exact (Real.sqrt_inj (mx_pos h1 h2 v).le (mx_pos k1 k2 v).le).mp (by linarith)

/-- Mean velocity and temperature of linked parameters are the ones of the limit. -/
lemma linked_snd (hρi : 0 < zi.1) (hθi : 0 < zi.2.2) {P : ℝ → Prop} {z : Par} (h : Linked C zi B P z) : z.2 = zi.2 := by
  choose α hα x' _ χ _ z' h1 h2 h3 _ h5 h6 h7 h8 h9 using h
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    simp
  obtain ⟨κ, hκ, hlim⟩ := par_tendsto h3 hρi hθi hε h5
  have lU : Tendsto (fun n => (z' (κ n)).2.1) atTop (𝓝 zi.2.1) := (continuous_snd.fst.tendsto _).comp hlim
  have lU' : ∀ i : Fin 3, Tendsto (fun n => (z' (κ n)).2.1 i) atTop (𝓝 (zi.2.1 i)) := fun i =>
    ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).tendsto _).comp lU
  have lθ : Tendsto (fun n => (z' (κ n)).2.2) atTop (𝓝 zi.2.2) := (continuous_snd.snd.tendsto _).comp hlim
  have lρ : Tendsto (fun n => (z' (κ n)).1) atTop (𝓝 zi.1) := (continuous_fst.tendsto _).comp hlim
  have g6 : z.2.2 = zi.2.2 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n => h6 (κ n)) lθ
  have g7 : z.2.1 1 = zi.2.1 1 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n => h7 (κ n)) (lU' 1)
  have g8 : z.2.1 2 = zi.2.1 2 := tendsto_nhds_unique (tendsto_const_nhds.congr fun n => h8 (κ n)) (lU' 2)
  have g0 : z.2.1 0 = zi.2.1 0 := by
    have hα' : Tendsto (fun n => α (κ n)) atTop atTop :=
      tendsto_atTop_mono (fun n => (hα (κ n)).le) (tendsto_natCast_atTop_atTop.comp hκ.tendsto_atTop)
    have hy : Tendsto (fun n => 2 * α (κ n) + (-(z.2.1 0) + -((z' (κ n)).2.1 0))) atTop atTop :=
      (hα'.const_mul_atTop two_pos).atTop_add ((tendsto_const_nhds).add (lU' 0).neg)
    have hc : Tendsto (fun n => 2 * z.2.2 * (Real.log z.1 - Real.log (z' (κ n)).1)) atTop
        (𝓝 (2 * z.2.2 * (Real.log z.1 - Real.log zi.1))) :=
      ((tendsto_const_nhds.sub ((Real.continuousAt_log hρi.ne').tendsto.comp lρ))).const_mul _
    have hq := hc.div_atTop hy
    have hd : Tendsto (fun n => (z' (κ n)).2.1 0 - z.2.1 0) atTop (𝓝 0) := by
      refine hq.congr' ?_
      filter_upwards [hy.eventually_gt_atTop 0] with n hn
      rw [div_eq_iff hn.ne', h9]
      ring
    have hd2 := (lU' 0).sub_const (z.2.1 0)
    linarith [tendsto_nhds_unique hd hd2]
  refine Prod.ext ?_ g6
  ext i
  fin_cases i
  · exact g0
  · exact g7
  · exact g8

/-- If the mean velocity at the linked points is also the one of the limit, the density is. -/
lemma linked_fst (hρi : 0 < zi.1) (hθi : 0 < zi.2.2) {z : Par} (hz : 0 < z.1) (hz2 : z.2 = zi.2)
    (h : Linked C zi B (fun x' => ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w : Par,
      Tendsto (fun n => par (sl (B (φ (ψ n))) x')) atTop (𝓝 w) ∧ w.2 = zi.2) z) : z = zi := by
  choose α _ x' hP χ hχ z' h1 h2 h3 h4 h5 _ _ _ h9 using h
  have hε : Tendsto (fun k : ℕ => 1 / ((k : ℝ≥0∞) + 1)) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_inv_nat_nhds_zero).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun k => ?_
    simp
  obtain ⟨κ, hκ, hlim⟩ := par_tendsto h3 hρi hθi hε h5
  have hz' : ∀ k, (z' k).2 = zi.2 := by
    intro k
    obtain ⟨ψ, hψ, w, hw, hw2⟩ := hP k (χ k) (hχ k)
    rw [tendsto_nhds_unique ((h4 k).comp hψ.tendsto_atTop) hw, hw2]
  have hρ : ∀ k, z.1 = (z' k).1 := by
    intro k
    have h10 := h9 k
    rw [hz' k, hz2, sub_self] at h10
    have h11 : (2 * zi.2.2) ≠ 0 := by positivity
    exact Real.log_injOn_pos hz (h1 k) (sub_eq_zero.mp ((mul_eq_zero.mp h10).resolve_left h11))
  have lρ : Tendsto (fun n => (z' (κ n)).1) atTop (𝓝 zi.1) := (continuous_fst.tendsto _).comp hlim
  exact Prod.ext (tendsto_nhds_unique (tendsto_const_nhds.congr fun n => hρ (κ n)) lρ) hz2

lemma tendsto_sqrt_sub {a b : ℕ → ℝ} (h : Tendsto (fun n => a n - b n) atTop (𝓝 0)) (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n) :
    Tendsto (fun n => Real.sqrt (a n) - Real.sqrt (b n)) atTop (𝓝 0) := by
  have h1 := h.abs.sqrt
  rw [abs_zero, Real.sqrt_zero] at h1
  refine squeeze_zero_norm (fun n => ?_) h1
  rw [Real.norm_eq_abs]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq_abs]
  rcases le_total (b n) (a n) with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have := Real.sqrt_le_sqrt hle
    nlinarith [Real.sq_sqrt (ha n), Real.sq_sqrt (hb n), Real.sqrt_nonneg (b n)]
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    have := Real.sqrt_le_sqrt hle
    nlinarith [Real.sq_sqrt (ha n), Real.sq_sqrt (hb n), Real.sqrt_nonneg (a n)]

/-- **Rigidity:** two times are enough. -/
theorem two_times (H : CitedInputs) (hp : 6 < p) (hW : 1 ≤ W) (hHb : Hb ≠ ⊤) (hρi : 0 < zi.1) (hθi : 0 < zi.2.2)
    (hA : TimeSeq p W Hb zi A N) (hB : TimeSeq p W Hb zi B N')
    (hDA : ∀ᵐ x : ℝ, Tendsto (fun n => entProd (sl (A n) x)) atTop (𝓝 0))
    (hDB : ∀ᵐ x : ℝ, Tendsto (fun n => entProd (sl (B n) x)) atTop (𝓝 0)) {T : ℝ} (hT : T ≠ 0)
    (htr : ∀ᵐ z : Phase, Tendsto (fun n => A n z - B n (z.1 + T * z.2 0, z.2)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ z : Phase, Tendsto (fun n => A (φ n) z) atTop (𝓝 (mx zi z.2)) := by
  obtain ⟨C, -, hC⟩ := adm_par hp hW
  obtain ⟨φ₁, hφ₁, cA₁⟩ := close_lm H hp hW hA hDA
  obtain ⟨φ₂, hφ₂, cB⟩ := close_lm H hp hW (hB.comp hφ₁)
    (hDB.mono fun x hx => hx.comp hφ₁.tendsto_atTop)
  let φ : ℕ → ℕ := fun n => φ₁ (φ₂ n)
  have hφ : StrictMono φ := hφ₁.comp hφ₂
  have hA' := hA.comp hφ
  have hB' := hB.comp hφ
  have cA : ∀ᵐ z : Phase, Tendsto (fun n => Real.sqrt (A (φ n) z) - Real.sqrt (lm (A (φ n)) z)) atTop (𝓝 0) :=
    cA₁.mono fun z hz => hz.comp hφ₂.tendsto_atTop
  have hrel : ∀ᵐ z : Phase, Tendsto (fun n => Real.sqrt (lm (A (φ n)) z) -
      Real.sqrt (lm (B (φ n)) (z.1 + T * z.2 0, z.2))) atTop (𝓝 0) := by
    filter_upwards [cA, (shift_mp T).quasiMeasurePreserving.ae cB, htr] with z h1 h2 h3
    have h4 := tendsto_sqrt_sub (h3.comp hφ.tendsto_atTop) (fun n => hA.nonneg _ _) (fun n => hB.nonneg _ _)
    have h5 := (h4.sub h1).add h2
    simp only [sub_zero, add_zero] at h5
    refine h5.congr fun n => ?_
    simp only [φ]
    ring
  have hrel' : ∀ᵐ z : Phase, Tendsto (fun n => Real.sqrt (lm (B (φ n)) z) -
      Real.sqrt (lm (A (φ n)) (z.1 + -T * z.2 0, z.2))) atTop (𝓝 0) := by
    filter_upwards [(shift_mp (-T)).quasiMeasurePreserving.ae hrel] with z hz
    have h1 := hz.neg
    rw [neg_zero] at h1
    refine h1.congr fun n => ?_
    have h2 : z.1 + -T * z.2 0 + T * z.2 0 = z.1 := by ring
    simp only [h2, neg_sub]
  have sA := link hC hHb hρi hθi hA' hB' cB hT hrel (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have sB := link hC hHb hρi hθi hB' hA' cA (neg_ne_zero.mpr hT) hrel' (P := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have hPB : ∀ᵐ x' : ℝ, ∀ θ : ℕ → ℕ, StrictMono θ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ w : Par,
      Tendsto (fun n => par (sl (B (φ (θ (ψ n)))) x')) atTop (𝓝 w) ∧ w.2 = zi.2 := by
    filter_upwards [sB] with x hx θ hθ
    obtain ⟨ψ, hψ, w, -, -, hw, hl⟩ := hx θ hθ
    exact ⟨ψ, hψ, w, hw, linked_snd hρi hθi hl⟩
  have sA2 := link hC hHb hρi hθi hA' hB' cB hT hrel hPB
  have hfin : ∀ᵐ x : ℝ, Tendsto (fun n => par (sl (A (φ n)) x)) atTop (𝓝 zi) := by
    filter_upwards [sA2] with x hx
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨κ, -, hκ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨ψ, hψ, z, hz1, -, hz, hl⟩ := hx _ hκ
    refine ⟨fun n => κ (ψ n), ?_⟩
    rw [linked_fst hρi hθi hz1 (linked_snd hρi hθi hl) hl] at hz
    exact hz
  refine ⟨φ, hφ, ?_⟩
  have hfin' : ∀ᵐ z : Phase, Tendsto (fun n => par (sl (A (φ n)) z.1)) atTop (𝓝 zi) := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae hfin
  filter_upwards [hfin', cA] with z h1 h2
  have h3 : Tendsto (fun n => Real.sqrt (lm (A (φ n)) z)) atTop (𝓝 (Real.sqrt (mx zi z.2))) :=
    (Real.continuous_sqrt.tendsto _).comp (tendsto_mx h1 hθi z.2)
  have h4 := (h2.add h3).pow 2
  rw [zero_add, Real.sq_sqrt (mx_pos hρi hθi _).le] at h4
  refine h4.congr fun n => ?_
  rw [sub_add_cancel, Real.sq_sqrt (hA.nonneg _ _)]

end

end GasFollowsEuler.MeansAux
