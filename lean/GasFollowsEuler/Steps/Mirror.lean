-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Interface

public import GasFollowsEuler.Steps.Weak

public import BoltzmannRelaxation.Proofs.Elementary

public import BoltzmannRelaxation.Proofs.SphereGeometry

@[expose] public section

namespace GasFollowsEuler

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- The reflection `𝖱 v = (-v₁, v₂, v₃)`. -/
noncomputable def mirrorV (v : Vec3) : Vec3 := v - (2 * v 0) • e1

/-- The free path above the mirror at `x = 0`: it starts at `(x, v)` with `x > 0`, and at the wall the velocity `v` becomes
`𝖱 v`. The value after the time `s` is given. -/
noncomputable def mirrorPath (s : ℝ) (z : Phase) : Phase :=
  if 0 ≤ z.1 + s * z.2 0 then (z.1 + s * z.2 0, z.2) else (-(z.1 + s * z.2 0), mirrorV z.2)

/-- The half space `x > 0`. -/
def aboveMirror : Set Phase := {z | 0 < z.1}

/-- `‖·‖_p` for functions on `x > 0`. -/
noncomputable def mirrorNorm (p : ℝ) (g : Phase → ℝ) : ℝ≥0∞ :=
  essSup (fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|)) (volume.restrict aboveMirror)

/-- The relative entropy on the half line `x > 0`. -/
noncomputable def mirrorEnt (f g : Phase → ℝ) : ℝ≥0∞ := ∫⁻ z in aboveMirror, ENNReal.ofReal (relDensity (f z) (g z))

/-- A solution above the mirror. The gas fills `x > 0`. Along almost every path that is reflected at the wall the solution is
the integral of its derivative `Q(f, f)`, so that its limits at the wall satisfy `f(t, 0, v) = f(t, 0, 𝖱 v)`. -/
structure IsMirrorSolution (p t₀ : ℝ) (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  nonneg : ∀ t ≥ t₀, ∀ z, 0 ≤ f t z
  bounded : ∀ T ≥ t₀, ∃ W : ℝ, ∀ t ∈ Icc t₀ T, mirrorNorm p (f t) ≤ ENNReal.ofReal W
  init : f t₀ =ᵐ[volume.restrict aboveMirror] f₀
  mild : ∀ᵐ z : Phase ∂(volume.restrict aboveMirror), ∀ t ≥ t₀,
    IntervalIntegrable (fun s => Q (fun w => f s ((mirrorPath (s - t₀) z).1, w)) (mirrorPath (s - t₀) z).2)
      volume t₀ t ∧
    f t (mirrorPath (t - t₀) z) =
      f t₀ z + ∫ s in t₀..t, Q (fun w => f s ((mirrorPath (s - t₀) z).1, w)) (mirrorPath (s - t₀) z).2

/-- The mirror image of the state `S`. -/
def State.mirror (S : State) : State := ⟨S.ρ, -S.u, S.θ⟩

/-! ### The reflection -/

private lemma mir_apply (v : Vec3) (i : Fin 3) : mirrorV v i = v i - 2 * v 0 * e1 i := by
  simp [mirrorV]

private lemma mir_zero (v : Vec3) : mirrorV v 0 = -v 0 := by
  rw [mir_apply]; simp [e1, stdBasis]; ring

private lemma mir_one (v : Vec3) : mirrorV v 1 = v 1 := by
  rw [mir_apply]; simp [e1, stdBasis]

private lemma mir_two (v : Vec3) : mirrorV v 2 = v 2 := by
  rw [mir_apply]; simp [e1, stdBasis]

private lemma mir_mir (v : Vec3) : mirrorV (mirrorV v) = v := by
  ext i
  rw [mir_apply, mir_apply, mir_zero]; ring

private lemma mir_norm (v : Vec3) : ‖mirrorV v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec3, norm_sq_vec3, mir_zero, mir_one, mir_two, neg_sq]

/-- The reflection of the velocities as an isometry. -/
private noncomputable def mirL : Vec3 ≃ₗᵢ[ℝ] Vec3 where
  toLinearEquiv := LinearEquiv.ofInvolutive
    { toFun := mirrorV
      map_add' := fun v w => by ext i; simp only [mir_apply, PiLp.add_apply]; ring
      map_smul' := fun c v => by
        ext i; simp only [mir_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring } mir_mir
  norm_map' := mir_norm

private lemma mirL_apply (v : Vec3) : mirL v = mirrorV v := rfl

private lemma mir_mp : MeasurePreserving mirrorV (volume : Measure Vec3) volume := mirL.measurePreserving

private lemma mir_emb : MeasurableEmbedding mirrorV := mirL.toHomeomorph.measurableEmbedding

private lemma mir_sub (v w : Vec3) : mirrorV v - mirrorV w = mirrorV (v - w) := (mirL.map_sub v w).symm

private lemma mir_vPost (v w σ : Vec3) : vPost (mirrorV v) (mirrorV w) (mirrorV σ) = mirrorV (vPost v w σ) := by
  unfold vPost
  rw [mir_sub, mir_norm]
  simp only [← mirL_apply, map_add, map_smul]

private lemma mir_wPost (v w σ : Vec3) : wPost (mirrorV v) (mirrorV w) (mirrorV σ) = mirrorV (wPost v w σ) := by
  unfold wPost
  rw [mir_sub, mir_norm]
  simp only [← mirL_apply, map_add, map_sub, map_smul]

/-- The reflection of the sphere. -/
private noncomputable def mirS (σ : Sphere2) : Sphere2 := ⟨mirL σ.1, by simp [Sphere2]⟩

private lemma mirS_mp : MeasurePreserving mirS sphereProb sphereProb := by
  unfold sphereProb
  exact (sphereArea_isometry_invariant mirL).smul_measure _

private lemma mirS_emb : MeasurableEmbedding mirS :=
  (MeasurableEquiv.ofInvolutive mirS (fun σ => Subtype.ext (mir_mir σ.1)) mirS_mp.measurable).measurableEmbedding

private lemma Qplus_mir (g : Vec3 → ℝ) (v : Vec3) :
    Qplus (fun w => g (mirrorV w)) (fun w => g (mirrorV w)) v = Qplus g g (mirrorV v) := by
  unfold Qplus
  refine Eq.trans ?_ (mir_mp.integral_comp mir_emb _)
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  refine Eq.trans ?_ (mirS_mp.integral_comp mirS_emb _)
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  simp only
  have h1 : (mirS σ).1 = mirrorV σ.1 := rfl
  rw [h1, mir_vPost, mir_wPost, mir_sub, mir_norm]

private lemma nu_mir (g : Vec3 → ℝ) (v : Vec3) : nu (fun w => g (mirrorV w)) v = nu g (mirrorV v) := by
  unfold nu
  refine Eq.trans ?_ (mir_mp.integral_comp mir_emb _)
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only
  rw [mir_sub, mir_norm]

/-- The collision operator commutes with the reflection. -/
private lemma Q_mir (g : Vec3 → ℝ) (v : Vec3) : Q (fun w => g (mirrorV w)) v = Q g (mirrorV v) := by
  unfold Q
  rw [Qplus_mir, nu_mir]

/-- The reflection of the phase space. -/
private noncomputable def mirZ (z : Phase) : Phase := (-z.1, mirrorV z.2)

private lemma mirZ_mirZ (z : Phase) : mirZ (mirZ z) = z := by
  simp only [mirZ, mir_mir, neg_neg]

private lemma mirZ_mp : MeasurePreserving mirZ (volume : Measure Phase) volume :=
  (Measure.measurePreserving_neg (volume : Measure ℝ)).prod mir_mp

private lemma mirZ_emb : MeasurableEmbedding mirZ :=
  (MeasurableEquiv.ofInvolutive mirZ mirZ_mirZ mirZ_mp.measurable).measurableEmbedding

private lemma mirZ_ang (z : Phase) : ang (mirZ z).2 = ang z.2 := by
  simp only [mirZ, ang, mir_norm]

private lemma mirZ_path (a : ℝ) (z : Phase) : (mirZ z).1 + a * (mirZ z).2 0 = -(z.1 + a * z.2 0) := by
  simp only [mirZ, mir_zero]; ring

/-! ### Functions on the line and above the mirror -/

private lemma above_meas : MeasurableSet aboveMirror := measurableSet_lt measurable_const measurable_fst

private lemma ae_ne_wall : ∀ᵐ z : Phase ∂volume, z.1 ≠ 0 := by
  have h : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  exact Measure.quasiMeasurePreserving_fst.ae h

private lemma ae_line {A : Phase → Prop} (h : ∀ᵐ z ∂(volume.restrict aboveMirror), A z) :
    ∀ᵐ z : Phase ∂volume, z.1 ≠ 0 ∧ (0 < z.1 → A z) ∧ (z.1 < 0 → A (mirZ z)) := by
  have h1 := (ae_restrict_iff' above_meas).mp h
  filter_upwards [ae_ne_wall, h1, mirZ_mp.quasiMeasurePreserving.ae h1] with z h2 h3 h4
  exact ⟨h2, h3, fun h5 => h4 (by simpa [aboveMirror, mirZ] using h5)⟩

private lemma mirrorNorm_le (p : ℝ) (g : Phase → ℝ) : mirrorNorm p g ≤ phaseNorm p g :=
  essSup_mono_measure Measure.restrict_le_self.absolutelyContinuous

private lemma line_norm {p : ℝ} {g G : Phase → ℝ} (h1 : ∀ z : Phase, 0 < z.1 → G z = g z)
    (h2 : ∀ z : Phase, z.1 < 0 → G z = g (mirZ z)) : phaseNorm p G ≤ mirrorNorm p g := by
  have h3 : ∀ᵐ z : Phase ∂(volume.restrict aboveMirror), ENNReal.ofReal (ang z.2 ^ p * |g z|) ≤ mirrorNorm p g :=
    ae_le_essSup (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |g z|))
  refine essSup_le_of_ae_le _ ?_
  filter_upwards [ae_line h3] with z hz
  rcases lt_or_gt_of_ne hz.1 with h | h
  · rw [h2 z h, ← mirZ_ang]; exact hz.2.2 h
  · rw [h1 z h]; exact hz.2.1 h

private lemma line_ent {g G M M' : Phase → ℝ} (h1 : ∀ z : Phase, 0 < z.1 → G z = g z)
    (h2 : ∀ z : Phase, z.1 < 0 → G z = g (mirZ z)) (h3 : ∀ z : Phase, 0 < z.1 → M' z = M z)
    (h4 : ∀ z : Phase, z.1 < 0 → M' z = M (mirZ z)) : relEnt G M' = 2 * mirrorEnt g M := by
  unfold relEnt mirrorEnt
  rw [← lintegral_add_compl _ above_meas, two_mul]
  congr 1
  · refine setLIntegral_congr_fun above_meas fun z hz => ?_
    rw [h1 z hz, h3 z hz]
  · refine Eq.trans ?_ (mirZ_mp.setLIntegral_comp_preimage_emb mirZ_emb _ _)
    have h5 : (aboveMirrorᶜ : Set Phase) =ᵐ[volume] mirZ ⁻¹' aboveMirror := by
      filter_upwards [ae_ne_wall] with z hz
      change ¬ (0 < z.1) ↔ 0 < -z.1
      rw [not_lt, neg_pos]
      exact ⟨fun h => lt_of_le_of_ne h hz, fun h => h.le⟩
    rw [setLIntegral_congr h5]
    refine setLIntegral_congr_fun (mirZ_mp.measurable above_meas) fun z hz => ?_
    have hz' : z.1 < 0 := by
      have : 0 < -z.1 := hz
      linarith
    rw [h2 z hz', h4 z hz']

/-- The even reflection of a function above the mirror. -/
private noncomputable def evenExt (g : Phase → ℝ) (z : Phase) : ℝ := if 0 < z.1 then g z else g (mirZ z)

private lemma evenExt_pos (g : Phase → ℝ) (z : Phase) (hz : 0 < z.1) : evenExt g z = g z := ite_eq_left hz

private lemma evenExt_neg (g : Phase → ℝ) (z : Phase) (hz : z.1 < 0) : evenExt g z = g (mirZ z) :=
  ite_eq_right (not_lt.mpr hz.le)

private lemma evenExt_meas {g : Phase → ℝ} (hg : Measurable g) : Measurable (evenExt g) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_fst) hg (hg.comp mirZ_mp.measurable)

private lemma evenExt_nonneg {g : Phase → ℝ} (hg : ∀ z, 0 ≤ g z) (z : Phase) : 0 ≤ evenExt g z := by
  unfold evenExt; split_ifs <;> exact hg _

private lemma evenExt_symm (g : Phase → ℝ) : (fun z => evenExt g (mirZ z)) =ᵐ[volume] evenExt g := by
  filter_upwards [ae_ne_wall] with z hz
  rcases lt_or_gt_of_ne hz with h | h
  · rw [evenExt_neg g z h, evenExt_pos g _ (by simpa [mirZ] using h)]
  · rw [evenExt_pos g z h, evenExt_neg g _ (by simpa [mirZ] using h), mirZ_mirZ]

/-! ### The reflection of a solution on the line -/

private lemma Q_slice (f : Phase → ℝ) (x : ℝ) (v : Vec3) :
    Q (fun w => f (mirZ (x, w))) v = Q (fun w => f (-x, w)) (mirrorV v) :=
  Q_mir (fun w => f (-x, w)) v

private lemma sol_mir {p t₀ : ℝ} {f : ℝ → Phase → ℝ} {F₀ : Phase → ℝ} (hf : IsSolution 1 p t₀ (Ici t₀) f F₀)
    (hF : (fun z => F₀ (mirZ z)) =ᵐ[volume] F₀) : IsSolution 1 p t₀ (Ici t₀) (fun t z => f t (mirZ z)) F₀ := by
  refine ⟨?_, fun t ht z => hf.nonneg t ht _, fun T hT => ?_, ?_, ?_⟩
  · exact hf.meas.comp (measurable_fst.prodMk (mirZ_mp.measurable.comp measurable_snd))
  · obtain ⟨W, hW⟩ := hf.bounded T hT
    refine ⟨W, fun t ht => essSup_le_of_ae_le _ ?_⟩
    have h1 : ∀ᵐ z : Phase ∂volume, ENNReal.ofReal (ang z.2 ^ p * |f t z|) ≤ ENNReal.ofReal W := by
      filter_upwards [ae_le_essSup (μ := (volume : Measure Phase))
        (f := fun z : Phase => ENNReal.ofReal (ang z.2 ^ p * |f t z|))] with z hz
      exact hz.trans (hW t ht)
    filter_upwards [mirZ_mp.quasiMeasurePreserving.ae h1] with z hz
    rwa [mirZ_ang] at hz
  · filter_upwards [mirZ_mp.quasiMeasurePreserving.ae hf.init, hF] with z h1 h2
    exact h1.trans h2
  · filter_upwards [mirZ_mp.quasiMeasurePreserving.ae hf.mild] with z hz t ht
    obtain ⟨h1, h2⟩ := hz t ht
    have h3 : ∀ s : ℝ, Q (fun w => f s (mirZ (z.1 + (s - t₀) * z.2 0, w))) z.2 =
        Q (fun w => f s ((mirZ z).1 + (s - t₀) * (mirZ z).2 0, w)) (mirZ z).2 := fun s => by
      rw [Q_slice, mirZ_path]; rfl
    simp only [h3]
    refine ⟨h1, ?_⟩
    rw [← h2, mirZ_path]; rfl

private lemma shift_meas (a : ℝ) : Measurable (fun z : Phase => ((z.1 + a * z.2 0, z.2) : Phase)) := by
  fun_prop

/-- The free transport preserves the measure. -/
private lemma shift_mp (a : ℝ) :
    MeasurePreserving (fun z : Phase => ((z.1 + a * z.2 0, z.2) : Phase)) (volume : Measure Phase) volume := by
  refine ⟨shift_meas a, ?_⟩
  ext A hA
  rw [Measure.map_apply (shift_meas a) hA, Measure.volume_eq_prod,
    Measure.prod_apply_symm (shift_meas a hA), Measure.prod_apply_symm hA]
  congr 1; ext v
  exact (measurePreserving_add_right (volume : Measure ℝ) (a * v 0)).measure_preimage
    ((hA.preimage (measurable_id.prodMk measurable_const)).nullMeasurableSet)

/-- Along a free path a solution is continuous. -/
private lemma path_cont {t₀ t a : ℝ} {φ q : ℝ → ℝ} (ht : t₀ ≤ t)
    (h : ∀ s ∈ Ici t₀, IntervalIntegrable q volume t₀ s ∧ φ s = a + (1 : ℝ)⁻¹ * ∫ r in t₀..s, q r) :
    ContinuousOn φ (Icc t₀ t) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval' (h t ht).1 (left_mem_uIcc)
  rw [uIcc_of_le ht] at h1
  exact ((h1.const_mul (1 : ℝ)⁻¹).const_add a).congr fun s hs => (h s hs.1).2

/-- Two solutions that agree almost everywhere for each time agree along almost every path for all times. -/
private lemma paths_eq {p t₀ : ℝ} {f g : ℝ → Phase → ℝ} {F₀ : Phase → ℝ} (hf : IsSolution 1 p t₀ (Ici t₀) f F₀)
    (hg : IsSolution 1 p t₀ (Ici t₀) g F₀) (h : ∀ t ≥ t₀, g t =ᵐ[volume] f t) :
    ∀ᵐ z : Phase ∂volume, ∀ t ≥ t₀, g t (z.1 + (t - t₀) * z.2 0, z.2) = f t (z.1 + (t - t₀) * z.2 0, z.2) := by
  have h1 : ∀ᵐ t ∂(volume.restrict (Ici t₀)), ∀ᵐ z : Phase ∂volume,
      g t (z.1 + (t - t₀) * z.2 0, z.2) = f t (z.1 + (t - t₀) * z.2 0, z.2) :=
    ae_restrict_of_forall_mem measurableSet_Ici fun t ht => (shift_mp (t - t₀)).quasiMeasurePreserving.ae (h t ht)
  have hpm : Measurable (fun q : ℝ × Phase => (q.1, ((q.2.1 + (q.1 - t₀) * q.2.2 0, q.2.2) : Phase))) := by fun_prop
  have hset : MeasurableSet {q : ℝ × Phase | g q.1 (q.2.1 + (q.1 - t₀) * q.2.2 0, q.2.2) =
      f q.1 (q.2.1 + (q.1 - t₀) * q.2.2 0, q.2.2)} :=
    measurableSet_eq_fun (hg.meas.comp hpm) (hf.meas.comp hpm)
  have h2 := (Measure.ae_ae_comm hset).mp h1
  filter_upwards [h2, hf.mild, hg.mild, h t₀ le_rfl] with z hz hfz hgz h0 t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simpa using h0
  · have h3 := (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Ici_self : Icc t₀ t ⊆ Ici t₀) hz)
    exact Measure.eqOn_Icc_of_ae_eq volume hlt.ne h3 (path_cont hlt.le hgz) (path_cont hlt.le hfz)
      (right_mem_Icc.mpr hlt.le)

/-! ### From the line to the mirror -/

private lemma integral_congr_eqOn {a b : ℝ} {q m : ℝ → ℝ} (h : EqOn q m (uIoc a b)) :
    ∫ r in a..b, q r = ∫ r in a..b, m r :=
  intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ hs => h hs)

/-- A function that is `q` before the wall and `q'` after it has the same integral as `q` and `q'`. -/
private lemma glue {t₀ x u t : ℝ} {q q' m : ℝ → ℝ} (hx : 0 < x) (ht : t₀ ≤ t)
    (hq : ∀ s ≥ t₀, IntervalIntegrable q volume t₀ s) (hq' : ∀ s ≥ t₀, IntervalIntegrable q' volume t₀ s)
    (hqq : ∀ s ≥ t₀, ∫ r in t₀..s, q r = ∫ r in t₀..s, q' r)
    (hm : ∀ s, 0 ≤ x + (s - t₀) * u → m s = q s) (hm' : ∀ s, x + (s - t₀) * u < 0 → m s = q' s) :
    IntervalIntegrable m volume t₀ t ∧ ∫ r in t₀..t, m r = ∫ r in t₀..t, q r := by
  have hbefore : ∀ τ ≥ t₀, 0 ≤ x + (τ - t₀) * u → EqOn q m (uIoc t₀ τ) := by
    intro τ hτ h s hs
    rw [uIoc_of_le hτ] at hs
    refine (hm s ?_).symm
    rcases le_total 0 u with hu | hu
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.1.le) hu]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hs.2) (neg_nonneg.mpr hu)]
  by_cases h : 0 ≤ x + (t - t₀) * u
  · have h1 := hbefore t ht h
    exact ⟨(hq t ht).congr h1, (integral_congr_eqOn h1).symm⟩
  · rw [not_le] at h
    have hu : u < 0 := by
      by_contra hu
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) (not_lt.mp hu)]
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = t₀ + x / (-u) := ⟨_, rfl⟩
    have hu' : 0 < -u := by linarith
    have hτ0 : t₀ ≤ τ := by rw [hτ]; linarith [div_pos hx hu']
    have hτx : x + (τ - t₀) * u = 0 := by
      have hu0 : u ≠ 0 := hu.ne
      rw [hτ]; field_simp; ring
    have hτt : τ ≤ t := by
      by_contra hc
      nlinarith
    have h1 := hbefore τ hτ0 hτx.ge
    have h2 : EqOn q' m (uIoc τ t) := by
      intro s hs
      rw [uIoc_of_le hτt] at hs
      refine (hm' s ?_).symm
      nlinarith [hs.1]
    have hq'τ : IntervalIntegrable q' volume τ t := (hq' τ hτ0).symm.trans (hq' t ht)
    have hm1 := (hq τ hτ0).congr h1
    have hm2 := hq'τ.congr h2
    refine ⟨hm1.trans hm2, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hm1 hm2, ← integral_congr_eqOn h1,
      ← integral_congr_eqOn h2, hqq τ hτ0, hqq t ht,
      intervalIntegral.integral_add_adjacent_intervals (hq' τ hτ0) hq'τ]

/-- A symmetric solution on the line is a solution above the mirror. -/
private lemma mirror_of_line {p t₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ F₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f F₀) (hF : (fun z => F₀ (mirZ z)) =ᵐ[volume] F₀)
    (hF₀ : ∀ z : Phase, 0 < z.1 → F₀ z = f₀ z) (hsym : ∀ t ≥ t₀, (fun z => f t (mirZ z)) =ᵐ[volume] f t) :
    IsMirrorSolution p t₀ f f₀ := by
  have hg := sol_mir hf hF
  refine ⟨hf.meas, hf.nonneg, fun T hT => ?_, ?_, ?_⟩
  · obtain ⟨W, hW⟩ := hf.bounded T hT
    exact ⟨W, fun t ht => (mirrorNorm_le p _).trans (hW t ht)⟩
  · refine (ae_restrict_iff' above_meas).mpr ?_
    filter_upwards [hf.init] with z hz hz0
    rw [hz, hF₀ z hz0]
  · refine (ae_restrict_iff' above_meas).mpr ?_
    filter_upwards [hf.mild, hg.mild, paths_eq hf hg hsym] with z h1 h2 h3 hz0 t ht
    have hz0' : 0 < z.1 := hz0
    have h00 : f t₀ (mirZ z) = f t₀ z := by simpa using h3 t₀ le_rfl
    have hqq : ∀ s ≥ t₀, ∫ r in t₀..s, Q (fun w => f r (z.1 + (r - t₀) * z.2 0, w)) z.2 =
        ∫ r in t₀..s, Q (fun w => f r (mirZ (z.1 + (r - t₀) * z.2 0, w))) z.2 := by
      intro s hs
      have h4 := (h1 s hs).2
      have h5 := (h2 s hs).2
      have h6 := h3 s hs
      rw [h00] at h5
      rw [h4, h5] at h6
      simpa using h6.symm
    have hm : ∀ s : ℝ, 0 ≤ z.1 + (s - t₀) * z.2 0 →
        Q (fun w => f s ((mirrorPath (s - t₀) z).1, w)) (mirrorPath (s - t₀) z).2 =
          Q (fun w => f s (z.1 + (s - t₀) * z.2 0, w)) z.2 := by
      intro s hs
      have h7 : mirrorPath (s - t₀) z = (z.1 + (s - t₀) * z.2 0, z.2) := by unfold mirrorPath; exact ite_eq_left hs
      rw [h7]
    have hm' : ∀ s : ℝ, z.1 + (s - t₀) * z.2 0 < 0 →
        Q (fun w => f s ((mirrorPath (s - t₀) z).1, w)) (mirrorPath (s - t₀) z).2 =
          Q (fun w => f s (mirZ (z.1 + (s - t₀) * z.2 0, w))) z.2 := by
      intro s hs
      have h7 : mirrorPath (s - t₀) z = (-(z.1 + (s - t₀) * z.2 0), mirrorV z.2) := by
        unfold mirrorPath; exact ite_eq_right (not_le.mpr hs)
      rw [h7, Q_slice]
    have hglue := glue hz0' ht (fun s hs => (h1 s hs).1) (fun s hs => (h2 s hs).1) hqq hm hm'
    refine ⟨hglue.1, ?_⟩
    rw [hglue.2]
    have h4 : f t (mirrorPath (t - t₀) z) = f t (z.1 + (t - t₀) * z.2 0, z.2) := by
      unfold mirrorPath
      split_ifs with h
      · rfl
      · exact h3 t ht
    rw [h4, (h1 t ht).2, inv_one, one_mul]

/-! ### From the mirror to the line -/

/-- The even reflection of a function above the mirror. On the wall the values of the incoming velocities are kept. -/
private noncomputable def lineExt (g : Phase → ℝ) (z : Phase) : ℝ :=
  if 0 < z.1 ∨ (z.1 = 0 ∧ z.2 0 ≤ 0) then g z else g (mirZ z)

private lemma lineExt_pos (g : Phase → ℝ) (z : Phase) (hz : 0 < z.1) : lineExt g z = g z := ite_eq_left (Or.inl hz)

private lemma lineExt_neg (g : Phase → ℝ) (z : Phase) (hz : z.1 < 0) : lineExt g z = g (mirZ z) := by
  refine ite_eq_right ?_
  rintro (h | h)
  · linarith
  · linarith [h.1]

private lemma lineExt_wall (g : Phase → ℝ) (z : Phase) (hz : z.1 = 0) (hv : z.2 0 ≤ 0) : lineExt g z = g z :=
  ite_eq_left (Or.inr ⟨hz, hv⟩)

private lemma mirZ_fixed {z : Phase} (hz : z.1 = 0) (hv : z.2 0 = 0) : mirZ z = z := by
  unfold mirZ mirrorV
  rw [hz, hv]
  ext <;> simp [hz]

private lemma lineExt_symm (g : Phase → ℝ) (z : Phase) : lineExt g (mirZ z) = lineExt g z := by
  rcases lt_trichotomy z.1 0 with h | h | h
  · rw [lineExt_neg g z h, lineExt_pos g _ (by simpa [mirZ] using h)]
  · rcases lt_trichotomy (z.2 0) 0 with hv | hv | hv
    · rw [lineExt_wall g z h hv.le]
      have h1 : ¬ (0 < (mirZ z).1 ∨ ((mirZ z).1 = 0 ∧ (mirZ z).2 0 ≤ 0)) := by
        simp only [mirZ, mir_zero, h, neg_zero, lt_irrefl, false_or, true_and, not_le]
        linarith
      unfold lineExt
      rw [ite_eq_right h1, mirZ_mirZ]
    · rw [mirZ_fixed h hv]
    · rw [lineExt_wall g (mirZ z) (by simp [mirZ, h]) (by simp only [mirZ, mir_zero]; linarith)]
      refine (ite_eq_right ?_).symm
      rintro (h1 | h1)
      · linarith
      · linarith [h1.2]
  · rw [lineExt_pos g z h, lineExt_neg g _ (by simpa [mirZ] using h), mirZ_mirZ]

private lemma lineExt_path (g : Phase → ℝ) {z : Phase} (hz : 0 < z.1) {a : ℝ} (ha : 0 ≤ a) :
    lineExt g (z.1 + a * z.2 0, z.2) = g (mirrorPath a z) := by
  unfold mirrorPath
  split_ifs with h
  · rcases eq_or_lt_of_le h with h0 | h0
    · refine lineExt_wall g _ h0.symm ?_
      by_contra hv
      nlinarith [mul_nonneg ha (not_le.mp hv).le]
    · exact lineExt_pos g _ h0
  · exact lineExt_neg g _ (not_le.mp h)

private lemma lineExt_Q (g : Phase → ℝ) (z : Phase) (a : ℝ) (h : z.1 + a * z.2 0 ≠ 0) :
    Q (fun w => lineExt g (z.1 + a * z.2 0, w)) z.2 =
      Q (fun w => g ((mirrorPath a z).1, w)) (mirrorPath a z).2 := by
  unfold mirrorPath
  split_ifs with h0
  · have h1 : ∀ w, lineExt g (z.1 + a * z.2 0, w) = g (z.1 + a * z.2 0, w) := fun w =>
      lineExt_pos g _ (lt_of_le_of_ne h0 h.symm)
    simp only [h1]
  · have h1 : ∀ w, lineExt g (z.1 + a * z.2 0, w) = g (mirZ (z.1 + a * z.2 0, w)) := fun w =>
      lineExt_neg g _ (not_le.mp h0)
    simp only [h1]
    rw [Q_slice]

private lemma ae_ne_hit {x u t₀ : ℝ} (hx : 0 < x) : ∀ᵐ s : ℝ ∂volume, x + (s - t₀) * u ≠ 0 := by
  have h1 : ∀ᵐ s : ℝ ∂volume, s ≠ t₀ - x / u := by simp [ae_iff]
  filter_upwards [h1] with s hs h
  have hu : u ≠ 0 := by
    rintro rfl
    rw [mul_zero, add_zero] at h
    exact hx.ne' h
  refine hs ?_
  field_simp
  linarith

/-- The even reflection of a solution above the mirror is a solution on the line. -/
private lemma line_of_mirror {p t₀ : ℝ} {g : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (hg : IsMirrorSolution p t₀ g f₀) :
    IsSolution 1 p t₀ (Ici t₀) (fun t => lineExt (g t)) (evenExt f₀) := by
  refine ⟨?_, fun t ht z => ?_, fun T hT => ?_, ?_, ?_⟩
  · have hset : MeasurableSet {q : ℝ × Phase | 0 < q.2.1 ∨ (q.2.1 = 0 ∧ q.2.2 0 ≤ 0)} := by
      have hx : Measurable (fun q : ℝ × Phase => q.2.1) := by fun_prop
      have hv : Measurable (fun q : ℝ × Phase => q.2.2 0) := by fun_prop
      exact (measurableSet_lt measurable_const hx).union
        ((measurableSet_eq_fun hx measurable_const).inter (measurableSet_le hv measurable_const))
    exact Measurable.ite hset hg.meas
      (hg.meas.comp (measurable_fst.prodMk (mirZ_mp.measurable.comp measurable_snd)))
  · unfold lineExt; split_ifs <;> exact hg.nonneg t ht _
  · obtain ⟨W, hW⟩ := hg.bounded T hT
    exact ⟨W, fun t ht => (line_norm (lineExt_pos (g t)) (lineExt_neg (g t))).trans (hW t ht)⟩
  · filter_upwards [ae_line hg.init] with z hz
    rcases lt_or_gt_of_ne hz.1 with h | h
    · rw [lineExt_neg _ z h, evenExt_neg _ z h, hz.2.2 h]
    · rw [lineExt_pos _ z h, evenExt_pos _ z h, hz.2.1 h]
  · have hpos : ∀ᵐ z : Phase ∂(volume.restrict aboveMirror), ∀ t ∈ Ici t₀,
        IntervalIntegrable (fun s => Q (fun w => lineExt (g s) (z.1 + (s - t₀) * z.2 0, w)) z.2) volume t₀ t ∧
        lineExt (g t) (z.1 + (t - t₀) * z.2 0, z.2) = lineExt (g t₀) z +
          (1 : ℝ)⁻¹ * ∫ s in t₀..t, Q (fun w => lineExt (g s) (z.1 + (s - t₀) * z.2 0, w)) z.2 := by
      filter_upwards [hg.mild, ae_restrict_mem above_meas] with z hz hz0 t ht
      have hz0' : 0 < z.1 := hz0
      obtain ⟨h1, h2⟩ := hz t ht
      have h3 : ∀ᵐ s : ℝ ∂volume, Q (fun w => g s ((mirrorPath (s - t₀) z).1, w)) (mirrorPath (s - t₀) z).2 =
          Q (fun w => lineExt (g s) (z.1 + (s - t₀) * z.2 0, w)) z.2 := by
        filter_upwards [ae_ne_hit (u := z.2 0) (t₀ := t₀) hz0'] with s hs
        exact (lineExt_Q (g s) z (s - t₀) hs).symm
      refine ⟨h1.congr_ae (ae_restrict_of_ae h3), ?_⟩
      rw [lineExt_path (g t) hz0' (sub_nonneg.mpr ht), h2, lineExt_pos _ z hz0', inv_one, one_mul,
        intervalIntegral.integral_congr_ae (h3.mono fun s hs _ => hs)]
    filter_upwards [ae_line hpos] with z hz t ht
    rcases lt_or_gt_of_ne hz.1 with h | h
    · obtain ⟨h1, h2⟩ := hz.2.2 h t ht
      have h3 : ∀ s : ℝ, Q (fun w => lineExt (g s) ((mirZ z).1 + (s - t₀) * (mirZ z).2 0, w)) (mirZ z).2 =
          Q (fun w => lineExt (g s) (z.1 + (s - t₀) * z.2 0, w)) z.2 := fun s => by
        rw [mirZ_path]
        change Q (fun w => lineExt (g s) (-(z.1 + (s - t₀) * z.2 0), w)) (mirrorV z.2) = _
        rw [← Q_slice]
        simp only [lineExt_symm]
      have h4 : lineExt (g t) ((mirZ z).1 + (t - t₀) * (mirZ z).2 0, (mirZ z).2) =
          lineExt (g t) (z.1 + (t - t₀) * z.2 0, z.2) := by
        rw [mirZ_path]
        exact lineExt_symm (g t) (z.1 + (t - t₀) * z.2 0, z.2)
      simp only [h3, h4, lineExt_symm] at h1 h2
      exact ⟨h1, h2⟩
    · exact hz.2.1 h t ht

/-- A solution on the line whose datum is an even reflection gives the solution above the mirror. -/
private lemma transfer {p t₀ : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (hf : IsSolution 1 p t₀ (Ici t₀) f (evenExt f₀))
    (hu : ∀ g : ℝ → Phase → ℝ, IsSolution 1 p t₀ (Ici t₀) g (evenExt f₀) → ∀ t ≥ t₀, g t =ᵐ[volume] f t) :
    IsMirrorSolution p t₀ f f₀ ∧
      ∀ g : ℝ → Phase → ℝ, IsMirrorSolution p t₀ g f₀ → ∀ t ≥ t₀, g t =ᵐ[volume.restrict aboveMirror] f t := by
  refine ⟨mirror_of_line hf (evenExt_symm f₀) (evenExt_pos f₀) (hu _ (sol_mir hf (evenExt_symm f₀))), ?_⟩
  intro g hg t ht
  refine (ae_restrict_iff' above_meas).mpr ?_
  filter_upwards [hu _ (line_of_mirror hg) t ht] with z hz hz0
  rw [← hz, lineExt_pos _ z hz0]

/-! ### The wave -/

private lemma mirror_sound (S : State) : S.mirror.sound = S.sound := rfl

private lemma mid_mirror (S : State) : midSound S.mirror S = S.sound - S.u / 3 := by
  unfold midSound
  rw [mirror_sound]
  simp only [State.mirror]; ring

private lemma mirror_box {m B : ℝ} {S : State} (hS : S.InBox m B) : S.mirror.InBox m B := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hS
  exact ⟨h1, h2, by simpa [State.mirror] using h3, h4, h5⟩

private lemma mirror_connected {S : State} (hρ : 0 < S.ρ) (hθ : 0 < S.θ) (hu : 0 < S.u) (hu' : S.u < 3 * S.sound) :
    RarefactionConnected S.mirror S := by
  refine ⟨hρ, hθ, hρ, hθ, rfl, ?_, ?_, ?_⟩
  · rw [mid_mirror]; linarith
  · rw [mid_mirror, mirror_sound]; linarith
  · rw [mid_mirror]; linarith

private lemma gas_mirror (S : State) (v : Vec3) : S.mirror.gas (mirrorV v) = S.gas v := by
  unfold State.gas maxwellian
  have h1 : ‖mirrorV v - S.mirror.u • e1‖ = ‖v - S.u • e1‖ := by
    have h2 : S.mirror.u • e1 = mirrorV (S.u • e1) := by
      ext i
      rw [mir_apply]
      simp only [State.mirror, PiLp.smul_apply, smul_eq_mul]
      have h3 : e1 0 = 1 := by simp [e1, stdBasis]
      rw [h3]; ring
    rw [h2, mir_sub, mir_norm]
  rw [h1]; rfl

private lemma centered_mirror (S : State) (ξ : ℝ) :
    centeredWave S.mirror S (-ξ) = (centeredWave S.mirror S ξ).mirror := by
  have h1 : ∀ η : ℝ, fanSound₁ S.mirror S (-η) = fanSound₃ S.mirror S η := by
    intro η
    unfold fanSound₁ fanSound₃
    rw [mirror_sound]
    simp only [State.mirror]
    congr 3; ring
  have h2 := h1 ξ
  have h3 := h1 (-ξ)
  rw [neg_neg] at h3
  unfold centeredWave isentropic
  rw [h2, ← h3, mid_mirror, mirror_sound]
  simp only [State.mirror]
  ext
  · simp only; ring
  · simp only; ring
  · simp only; ring

private lemma wave_mirror (S : State) (t : ℝ) (z : Phase) :
    waveGas S.mirror S t (mirZ z) = waveGas S.mirror S t z := by
  unfold waveGas mirZ
  simp only
  rw [neg_div, centered_mirror, gas_mirror]

private lemma tendsto_mirror {p : ℝ} {g : ℝ → Phase → ℝ} (h : Tendsto (fun t => phaseNorm p (g t)) atTop (𝓝 0)) :
    Tendsto (fun t => mirrorNorm p (g t)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun t => mirrorNorm_le p (g t))

private lemma two_ent {h : ℝ} {e : ℝ≥0∞} (he : e ≤ ENNReal.ofReal h) : 2 * e ≤ ENNReal.ofReal (2 * h) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  gcongr

/-- The distances of the end states from the state at the wall. -/
private lemma mid_dist {ρ θ u c s Sb B : ℝ} (hs : 0 < s) (hsc : s ≤ c) (hcS : c ≤ Sb) (hc : c ^ 2 = 5 / 3 * θ) (hρ : 0 ≤ ρ)
    (hρB : ρ ≤ |B|) (hu : 0 < u) (hus : u ≤ s) :
    |ρ - ρ * ((c - u / 3) / c) ^ 3| + u + |θ - 3 / 5 * (c - u / 3) ^ 2| ≤ (|B| / s + 2 + Sb) * u := by
  have hc0 : 0 < c := hs.trans_le hsc
  have h1 : |ρ - ρ * ((c - u / 3) / c) ^ 3| ≤ |B| / s * u := by
    obtain ⟨r, hr⟩ : ∃ r, r = u / (3 * c) := ⟨_, rfl⟩
    have h2 : (c - u / 3) / c = 1 - r := by rw [hr]; field_simp
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    have hr1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; linarith
    have hr2 : 3 * r ≤ u / s := by
      have h3 : 3 * r = u / c := by rw [hr]; field_simp
      rw [h3]; gcongr
    have h4 : ρ - ρ * (1 - r) ^ 3 = ρ * (3 * r - r ^ 2 * (3 - r)) := by ring
    have h5 : 0 ≤ 3 * r - r ^ 2 * (3 - r) := by
      have h6 : 3 * r - r ^ 2 * (3 - r) = r * (3 * (1 - r) + r ^ 2) := by ring
      rw [h6]
      exact mul_nonneg hr0 (by nlinarith)
    have h7 : 0 ≤ r ^ 2 * (3 - r) := mul_nonneg (sq_nonneg r) (by linarith)
    rw [h2, h4, abs_of_nonneg (mul_nonneg hρ h5)]
    calc ρ * (3 * r - r ^ 2 * (3 - r)) ≤ |B| * (u / s) :=
          mul_le_mul hρB (by linarith) h5 (abs_nonneg B)
      _ = |B| / s * u := by ring
  have h2 : |θ - 3 / 5 * (c - u / 3) ^ 2| ≤ Sb * u := by
    have h3 : θ - 3 / 5 * (c - u / 3) ^ 2 = u * (2 / 5 * c - u / 15) := by linear_combination -(3 / 5) * hc
    rw [h3, abs_of_nonneg (mul_nonneg hu.le (by linarith)), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hu.le
  linarith

/-- The strength of the wave that a mirror and a slow gas send out. -/
private lemma mirror_strength {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) (hu : 0 < S.u)
    (hus : S.u ≤ Real.sqrt (5 / 3 * m)) :
    waveStrength S.mirror S ≤ (|B| / Real.sqrt (5 / 3 * m) + 2 + Real.sqrt (5 / 3 * B)) * S.u := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hS
  have hs : 0 < Real.sqrt (5 / 3 * m) := Real.sqrt_pos.mpr (by positivity)
  have hsc : Real.sqrt (5 / 3 * m) ≤ S.sound := Real.sqrt_le_sqrt (by linarith)
  have hcS : S.sound ≤ Real.sqrt (5 / 3 * B) := Real.sqrt_le_sqrt (by linarith)
  have hc : S.sound ^ 2 = 5 / 3 * S.θ := Real.sq_sqrt (by linarith)
  have hd := mid_dist hs hsc hcS hc (hm.le.trans h1) (h2.trans (le_abs_self B)) hu hus
  have hmid : midState S.mirror S = ⟨S.ρ * ((S.sound - S.u / 3) / S.sound) ^ 3, 0, 3 / 5 * (S.sound - S.u / 3) ^ 2⟩ := by
    unfold midState isentropic
    rw [mid_mirror, mirror_sound]
    simp only [State.mirror, State.mk.injEq, true_and, and_true]
    ring
  have h6 : 0 ≤ |B| / Real.sqrt (5 / 3 * m) := by positivity
  have h7 : 0 ≤ Real.sqrt (5 / 3 * B) := Real.sqrt_nonneg _
  unfold waveStrength
  refine max_le ?_ (max_le ?_ ?_)
  · have h8 : stateDist S.mirror S = 2 * S.u := by
      unfold stateDist
      simp only [State.mirror, sub_self, abs_zero, zero_add, add_zero]
      rw [abs_of_neg (by linarith)]; ring
    rw [h8]
    exact mul_le_mul_of_nonneg_right (by linarith) hu.le
  · rw [hmid]
    unfold stateDist
    simp only [State.mirror, sub_zero, abs_neg, abs_of_pos hu]
    exact hd
  · rw [hmid]
    unfold stateDist
    simp only [zero_sub, abs_neg, abs_of_pos hu]
    rw [abs_sub_comm _ S.ρ, abs_sub_comm _ S.θ]
    exact hd

/-- **Corollary 1.6**, the first part: Theorem 1.4 holds for a gas that flows away from a mirror. As there, the time `t_*` and the
bound depend only on `p`, `P`, `h` and on a compact set (a box) that contains the states of the wave. -/
theorem mirror_wave_survives (H : CitedInputs) {p m B P h : ℝ} (hp : 6 < p) (hm : 0 < m) (hP : 0 < P) (hh : 0 < h) :
    ∃ ts ≥ (1 : ℝ), ∃ W : ℝ, ∀ S : State, S.InBox m B → (midState S.mirror S).InBox m B → 0 < S.u → S.u < 3 * S.sound →
      ∀ t₀ ≥ ts, ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) →
        mirrorNorm p f₀ ≤ ENNReal.ofReal P → mirrorEnt f₀ (waveGas S.mirror S t₀) ≤ ENNReal.ofReal h →
          ∃ f : ℝ → Phase → ℝ, IsMirrorSolution p t₀ f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsMirrorSolution p t₀ g f₀ →
              ∀ t ≥ t₀, g t =ᵐ[volume.restrict aboveMirror] f t) ∧
            (∀ t ≥ t₀, mirrorNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => mirrorNorm p (fun z => f t z - waveGas S.mirror S t z)) atTop (𝓝 0) := by
  obtain ⟨ts, hts, W, hmain⟩ := rarefaction_survives H (B := B) hp hm hP (by positivity : 0 < 2 * h)
  refine ⟨ts, hts, W, ?_⟩
  intro S hS hM hu hu' t₀ ht₀ f₀ hf₀m hf₀n hf₀P hf₀h
  have hent : relEnt (evenExt f₀) (waveGas S.mirror S t₀) ≤ ENNReal.ofReal (2 * h) := by
    rw [line_ent (evenExt_pos f₀) (evenExt_neg f₀) (M := waveGas S.mirror S t₀) (fun _ _ => rfl)
      (fun z _ => (wave_mirror S t₀ z).symm)]
    exact two_ent hf₀h
  obtain ⟨f, hf, hfu, hfW, hft⟩ := hmain S.mirror S
    (mirror_connected (hm.trans_le hS.1) (hm.trans_le hS.2.2.2.1) hu hu') (mirror_box hS) hS hM t₀ ht₀ (evenExt f₀)
    (evenExt_meas hf₀m) (evenExt_nonneg hf₀n) ((line_norm (evenExt_pos f₀) (evenExt_neg f₀)).trans hf₀P) hent
  obtain ⟨h1, h2⟩ := transfer hf hfu
  exact ⟨f, h1, h2, fun t ht => (mirrorNorm_le p _).trans (hfW t ht), tendsto_mirror hft⟩

/-- **Corollary 1.6**, the second part: if the gas far away flows slowly, the wave need not be old. -/
theorem mirror_weak_wave_survives (H : CitedInputs) {p m B P h : ℝ} (hp : 6 < p) (hm : 0 < m) (hP : 0 < P)
    (hh : 0 < h) :
    ∃ δ₀ > (0 : ℝ), ∀ S : State, S.InBox m B → 0 < S.u → S.u ≤ δ₀ →
      ∀ f₀ : Phase → ℝ, Measurable f₀ → (∀ z, 0 ≤ f₀ z) → mirrorNorm p f₀ ≤ ENNReal.ofReal P →
        mirrorEnt f₀ (fun z => S.gas z.2) ≤ ENNReal.ofReal h →
          ∃ f : ℝ → Phase → ℝ, IsMirrorSolution p 0 f f₀ ∧
            (∀ g : ℝ → Phase → ℝ, IsMirrorSolution p 0 g f₀ →
              ∀ t ≥ 0, g t =ᵐ[volume.restrict aboveMirror] f t) ∧
            (∃ W : ℝ, ∀ t ≥ 0, mirrorNorm p (f t) ≤ ENNReal.ofReal W) ∧
            Tendsto (fun t => mirrorNorm p (fun z => f t z - waveGas S.mirror S t z)) atTop (𝓝 0) := by
  obtain ⟨δ, hδ, hmain⟩ := weak_wave_survives H (B := B) hp hm hP (by positivity : 0 < 2 * h)
  have hs : 0 < Real.sqrt (5 / 3 * m) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨K, hK⟩ : ∃ K, K = |B| / Real.sqrt (5 / 3 * m) + 2 + Real.sqrt (5 / 3 * B) := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨min (Real.sqrt (5 / 3 * m)) (δ / K), lt_min hs (div_pos hδ hK0), ?_⟩
  intro S hS hu huδ f₀ hf₀m hf₀n hf₀P hf₀h
  have hus : S.u ≤ Real.sqrt (5 / 3 * m) := huδ.trans (min_le_left _ _)
  have hsc : Real.sqrt (5 / 3 * m) ≤ S.sound := Real.sqrt_le_sqrt (by linarith [hS.2.2.2.1])
  have hstr : waveStrength S.mirror S ≤ δ := by
    refine (mirror_strength hm hS hu hus).trans ?_
    rw [← hK, mul_comm]
    exact (le_div_iff₀ hK0).mp (huδ.trans (min_le_right _ _))
  have hent : relEnt (evenExt f₀) (jumpGas S.mirror S) ≤ ENNReal.ofReal (2 * h) := by
    rw [line_ent (evenExt_pos f₀) (evenExt_neg f₀) (M := fun z => S.gas z.2)
      (fun z hz => by simp only [jumpGas, not_lt.mpr hz.le, ite_false])
      (fun z hz => by
        simp only [jumpGas, hz, ite_true, mirZ]
        rw [← gas_mirror S (mirrorV z.2), mir_mir])]
    exact two_ent hf₀h
  obtain ⟨f, hf, hfu, ⟨W, hfW⟩, hft⟩ := hmain S.mirror S
    (mirror_connected (hm.trans_le hS.1) (hm.trans_le hS.2.2.2.1) hu (by linarith)) (mirror_box hS) hstr (evenExt f₀)
    (evenExt_meas hf₀m) (evenExt_nonneg hf₀n) ((line_norm (evenExt_pos f₀) (evenExt_neg f₀)).trans hf₀P) hent
  obtain ⟨h1, h2⟩ := transfer hf hfu
  exact ⟨f, h1, h2, ⟨W, fun t ht => (mirrorNorm_le p _).trans (hfW t ht)⟩, tendsto_mirror hft⟩

end GasFollowsEuler
