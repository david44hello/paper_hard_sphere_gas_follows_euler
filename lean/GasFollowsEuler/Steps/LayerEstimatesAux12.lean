-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux8

public import BoltzmannRelaxation.Proofs.PartB_Core

@[expose] public section

/-! # Tools for the initial layer, 12: the gain term for large velocities, with polynomial and Gaussian weights -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- Bounded by a multiple of `⟨v⟩^{-p}` at every `v`. -/
def EB (p A : ℝ) (g : Vec3 → ℝ) : Prop := ∀ v, |g v| ≤ A * ang v ^ (-p)

lemma EB.vb {p A : ℝ} {g : Vec3 → ℝ} (h : EB p A g) : VB p A g := Eventually.of_forall h

lemma EB.nonneg {p A : ℝ} {g : Vec3 → ℝ} (h : EB p A g) : 0 ≤ A := h.vb.nonneg

lemma ker_int_ev {p A B : ℝ} (hp : 6 < p) {g h : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hgb : EB p A g) (hhb : EB p B h) (v : Vec3) : Integrable (ker g h v) wsM := by
  have hA := hgb.nonneg
  refine ((ker_tail_int hp v).const_mul (A * B)).mono' (ker_meas hg hh v).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
  unfold ker
  rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_mul]
  calc _ ≤ ‖v - q.1‖ * ((A * ang (vPost v q.1 q.2.1) ^ (-p)) * (B * ang (wPost v q.1 q.2.1) ^ (-p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hgb _) (hhb _) (abs_nonneg _) ((abs_nonneg _).trans (hgb _))) (norm_nonneg _)
    _ = _ := by ring

lemma Qplus_le_ev {p A B : ℝ} (hp : 6 < p) {g h : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hgb : EB p A g) (hhb : EB p B h) (v : Vec3) :
    |Qplus g h v| ≤ A * B * Qplus (fun u => ang u ^ (-p)) (fun u => ang u ^ (-p)) v := by
  have hT := ker_tail_int hp v
  rw [Qplus_eq_ker (ker_int_ev hp hg hh hgb hhb v), Qplus_eq_ker hT, ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hT.const_mul _) (Eventually.of_forall fun q => ?_)
  unfold ker
  rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_mul]
  calc _ ≤ ‖v - q.1‖ * ((A * ang (vPost v q.1 q.2.1) ^ (-p)) * (B * ang (wPost v q.1 q.2.1) ^ (-p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hgb _) (hhb _) (abs_nonneg _) ((abs_nonneg _).trans (hgb _))) (norm_nonneg _)
    _ = _ := by ring

/-- Symmetry of the gain term. -/
lemma Qplus_symm (g h : Vec3 → ℝ) (v : Vec3) : Qplus g h v = Qplus h g v := by
  unfold Qplus
  congr 1; ext w
  let fNeg : Sphere2 → Sphere2 := fun σ => ⟨-σ.1, by simp [Sphere2]⟩
  have hfNeg_emb : MeasurableEmbedding fNeg :=
    (Homeomorph.mk ⟨fNeg, fNeg, fun σ => by ext; simp [fNeg], fun σ => by ext; simp [fNeg]⟩
      ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)
      ((continuous_neg.comp continuous_subtypeVal).subtype_mk _)).measurableEmbedding
  rw [← sphereProb_neg_mp.integral_comp hfNeg_emb]
  congr 1; ext σ
  have hv' : vPost v w (-σ.1) = wPost v w σ.1 := by simp [vPost, wPost, smul_neg, sub_eq_add_neg]
  have hw' : wPost v w (-σ.1) = vPost v w σ.1 := by simp [vPost, wPost, smul_neg, sub_eq_add_neg]
  dsimp only
  rw [hv', hw', mul_comm (g _)]

/-- Monotonicity of the gain term, almost everywhere. -/
lemma Qplus_abs_le {p A B : ℝ} (hp : 6 < p) {g h g' h' : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h)
    (hg' : Measurable g') (hh' : Measurable h') (hgb : EB p A g') (hhb : EB p B h')
    (h1 : ∀ᵐ v, |g v| ≤ g' v) (h2 : ∀ᵐ v, |h v| ≤ h' v) :
    ∀ᵐ v : Vec3, Integrable (ker g h v) wsM ∧ |Qplus g h v| ≤ Qplus g' h' v := by
  filter_upwards [ae_post (P := fun u => |g u| ≤ g' u) (measurableSet_le (mabs hg) hg') h1,
    ae_post (P := fun u => |h u| ≤ h' u) (measurableSet_le (mabs hh) hh') h2] with v k1 k2
  have hT := ker_int_ev hp hg' hh' hgb hhb v
  have hle : ∀ᵐ q ∂wsM, ‖ker g h v q‖ ≤ ker g' h' v q := by
    filter_upwards [k1, k2] with q h3 h4
    unfold ker
    rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h3.1 h4.2 (abs_nonneg _) ((abs_nonneg _).trans h3.1)) (norm_nonneg _)
  have hi : Integrable (ker g h v) wsM := hT.mono' (ker_meas hg hh v).aestronglyMeasurable hle
  refine ⟨hi, ?_⟩
  rw [Qplus_eq_ker hi, Qplus_eq_ker hT, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hT hle

lemma Qplus_add_right {p A B C : ℝ} (hp : 6 < p) {g h h' : Vec3 → ℝ} (hg : Measurable g) (hh : Measurable h) (hh' : Measurable h')
    (hgb : EB p A g) (hhb : EB p B h) (hhb' : EB p C h') (a b : ℝ) (v : Vec3) :
    Qplus g (fun w => a * h w + b * h' w) v = a * Qplus g h v + b * Qplus g h' v := by
  have i1 := ker_int_ev hp hg hh hgb hhb v
  have i2 := ker_int_ev hp hg hh' hgb hhb' v
  have e : ker g (fun w => a * h w + b * h' w) v = fun q => a * ker g h v q + b * ker g h' v q := by
    ext q; unfold ker; ring
  rw [Qplus_eq_ker (by rw [e]; exact (i1.const_mul a).add (i2.const_mul b)), Qplus_eq_ker i1, Qplus_eq_ker i2, e,
    integral_add (i1.const_mul a) (i2.const_mul b), integral_const_mul, integral_const_mul]

lemma nu_mono {p A : ℝ} (hp : 6 < p) {g g' : Vec3 → ℝ} (hg : Measurable g) (hg' : Measurable g') (hb : EB p A g')
    (h : ∀ᵐ v, |g v| ≤ g' v) (v : Vec3) : Integrable (fun w => ‖v - w‖ * g w) volume ∧ |nu g v| ≤ nu g' v := by
  have hT := nu_int hp hg' hb.vb v
  have hle : ∀ᵐ w : Vec3, ‖‖v - w‖ * g w‖ ≤ ‖v - w‖ * g' w := by
    filter_upwards [h] with w hw
    rw [norm_mul, norm_norm, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hw (norm_nonneg _)
  refine ⟨hT.mono' ((by fun_prop : Measurable fun w : Vec3 => ‖v - w‖).mul hg).aestronglyMeasurable hle, ?_⟩
  unfold nu
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hT hle

lemma nu_lin {p A B : ℝ} (hp : 6 < p) {g g' : Vec3 → ℝ} (hg : Measurable g) (hg' : Measurable g')
    (hgb : EB p A g) (hgb' : EB p B g') (a b : ℝ) (v : Vec3) :
    nu (fun w => a * g w + b * g' w) v = a * nu g v + b * nu g' v := by
  unfold nu
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((nu_int hp hg hgb.vb v).const_mul a) ((nu_int hp hg' hgb'.vb v).const_mul b)]
  congr 1; ext w; ring

/-! ### Polynomial weights, uniformly for the box -/

lemma tail_eb (p : ℝ) : EB p 1 (fun v => ang v ^ (-p)) := fun v => by rw [abs_of_pos (tp_pos p v), one_mul]

lemma tail_norm {p : ℝ} : weightedNormVel p (fun v => ang v ^ (-p)) ≤ 1 := by
  have hw : weightedSupENNVel p (fun v => ang v ^ (-p)) ≤ ENNReal.ofReal 1 := (vb_iff zero_le_one).mpr (vb_tail p)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
  rwa [ENNReal.toReal_ofReal zero_le_one] at this

/-- The state with the coordinates `(ρ, u, θ)`. -/
def stOf (q : ℝ × ℝ × ℝ) : State := ⟨q.1, q.2.1, q.2.2⟩

lemma box_eb {p m B : ℝ} (hp : 0 ≤ p) (hm : 0 < m) (hB : 1 ≤ B) : ∃ C ≥ (1 : ℝ), ∀ S : State, S.InBox m B → EB p C S.gas := by
  obtain ⟨K, hK, h⟩ := mx_le hm hB
  obtain ⟨C, hC, h2⟩ := gau_poly (mul_pos two_pos (bet_pos (by linarith : 0 < B))) hp
  refine ⟨max 1 (K * C), le_max_left _ _, fun S hS v => ?_⟩
  have hb := state_box hS
  have h0 : 0 < S.gas v := maxwellian_pos (by linarith [hb.1]) (by linarith [hb.2.2.2.1]) _ v
  rw [abs_of_pos h0]
  calc _ ≤ K * (C * ang v ^ (-p)) := (h _ _ _ hb v).trans (mul_le_mul_of_nonneg_left (h2 v) (by linarith))
    _ = K * C * ang v ^ (-p) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (tp_pos p v).le

lemma gas_pos {m B : ℝ} (hm : 0 < m) {S : State} (hS : S.InBox m B) (v : Vec3) : 0 < S.gas v :=
  maxwellian_pos (by linarith [hS.1]) (by linarith [hS.2.2.2.1]) _ v

lemma gas_meas (S : State) : Measurable S.gas := mx_meas _ _ _

lemma box_nu {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) : ∃ ν > (0 : ℝ), ∀ S : State, S.InBox m B → ∀ v, ν * ang v ≤ nu S.gas v := by
  obtain ⟨C, hC, h⟩ := box_eb (p := p) (by linarith) hm hB
  obtain ⟨ν, hν, h2⟩ := nu_low hp hm hC
  refine ⟨ν, hν, fun S hS => h2 S.gas (gas_meas S) (fun v => (gas_pos hm hS v).le) (h S hS).vb ?_⟩
  have hb := state_box hS
  have := (mx_params (ρ := S.ρ) (θ := S.θ) (by linarith [hb.1]) (by linarith [hb.2.2.2.1]) (S.u • e1)).1
  unfold State.gas; rw [this]; exact hb.1

lemma gas_lip {m B : ℝ} (hm : 0 < m) (hB : 1 ≤ B) : ∃ C ≥ (1 : ℝ), ∀ S S' : State, S.InBox m B → S'.InBox m B → ∀ v,
    |S.gas v - S'.gas v| ≤ C * stateDist S S' * Real.exp (-bet B * ‖v‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := mx_lip hm hB
  refine ⟨C, hC, fun S S' hS hS' v => ?_⟩
  have h1 := h _ _ _ _ _ _ (state_box hS) (state_box hS') v
  rwa [← sub_smul, norm_smul, e1_norm, mul_one, Real.norm_eq_abs] at h1

/-- **The gain term for large velocities**, uniformly for the box. -/
lemma gain_box (H : CitedInputs) {p m B : ℝ} (hp : 6 < p) (hm : 0 < m) (hB : 1 ≤ B) :
    ∃ η > (0 : ℝ), η < 1 / 4 ∧ ∃ R ≥ (1 : ℝ), ∀ S : State, S.InBox m B → ∀ v, R ≤ ‖v‖ →
      2 * Qplus S.gas (fun u => ang u ^ (-p)) v + S.gas v * nu (fun u => ang u ^ (-p)) v ≤
        (1 - 2 * η) * nu S.gas v * ang v ^ (-p) := by
  have hp0 : 0 ≤ p := by linarith
  set T : Vec3 → ℝ := fun u => ang u ^ (-p) with hT
  have hTm : Measurable T := tp_meas p
  have hTe : EB p 1 T := tail_eb p
  have hTn : ∀ v, 0 ≤ T v := fun v => (tp_pos p v).le
  obtain ⟨K, hK, hKb⟩ := box_eb hp0 hm hB
  obtain ⟨ν, hν, hνb⟩ := box_nu hp hm hB
  obtain ⟨Cl, hCl, hlip⟩ := gas_lip hm hB
  obtain ⟨CG, hCG, hG⟩ := gau_poly (bet_pos (by linarith : 0 < B)) hp0
  obtain ⟨CP, hCP, hPP⟩ := Qplus_tail_le H hp
  have hJ := Jp_nonneg p
  have hset : IsCompact (Icc m B ×ˢ Icc (-B) B ×ˢ Icc m B : Set (ℝ × ℝ × ℝ)) := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hbox : ∀ q ∈ (Icc m B ×ˢ Icc (-B) B ×ˢ Icc m B : Set (ℝ × ℝ × ℝ)), (stOf q).InBox m B := by
    rintro ⟨q1, q2, q3⟩ ⟨h1, h2, h3⟩
    exact ⟨h1.1, h1.2, abs_le.mpr ⟨h2.1, h2.2⟩, h3.1, h3.2⟩
  have key : ∃ η > (0 : ℝ), η < 1 / 4 ∧ ∃ R ≥ (1 : ℝ), ∀ q ∈ (Icc m B ×ˢ Icc (-B) B ×ˢ Icc m B : Set (ℝ × ℝ × ℝ)), (stOf q).InBox m B → ∀ v, R ≤ ‖v‖ →
      2 * Qplus (stOf q).gas T v + (stOf q).gas v * nu T v ≤ (1 - 2 * η) * nu (stOf q).gas v * T v := by
    refine hset.induction_on (p := fun s => ∃ η > (0 : ℝ), η < 1 / 4 ∧ ∃ R ≥ (1 : ℝ), ∀ q ∈ s, (stOf q).InBox m B → ∀ v, R ≤ ‖v‖ →
      2 * Qplus (stOf q).gas T v + (stOf q).gas v * nu T v ≤ (1 - 2 * η) * nu (stOf q).gas v * T v) ?_ ?_ ?_ ?_
    · exact ⟨1 / 8, by norm_num, by norm_num, 1, le_rfl, fun q hq => absurd hq (notMem_empty q)⟩
    · rintro s t hst ⟨η, h1, h2, R, h3, h4⟩
      exact ⟨η, h1, h2, R, h3, fun q hq => h4 q (hst hq)⟩
    · rintro s t ⟨η, h1, h2, R, h3, h4⟩ ⟨η', h1', h2', R', h3', h4'⟩
      refine ⟨min η η', lt_min h1 h1', (min_le_left _ _).trans_lt h2, max R R', h3.trans (le_max_left _ _), ?_⟩
      have hmono : ∀ q v, ∀ e, (stOf q).InBox m B → min η η' ≤ e →
          (1 - 2 * e) * nu (stOf q).gas v * T v ≤ (1 - 2 * min η η') * nu (stOf q).gas v * T v := by
        intro q v e hq he
        have h0 : 0 ≤ nu (stOf q).gas v := le_trans (by have := ang_pos v; positivity) (hνb _ hq v)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h0) (hTn v)
      rintro q (hq | hq) hqb v hv
      · exact (h4 q hq hqb v ((le_max_left _ _).trans hv)).trans (hmono q v η hqb (min_le_left _ _))
      · exact (h4' q hq hqb v ((le_max_right _ _).trans hv)).trans (hmono q v η' hqb (min_le_right _ _))
    · intro q₀ hq₀
      have hS₀ := hbox q₀ hq₀
      set S₀ := stOf q₀ with hS₀d
      have hb₀ := state_box hS₀
      obtain ⟨η, R, h1, h2, h3, h4⟩ := lem_gainlarge H.carleman p S₀.ρ S₀.θ (S₀.u • e1) hp (by linarith [hb₀.1]) (by linarith [hb₀.2.2.2.1])
      set c : ℝ := 4 * Jp p + 2 * CP + 1 with hc
      have hc0 : 0 < c := by positivity
      set δ : ℝ := ν * η / (c * Cl * CG) with hδ
      have hδ0 : 0 < δ := by positivity
      have hcont : Continuous fun q : ℝ × ℝ × ℝ => stateDist (stOf q) S₀ := by unfold stateDist stOf; fun_prop
      have hnear : {q : ℝ × ℝ × ℝ | stateDist (stOf q) S₀ < δ} ∈ 𝓝 q₀ := by
        refine hcont.continuousAt.preimage_mem_nhds (Iio_mem_nhds ?_)
        rw [← hS₀d]; unfold stateDist; simpa using hδ0
      refine ⟨_, inter_mem_nhdsWithin _ hnear, η / 2, by linarith, by linarith, R, h3, ?_⟩
      rintro q ⟨hq, hqδ⟩ _ v hv
      have hS := hbox q hq
      set S := stOf q with hSd
      have hqδ' : stateDist S S₀ < δ := hqδ
      have hsd0 : 0 ≤ stateDist S S₀ := by unfold stateDist; positivity
      set δ₀ : ℝ := Cl * stateDist S S₀ * CG with hδ₀
      have hδ₀0 : 0 ≤ δ₀ := by positivity
      have hcδ : c * δ₀ ≤ ν * η := by
        have k1 : δ₀ ≤ Cl * δ * CG := by rw [hδ₀]; gcongr
        have k2 : c * (Cl * δ * CG) = ν * η := by rw [hδ]; field_simp
        rw [← k2]; exact mul_le_mul_of_nonneg_left k1 hc0.le
      set Δ : Vec3 → ℝ := fun w => S.gas w - S₀.gas w with hΔ
      have hΔm : Measurable Δ := (gas_meas S).sub (gas_meas S₀)
      have hΔe : EB p δ₀ Δ := fun w => by
        refine (hlip S S₀ hS hS₀ w).trans ?_
        calc _ ≤ Cl * stateDist S S₀ * (CG * ang w ^ (-p)) := mul_le_mul_of_nonneg_left (hG w) (by positivity)
          _ = _ := by rw [hδ₀]; ring
      have hav := ang_pos v
      have hTv := hTn v
      have g1 := h4 T hTm hTn (lt_of_le_of_lt ((vb_iff zero_le_one).mpr (vb_tail p)) ENNReal.ofReal_lt_top) v hv
      have hν0 := hνb S₀ hS₀ v
      have hνS := hνb S hS v
      have hν00 : 0 ≤ nu S₀.gas v := le_trans (by positivity) hν0
      have g2 : 2 * Qplus S₀.gas T v + S₀.gas v * nu T v ≤ (1 - 2 * η) * nu S₀.gas v * T v := by
        have k1 : ang v ^ p * (2 * Qplus S₀.gas T v + S₀.gas v * nu T v) ≤ (1 - 2 * η) * nu S₀.gas v := by
          refine g1.trans ?_
          exact mul_le_of_le_one_right (mul_nonneg (by linarith) hν00) tail_norm
        have hpos := Real.rpow_pos_of_pos hav p
        change _ ≤ (1 - 2 * η) * nu S₀.gas v * ang v ^ (-p)
        rw [Real.rpow_neg hav.le, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]; exact k1
      have g3 : Qplus S.gas T v = Qplus S₀.gas T v + Qplus Δ T v := by
        have k1 := Qplus_add_right hp hTm (gas_meas S₀) hΔm hTe (hKb S₀ hS₀) hΔe 1 1 v
        rw [one_mul, one_mul, Qplus_symm T, Qplus_symm T, Qplus_symm T] at k1
        rw [← k1]; congr 1; ext w; rw [hΔ]; ring
      have g4 : |Qplus Δ T v| ≤ δ₀ * (CP * (ang v * T v)) := by
        have k1 := Qplus_le_ev hp hΔm hTm hΔe hTe v
        rw [mul_one] at k1
        exact k1.trans (mul_le_mul_of_nonneg_left (hPP v) hδ₀0)
      have g5 : |nu T v| ≤ 2 * Jp p * ang v := by have := nu_le hp hTe.vb v; rwa [mul_one] at this
      have g6 : |nu Δ v| ≤ 2 * Jp p * δ₀ * ang v := nu_le hp hΔe.vb v
      have g7 : nu S.gas v = nu S₀.gas v + nu Δ v := by
        have k1 := nu_lin hp (gas_meas S₀) hΔm (hKb S₀ hS₀) hΔe 1 1 v
        rw [one_mul, one_mul] at k1
        rw [← k1]; congr 1; ext w; rw [hΔ]; ring
      have g8 : S.gas v * nu T v ≤ S₀.gas v * nu T v + δ₀ * T v * (2 * Jp p * ang v) := by
        have k1 : (S.gas v - S₀.gas v) * nu T v ≤ δ₀ * T v * (2 * Jp p * ang v) := by
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          exact mul_le_mul (hΔe v) g5 (abs_nonneg _) (by positivity)
        linarith
      have g9 : (1 - 2 * η) * nu S₀.gas v * T v ≤ (1 - 2 * η) * nu S.gas v * T v + 2 * Jp p * δ₀ * ang v * T v := by
        have k1 : nu S₀.gas v ≤ nu S.gas v + 2 * Jp p * δ₀ * ang v := by rw [g7]; linarith [(abs_le.mp g6).1]
        have k2 : (1 - 2 * η) * nu S₀.gas v ≤ (1 - 2 * η) * nu S.gas v + 2 * Jp p * δ₀ * ang v := by
          have k3 := mul_le_mul_of_nonneg_left k1 (by linarith : 0 ≤ 1 - 2 * η)
          have k4 : (1 - 2 * η) * (2 * Jp p * δ₀ * ang v) ≤ 2 * Jp p * δ₀ * ang v :=
            mul_le_of_le_one_left (by positivity) (by linarith)
          linarith
        have := mul_le_mul_of_nonneg_right k2 hTv
        linarith
      have g10 : c * δ₀ * (ang v * T v) ≤ η * nu S.gas v * T v := by
        calc _ ≤ ν * η * (ang v * T v) := mul_le_mul_of_nonneg_right hcδ (by positivity)
          _ = η * (ν * ang v) * T v := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hνS h1.le) hTv
      have g11 : c * δ₀ * (ang v * T v) = 2 * Jp p * δ₀ * ang v * T v + δ₀ * T v * (2 * Jp p * ang v) +
          2 * (δ₀ * (CP * (ang v * T v))) + δ₀ * (ang v * T v) := by rw [hc]; ring
      have g12 : 0 ≤ δ₀ * (ang v * T v) := by positivity
      have g13 := (abs_le.mp g4).2
      have g14 : (1 - 2 * (η / 2)) * nu S.gas v * T v = (1 - 2 * η) * nu S.gas v * T v + η * nu S.gas v * T v := by ring
      rw [g14, g3]
      linarith
  obtain ⟨η, h1, h2, R, h3, h4⟩ := key
  refine ⟨η, h1, h2, R, h3, fun S hS v hv => ?_⟩
  have h5 := h4 (S.ρ, S.u, S.θ) ⟨⟨hS.1, hS.2.1⟩, ⟨(abs_le.mp hS.2.2.1).1, (abs_le.mp hS.2.2.1).2⟩, ⟨hS.2.2.2.1, hS.2.2.2.2⟩⟩ hS v hv
  exact h5

/-! ### Gaussian weights -/

/-- The Gaussian weight. -/
noncomputable def Gw (β : ℝ) (v : Vec3) : ℝ := Real.exp (-β * ‖v‖ ^ 2)

lemma Gw_pos (β : ℝ) (v : Vec3) : 0 < Gw β v := Real.exp_pos _

lemma Gw_meas (β : ℝ) : Measurable (Gw β) := by unfold Gw; fun_prop

lemma sphere_avg {β : ℝ} (hβ : 0 < β) (v w : Vec3) (h1 : v ≠ w) (h2 : v + w ≠ 0) :
    ∫⁻ σ : Sphere2, ENNReal.ofReal (‖v - w‖ * Gw β (vPost v w σ.1)) ∂sphereProb ≤
      ENNReal.ofReal (1 / (β * ‖v + w‖)) := by
  have ha : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h1)
  have hb : 0 < ‖v + w‖ := norm_pos_iff.mpr h2
  set V : Vec3 := (‖v - w‖ / 2) • (v + w) with hV
  have hVn : ‖V‖ = ‖v - w‖ * ‖v + w‖ / 2 := by
    rw [hV, norm_smul, Real.norm_of_nonneg (by positivity)]; ring
  have hV0 : 0 < ‖V‖ := by rw [hVn]; positivity
  have hVne : V ≠ 0 := norm_pos_iff.mp hV0
  set A : ℝ := (‖v + w‖ ^ 2 + ‖v - w‖ ^ 2) / 4 with hA
  have hAV : ‖V‖ ≤ A := by rw [hVn, hA]; nlinarith [sq_nonneg (‖v + w‖ - ‖v - w‖)]
  have hpost : ∀ σ : Sphere2, ‖vPost v w σ.1‖ ^ 2 = A + inner ℝ V σ.1 := by
    intro σ
    have hσ : ‖σ.1‖ = 1 := by simp [Sphere2]
    unfold vPost
    rw [norm_add_sq_real, norm_smul, norm_smul, hσ, inner_smul_left, inner_smul_right, hV, inner_smul_left,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hA]
    simp only [conj_trivial]
    ring
  set F : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (‖v - w‖ * Real.exp (-β * (A + s))) with hF
  have hFm : Measurable F := by unfold F; fun_prop
  have e1 : ∫⁻ σ : Sphere2, ENNReal.ofReal (‖v - w‖ * Gw β (vPost v w σ.1)) ∂sphereProb =
      (sphereArea univ)⁻¹ * ∫⁻ σ : Sphere2, F (inner ℝ V σ.1) ∂sphereArea := by
    unfold sphereProb
    rw [lintegral_smul_measure, smul_eq_mul]
    congr 1
    refine lintegral_congr fun σ => ?_
    rw [hF]; unfold Gw; rw [hpost σ]
  have e2 : ∫⁻ s in Ioo (-‖V‖) ‖V‖, F s ≤ ENNReal.ofReal (‖v - w‖ / β) := by
    have k1 : ∫⁻ s in Ioo (-‖V‖) ‖V‖, F s ≤ ∫⁻ s, (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (‖v - w‖ * Real.exp (-β * u))) (s + ‖V‖) := by
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_mono fun s => ?_
      by_cases hs : s ∈ Ioo (-‖V‖) ‖V‖
      · have hs' : s + ‖V‖ ∈ Ioi (0 : ℝ) := by have := hs.1; exact (by linarith : (0 : ℝ) < s + ‖V‖)
        rw [indicator_of_mem hs, indicator_of_mem hs']
        refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha.le)
        nlinarith
      · rw [indicator_of_notMem hs]; exact bot_le
    refine k1.trans (le_of_eq ?_)
    rw [lintegral_add_right_eq_self (fun u => (Ioi (0 : ℝ)).indicator (fun u => ENNReal.ofReal (‖v - w‖ * Real.exp (-β * u))) u) ‖V‖,
      lintegral_indicator measurableSet_Ioi]
    simp_rw [ENNReal.ofReal_mul ha.le]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_exp_neg_mul_Ioi hβ, ← ENNReal.ofReal_mul ha.le]
    congr 1; ring
  rw [e1, sphere_dot_uniform V hVne F hFm, sphereArea_univ_eq, ← ENNReal.ofReal_inv_of_pos (by positivity)]
  calc _ ≤ ENNReal.ofReal (4 * Real.pi)⁻¹ * (ENNReal.ofReal (2 * Real.pi / ‖V‖) * ENNReal.ofReal (‖v - w‖ / β)) := by gcongr
    _ = ENNReal.ofReal (1 / (β * ‖v + w‖)) := by
      have hpi := Real.pi_pos
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), hVn]
      congr 1; field_simp; ring

/-- The gain term with two Gaussians. -/
lemma gau_gain {β : ℝ} (hβ : 0 < β) : ∃ C > (0 : ℝ), ∀ v : Vec3, Qplus (Gw (2 * β)) (Gw β) v ≤ C * Gw β v := by
  have hGi : Integrable (Gw β) volume := integrable_exp_neg_mul_sq_vec3 hβ
  set I : ℝ := ∫ w, Gw β w with hI
  have hI0 : 0 ≤ I := integral_nonneg fun w => (Gw_pos β w).le
  have hIl : ∫⁻ w, ENNReal.ofReal (Gw β w) = ENNReal.ofReal I :=
    (ofReal_integral_eq_lintegral_ofReal hGi (Eventually.of_forall fun w => (Gw_pos β w).le)).symm
  refine ⟨(1 / β) * (I + 2 * Real.pi) , by have := Real.pi_pos; positivity, fun v => ?_⟩
  set C : ℝ := (1 / β) * (I + 2 * Real.pi) with hC
  have hC0 : 0 < C := by have := Real.pi_pos; positivity
  have key : QplusENN (Gw (2 * β)) (Gw β) v ≤ ENNReal.ofReal (C * Gw β v) := by
    have k1 : ∀ w : Vec3, ∀ σ : Sphere2, ‖v - w‖ * (Gw (2 * β) (vPost v w σ.1) * Gw β (wPost v w σ.1)) =
        (Gw β v * Gw β w) * (‖v - w‖ * Gw β (vPost v w σ.1)) := by
      intro w σ
      have h1 := norm_sq_vPost_add_wPost v w σ
      have h2 : Gw (2 * β) (vPost v w σ.1) * Gw β (wPost v w σ.1) = Gw β v * Gw β w * Gw β (vPost v w σ.1) := by
        unfold Gw
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1; linear_combination (-β) * h1
      rw [h2]; ring
    unfold QplusENN
    simp_rw [k1]
    set ind : Vec3 → ℝ≥0∞ := (Metric.closedBall (0 : Vec3) 1).indicator (fun u => (ENNReal.ofReal ‖0 - u‖)⁻¹) with hind
    have hindm : Measurable ind := by
      refine Measurable.indicator ?_ Metric.isClosed_closedBall.measurableSet
      fun_prop
    have k2 : ∀ᵐ w : Vec3, ∫⁻ σ : Sphere2, ENNReal.ofReal ((Gw β v * Gw β w) * (‖v - w‖ * Gw β (vPost v w σ.1))) ∂sphereProb ≤
        ENNReal.ofReal (Gw β v * (1 / β)) * (ENNReal.ofReal (Gw β w) + ind (w + v)) := by
      have h1 : ∀ᵐ w : Vec3, w ≠ v := by simp [ae_iff]
      have h2 : ∀ᵐ w : Vec3, w ≠ -v := by simp [ae_iff]
      filter_upwards [h1, h2] with w hw1 hw2
      have hvw : v + w ≠ 0 := fun h => hw2 (by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h)
      have hgg : 0 ≤ Gw β v * Gw β w := mul_nonneg (Gw_pos β v).le (Gw_pos β w).le
      simp_rw [ENNReal.ofReal_mul hgg]
      have hm : Measurable (fun σ : Sphere2 => ENNReal.ofReal (‖v - w‖ * Gw β (vPost v w σ.1))) := by
        unfold Gw vPost; fun_prop
      rw [lintegral_const_mul _ hm]
      refine (mul_le_mul_right (sphere_avg hβ v w (Ne.symm hw1) hvw) _).trans ?_
      have hp : 0 < ‖v + w‖ := norm_pos_iff.mpr hvw
      rw [← ENNReal.ofReal_mul hgg]
      by_cases hb : ‖v + w‖ ≤ 1
      · have hmem : w + v ∈ Metric.closedBall (0 : Vec3) 1 := by rw [mem_closedBall_zero_iff, add_comm]; exact hb
        have e1 : ind (w + v) = ENNReal.ofReal (‖v + w‖)⁻¹ := by
          rw [hind, indicator_of_mem hmem, zero_sub, norm_neg, add_comm w v, ENNReal.ofReal_inv_of_pos hp]
        rw [e1, ← ENNReal.ofReal_add (Gw_pos β w).le (by positivity), ← ENNReal.ofReal_mul (by have := Gw_pos β v; positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hw1' : Gw β w ≤ 1 := by unfold Gw; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖w‖])
        have hgv := Gw_pos β v
        have hgw := Gw_pos β w
        calc _ = Gw β v * (1 / β) * (Gw β w * (‖v + w‖)⁻¹) := by field_simp
          _ ≤ Gw β v * (1 / β) * (1 * (‖v + w‖)⁻¹) := by gcongr
          _ ≤ _ := by gcongr; linarith
      · push Not at hb
        refine le_trans ?_ (mul_le_mul_right (le_add_right le_rfl) _)
        have hgv := Gw_pos β v
        have hgw := Gw_pos β w
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        calc _ = Gw β v * (1 / β) * Gw β w * (1 / ‖v + w‖) := by field_simp
          _ ≤ Gw β v * (1 / β) * Gw β w * 1 := by
            gcongr; rw [div_le_one hp]; exact hb.le
          _ = _ := by ring
    refine (lintegral_mono_ae k2).trans ?_
    have hm1 : Measurable (fun w : Vec3 => ENNReal.ofReal (Gw β w)) := (Gw_meas β).ennreal_ofReal
    have hm2 : Measurable (fun w : Vec3 => ENNReal.ofReal (Gw β w) + ind (w + v)) :=
      hm1.add (hindm.comp (measurable_id.add_const v))
    rw [lintegral_const_mul _ hm2, lintegral_add_left hm1, hIl,
      lintegral_add_right_eq_self (fun u => ind u) v, hind, lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    have k3 := lintegral_ball_inv_norm_le (0 : Vec3) (zero_le_one)
    refine (mul_le_mul_right (add_le_add_right k3 _) _).trans ?_
    have hgv := Gw_pos β v
    have hpi := Real.pi_pos
    rw [← ENNReal.ofReal_add hI0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hC]; ring
  have hfin : QplusENN (Gw (2 * β)) (Gw β) v < ⊤ := lt_of_le_of_lt key ENNReal.ofReal_lt_top
  rw [Qplus_eq_toReal_QplusENN (Gw_meas _) (Gw_meas _) (fun v => (Gw_pos _ v).le) (fun v => (Gw_pos _ v).le) hfin]
  exact ENNReal.toReal_le_of_le_ofReal (by have := Gw_pos β v; positivity) key

/-- `Q⁺(G, G) = G ν_G` for a Gaussian. -/
lemma gau_self (β : ℝ) (v : Vec3) : Qplus (Gw β) (Gw β) v = Gw β v * nu (Gw β) v := by
  unfold Qplus nu
  rw [← integral_const_mul]
  congr 1; ext w
  have h : ∀ σ : Sphere2, ‖v - w‖ * (Gw β (vPost v w σ.1) * Gw β (wPost v w σ.1)) = Gw β v * (‖v - w‖ * Gw β w) := by
    intro σ
    have h1 := norm_sq_vPost_add_wPost v w σ
    have h2 : Gw β (vPost v w σ.1) * Gw β (wPost v w σ.1) = Gw β v * Gw β w := by
      unfold Gw
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; linear_combination (-β) * h1
    rw [h2]; ring
  simp_rw [h]
  rw [integral_const, probReal_univ, one_smul]

end GasFollowsEuler.LayerAux
