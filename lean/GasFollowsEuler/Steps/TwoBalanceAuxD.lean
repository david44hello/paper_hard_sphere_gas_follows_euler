-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.TwoPoint

public import GasFollowsEuler.Steps.EntropyCrude

public import GasFollowsEuler.Steps.LayerAux1

public import GasFollowsEuler.Steps.TwoBalanceAuxC

@[expose] public section

/-!
# Helper lemmas for the balance of the entropy (Section 10.4): admissible references, with the time moved
-/

namespace GasFollowsEuler

namespace TwoBal

open MeasureTheory Set Filter BoltzmannRelaxation EntAux

open scoped ENNReal Topology

variable {c : RefList} {δ₁ ε p t₀ T x₀ : ℝ} {J : Set ℝ} {R : Ref} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} {y : ℝ → ℝ → ℝ}

/-- The mass coordinate with the time moved. -/
lemma coord_shift (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y) :
    IsMassCoord 1 x₀ (Icc 1 (T - t₀ + 1)) (fun t => f (t + (t₀ - 1))) (fun t => y (t + (t₀ - 1))) := by
  have hm : ∀ t ∈ Icc 1 (T - t₀ + 1), t + (t₀ - 1) ∈ Icc t₀ T := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h1 : (1 : ℝ) + (t₀ - 1) = t₀ := by ring
  refine ⟨by simp only [h1]; exact hy.base, fun t ht => hy.space _ (hm t ht), ?_, ?_⟩
  · filter_upwards [hy.time] with x hx t ht
    have h2 := hx _ (hm t ht)
    have h3 := intervalIntegral.integral_comp_add_right (a := 1) (b := t) (fun s => massFlux fun v => f s (x, v)) (t₀ - 1)
    rw [h1] at h3
    simp only [h1]
    rw [h2, h3]
  · exact hy.cont.comp (f := fun q : ℝ × ℝ => (q.1 + (t₀ - 1), q.2)) (by fun_prop) fun q hq => ⟨hm _ hq.1, mem_univ _⟩

/-- An admissible reference and a solution on a compact time interval are a setting of Part I, with the time moved. -/
lemma adm_setting (hc : c.Good) (hR : IsAdmRef c δ₁ ε J R) (hp : 6 < p) (hT : t₀ ≤ T) (hJ : Icc t₀ T ⊆ J)
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y) :
    ∃ (c' : RefConst) (A r : ℝ → ℝ → ℝ) (W : ℝ), Ctx c' p W 1 (T - t₀ + 1) x₀ (R.shift (t₀ - 1)) A r
      (fun t => f (t + (t₀ - 1))) f₀ (fun t => y (t + (t₀ - 1))) := by
  obtain ⟨c', hc', A, r, hF⟩ := hR.exists_isRef hc hT hJ
  obtain ⟨W, hW⟩ := hf.bounded T ⟨hT, le_rfl⟩
  have h1 := LayerAux.sol_tshift hf (1 - t₀)
  rw [show t₀ + (1 - t₀) = 1 by ring, show T + (1 - t₀) = T - t₀ + 1 by ring] at h1
  have h2 : (fun t => f (t - (1 - t₀))) = fun t => f (t + (t₀ - 1)) := by
    funext t; congr 1; ring
  rw [h2] at h1
  refine ⟨c', A, r, max W 1, hc', hp, le_max_right _ _, le_rfl, by linarith, hF, h1, fun t ht => ?_, coord_shift hy⟩
  exact (hW _ ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))

lemma totalProd_shift (f : ℝ → Phase → ℝ) (σ s t : ℝ) : totalProd (fun r => f (r + σ)) s t = totalProd f (s + σ) (t + σ) := by
  unfold totalProd
  have h1 := (measurePreserving_add_right (volume : Measure ℝ) σ).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight σ).measurableEmbedding (fun r => ∫⁻ x : ℝ, entProd (fun v => f r (x, v))) (Icc (s + σ) (t + σ))
  rw [← h1]
  congr 2
  ext r; simp

/-- The crude bound for an admissible reference. -/
lemma crude (hc : c.Good) (hR : IsAdmRef c δ₁ ε J R) (hp : 6 < p) (hT : t₀ ≤ T) (hJ : Icc t₀ T ⊆ J)
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y) (h0 : weightedEnt R y f t₀ < ⊤) :
    ∃ K ≥ (1 : ℝ), (∀ t ∈ Icc t₀ T, weightedEnt R y f t ≤ ENNReal.ofReal K) ∧ totalProd f t₀ T ≤ ENNReal.ofReal K ∧
      ∀ s t, t₀ ≤ s → s ≤ t → t ≤ T → weightedEnt R y f t ≤ weightedEnt R y f s + ENNReal.ofReal (K * (t - s)) := by
  obtain ⟨c', A, r, W, h⟩ := adm_setting hc hR hp hT hJ hf hy
  set σ := t₀ - 1 with hσ
  have hEs : ∀ t, weightedEnt (R.shift σ) (fun t => y (t + σ)) (fun t => f (t + σ)) t = weightedEnt R y f (t + σ) := fun t => rfl
  have hE1 : weightedEnt (R.shift σ) (fun t => y (t + σ)) (fun t => f (t + σ)) 1 < ⊤ := by
    rw [hEs, show 1 + σ = t₀ by rw [hσ]; ring]; exact h0
  obtain ⟨⟨M, hM0, hM⟩, hD⟩ := prod_finite h hE1
  obtain ⟨C, hC, hcr⟩ := entropy_crude h.good h.hp h.hW
  obtain ⟨-, hstep⟩ := hcr 1 _ x₀ _ A r _ f₀ _ h.ht₀ h.hT h.ref h.sol h.norm h.coord hE1
  rw [totalProd_shift, show 1 + σ = t₀ by rw [hσ]; ring, show T - t₀ + 1 + σ = T by rw [hσ]; ring] at hD
  have hM' : ∀ t ∈ Icc t₀ T, weightedEnt R y f t ≤ ENNReal.ofReal M := by
    intro t ht
    have := hM (t - σ) ⟨by rw [hσ]; linarith [ht.1], by rw [hσ]; linarith [ht.2]⟩
    rwa [hEs, sub_add_cancel] at this
  set D := (totalProd f t₀ T).toReal with hDd
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hCM : 0 ≤ C * (1 + M) := by positivity
  refine ⟨1 + M + D + C * (1 + M), by linarith, fun t ht => (hM' t ht).trans (ENNReal.ofReal_le_ofReal (by linarith)), ?_, ?_⟩
  · rw [← ENNReal.ofReal_toReal hD.ne]; exact ENNReal.ofReal_le_ofReal (by linarith)
  · intro s t hs hst ht
    rcases le_total t (s + 1) with h1 | h1
    · have h2 := hstep (s - σ) (t - σ) (by rw [hσ]; linarith) (by linarith) (by linarith) (by rw [hσ]; linarith)
      rw [hEs, hEs, sub_add_cancel, sub_add_cancel] at h2
      refine (le_self_add.trans h2).trans (add_le_add le_rfl ?_)
      have h3 : 1 + weightedEnt R y f s ≤ ENNReal.ofReal (1 + M) := by
        rw [ENNReal.ofReal_add zero_le_one hM0, ENNReal.ofReal_one]
        exact add_le_add le_rfl (hM' s ⟨hs, hst.trans ht⟩)
      refine (mul_le_mul' le_rfl h3).trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith) (by linarith))]
      apply ENNReal.ofReal_le_ofReal
      have h4 : 0 ≤ t - s := by linarith
      have h5 : 0 ≤ (1 + M + D) * (t - s) := by positivity
      nlinarith
    · refine (hM' t ⟨hs.trans hst, ht⟩).trans (le_add_left (ENNReal.ofReal_le_ofReal ?_))
      have h4 : 1 ≤ t - s := by linarith
      nlinarith

/-- `𝗋_*` is not negative. -/
lemma rs_nonneg (hR : IsAdmRef c δ₁ ε J R) {t : ℝ} (ht : t ∈ J) (y' : ℝ) : 0 ≤ R.rs ε t y' :=
  add_nonneg (R.rr_nonneg _ _) (mul_nonneg (hR.a_nonneg t ht y') (slopeA_pos hR.ε_pos t).le)

/-- The correction satisfies the bounds in the limit of large cut-offs. -/
lemma cbr_adm (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄) {δ₂ : ℝ}
    (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) (hR : IsAdmRef c δ₁ ε J R) (hJ : Icc t₀ T ⊆ J) {c' : RefConst} {A r : ℝ → ℝ → ℝ} {W : ℝ}
    (h : Ctx c' p W 1 (T - t₀ + 1) x₀ (R.shift (t₀ - 1)) A r (fun t => f (t + (t₀ - 1))) f₀ (fun t => y (t + (t₀ - 1)))) :
    ∃ K₀ ≥ (0 : ℝ), ∃ K, CBR (R.shift (t₀ - 1)) (fun t y' => K₀ * (A t y' + r t y')) 1 (T - t₀ + 1) χ₁ χ₄
      (fun t => δ₂ * radR c.b ε (t + (t₀ - 1))) K := by
  obtain ⟨C, hC, hb⟩ := phiII_bounds hc h₁ h₄ hδ
  set σ := t₀ - 1 with hσ
  have hc'C := h.good.one_le_C
  have hε := hR.ε_pos
  have hbpos : 0 < c.b := by unfold RefList.b; linarith [hc.ϖ_pos]
  have hm : ∀ t ∈ Icc 1 (T - t₀ + 1), t + σ ∈ J := fun t ht =>
    hJ ⟨by rw [hσ]; linarith [ht.1], by rw [hσ]; linarith [ht.2]⟩
  set Rm : ℝ := (ε⁻¹ + |T|) ^ c.b with hRm
  have hRm0 : 0 ≤ Rm := by positivity
  have hrad : ∀ t ∈ Icc 1 (T - t₀ + 1), 0 ≤ radR c.b ε (t + σ) ∧ radR c.b ε (t + σ) ≤ Rm := by
    intro t ht
    have h0 : 0 ≤ t + σ := hR.nonneg _ (hm t ht)
    have h2 : t + σ ≤ |T| := le_trans (by rw [hσ]; linarith [ht.2]) (le_abs_self T)
    unfold radR
    exact ⟨by positivity, Real.rpow_le_rpow (by positivity) (by linarith) hbpos.le⟩
  have hmin : ∀ t ∈ Icc 1 (T - t₀ + 1), ∀ v : Vec3, 0 ≤ min (ang v) (radR c.b ε (t + σ)) ^ 3 ∧
      min (ang v) (radR c.b ε (t + σ)) ^ 3 ≤ Rm ^ 3 := by
    intro t ht v
    have h1 := hrad t ht
    have h2 : 0 ≤ min (ang v) (radR c.b ε (t + σ)) := le_min (ang_pos v).le h1.1
    exact ⟨by positivity, pow_le_pow_left₀ h2 ((min_le_right _ _).trans h1.2) 3⟩
  set K₀ : ℝ := C * Rm ^ 3 * (c'.C ^ 2 + 1 + c'.C) with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  have hA : ∀ t ∈ Icc 1 (T - t₀ + 1), ∀ y', 0 ≤ A t y' ∧ A t y' ≤ c'.C := fun t ht y' =>
    ⟨h.ref.A_nonneg t ht y', (h.ref.A_le t ht y').trans (div_le_self (by linarith) ht.1)⟩
  have hr : ∀ t ∈ Icc 1 (T - t₀ + 1), ∀ y', 0 ≤ r t y' ∧ r t y' ≤ c'.C := fun t ht y' =>
    ⟨r_nonneg h.ref ht y', h.ref.r_le t ht y'⟩
  have ha : ∀ t ∈ Icc 1 (T - t₀ + 1), ∀ y', 0 ≤ R.a (t + σ) y' ∧ R.a (t + σ) y' ≤ c'.C * A t y' := by
    intro t ht y'
    refine ⟨hR.a_nonneg _ (hm t ht) y', ?_⟩
    have h1 := h.ref.slopes t ht y'
    have h2 : (R.shift σ).a t y' = R.a (t + σ) y' := rfl
    rw [h2] at h1
    linarith [le_abs_self (R.a (t + σ) y'), abs_nonneg (deriv ((R.shift σ).τ t) y'), abs_nonneg ((R.shift σ).b t y')]
  have hrr : ∀ t ∈ Icc 1 (T - t₀ + 1), ∀ y', R.rr (t + σ) y' ≤ (c'.C ^ 2 + 1) * r t y' := by
    intro t ht y'
    have h1 := h.ref.r_lower t ht y'
    have h2 := (R.shift_derivs σ t y').2.2.2
    rw [← h2]
    have h3 : (R.shift σ).a t y' ^ 2 ≤ c'.C ^ 2 * A t y' ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (ha t ht y').1 (ha t ht y').2 2
    have h4 : A t y' ^ 2 ≤ r t y' := by
      linarith [abs_nonneg ((R.shift σ).r₀ t y'), Ref.second_nonneg' (R.shift σ).τ t y', Ref.second_nonneg' (R.shift σ).u t y',
        Ref.second_nonneg' (R.shift σ).θ t y']
    have h5 : Ref.second (R.shift σ).τ t y' + Ref.second (R.shift σ).u t y' + Ref.second (R.shift σ).θ t y' ≤ r t y' := by
      linarith [abs_nonneg ((R.shift σ).r₀ t y'), sq_nonneg (A t y')]
    unfold Ref.rr
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg c'.C)
    linarith
  -- three bounds by the weight
  have k0 : 0 ≤ C * Rm ^ 3 := by positivity
  have e1 : ∀ t ∈ Icc 1 (T - t₀ + 1), ∀ y' (v : Vec3), C * R.a (t + σ) y' * min (ang v) (radR c.b ε (t + σ)) ^ 3 ≤
      K₀ * (A t y' + r t y') := by
    intro t ht y' v
    have hA' := (hA t ht y').1
    have hr' := (hr t ht y').1
    calc _ ≤ C * (c'.C * A t y') * Rm ^ 3 := mul_le_mul (mul_le_mul_of_nonneg_left (ha t ht y').2 (by linarith)) (hmin t ht v).2
          (hmin t ht v).1 (by positivity)
      _ = C * Rm ^ 3 * (c'.C * A t y') := by ring
      _ ≤ C * Rm ^ 3 * ((c'.C ^ 2 + 1 + c'.C) * (A t y' + r t y')) := by
          refine mul_le_mul_of_nonneg_left ?_ k0
          have : 0 ≤ (c'.C ^ 2 + 1) * A t y' := by positivity
          have : 0 ≤ (c'.C ^ 2 + 1 + c'.C) * r t y' := by positivity
          nlinarith
      _ = _ := by rw [hK₀]; ring
  have e2 : ∀ t ∈ Icc 1 (T - t₀ + 1), ∀ y' (v : Vec3), C * R.rs ε (t + σ) y' * min (ang v) (radR c.b ε (t + σ)) ^ 3 ≤
      K₀ * (A t y' + r t y') := by
    intro t ht y' v
    have hA' := (hA t ht y').1
    have hr' := (hr t ht y').1
    have h1 : R.rs ε (t + σ) y' ≤ (c'.C ^ 2 + 1) * r t y' + c'.C * A t y' := by
      unfold Ref.rs
      have h2 := (slopeA_le hε (t + σ)).trans hR.ε_le
      have h3 : R.a (t + σ) y' * slopeA ε (t + σ) ≤ R.a (t + σ) y' := mul_le_of_le_one_right (ha t ht y').1 h2
      linarith [hrr t ht y', (ha t ht y').2]
    calc _ ≤ C * ((c'.C ^ 2 + 1) * r t y' + c'.C * A t y') * Rm ^ 3 :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (by linarith)) (hmin t ht v).2 (hmin t ht v).1 (by positivity)
      _ = C * Rm ^ 3 * ((c'.C ^ 2 + 1) * r t y' + c'.C * A t y') := by ring
      _ ≤ C * Rm ^ 3 * ((c'.C ^ 2 + 1 + c'.C) * (A t y' + r t y')) := by
          refine mul_le_mul_of_nonneg_left ?_ k0
          have : 0 ≤ (c'.C ^ 2 + 1) * A t y' := by positivity
          have : 0 ≤ c'.C * r t y' := by positivity
          nlinarith
      _ = _ := by rw [hK₀]; ring
  have e3 : ∀ t ∈ Icc 1 (T - t₀ + 1), ∀ y' (v : Vec3), C * R.rr (t + σ) y' * min (ang v) (radR c.b ε (t + σ)) ^ 3 ≤
      K₀ * (A t y' + r t y') := by
    intro t ht y' v
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith)) (hmin t ht v).1) (e2 t ht y' v)
    exact le_add_of_nonneg_right (mul_nonneg (ha t ht y').1 (slopeA_pos hε _).le)
  have hcor : ∀ t y' (v : Vec3), corR (R.shift σ) χ₁ χ₄ (fun t => δ₂ * radR c.b ε (t + σ)) t y' v =
      phiII R χ₁ χ₄ δ₂ c.b ε (t + σ) y' v := fun t y' v => rfl
  have hd : ∀ t y' (v : Vec3), deriv (fun s => corR (R.shift σ) χ₁ χ₄ (fun t => δ₂ * radR c.b ε (t + σ)) s y' v) t =
      deriv (fun s => phiII R χ₁ χ₄ δ₂ c.b ε s y' v) (t + σ) := fun t y' v =>
    deriv_comp_add_const (fun s => phiII R χ₁ χ₄ δ₂ c.b ε s y' v) σ t
  refine ⟨K₀, hK₀0, K₀ * (2 * c'.C), h₁.smooth.continuous, h₄.smooth.continuous, ?_, by positivity, fun t ht y' => ?_,
    fun t ht y' => ?_, fun t ht y' v => ?_, fun t ht y' v => ?_, fun t ht y' v => ?_, fun t ht y' v => ?_⟩
  · unfold radR; fun_prop
  · exact mul_nonneg hK₀0 (add_nonneg (hA t ht y').1 (hr t ht y').1)
  · refine mul_le_mul_of_nonneg_left ?_ hK₀0
    linarith [(hA t ht y').2, (hr t ht y').2]
  · have h1 := (hb ε R (t + σ) y' (hR.admAt hc (hm t ht) y')).1 v
    exact ContDiffAt.comp (g := fun q : ℝ × ℝ => phiII R χ₁ χ₄ δ₂ c.b ε q.1 q.2 v)
      (f := fun q : ℝ × ℝ => ((q.1 + σ, q.2) : ℝ × ℝ)) (t, y') h1 (by fun_prop)
  · rw [hcor]
    exact ((hb ε R (t + σ) y' (hR.admAt hc (hm t ht) y')).2.1 v).trans (e1 t ht y' v)
  · rw [hd]
    exact ((hb ε R (t + σ) y' (hR.admAt hc (hm t ht) y')).2.2.2.1 v).trans (e2 t ht y' v)
  · exact ((hb ε R (t + σ) y' (hR.admAt hc (hm t ht) y')).2.2.2.2.1 v).trans (e3 t ht y' v)

/-- (10.8), integrated over a time interval, with the notions of Part I. -/
lemma balance_adm (hc : c.Good) {χ₁ χ₄ : Vec3 → ℝ} (h₁ : IsLinSolution₂ 3 zeta₁ χ₁) (h₄ : IsLinSolution₂ 3 zeta₄ χ₄) {δ₂ : ℝ}
    (hδ : δ₂ ∈ Ioo (0 : ℝ) 1) (hR : IsAdmRef c δ₁ ε J R) (hp : 6 < p) (hT : t₀ ≤ T) (hJ : Icc t₀ T ⊆ J)
    (hf : IsSolution 1 p t₀ (Icc t₀ T) f f₀) (hy : IsMassCoord t₀ x₀ (Icc t₀ T) f y) (h0 : weightedEnt R y f t₀ < ⊤) :
    let D := fun q : ℝ × ℝ => R.θ q.1 (y q.1 q.2) * (entProd (fun v => f q.1 (q.2, v))).toReal
    let S := fun q : ℝ × ℝ => pointT R χ₁ χ₄ δ₂ c.b ε q.1 (y q.1 q.2) (fun v => f q.1 (q.2, v))
    IntegrableOn D (Icc t₀ T ×ˢ univ) ∧ IntegrableOn S (Icc t₀ T ×ˢ univ) ∧
      ∀ t ∈ Icc t₀ T, (weightedEnt R y f t).toReal - (∫ z : Phase, f t z * phiII R χ₁ χ₄ δ₂ c.b ε t (y t z.1) z.2) ≤
        (weightedEnt R y f t₀).toReal - (∫ z : Phase, f t₀ z * phiII R χ₁ χ₄ δ₂ c.b ε t₀ (y t₀ z.1) z.2) +
          ∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), (S q - D q) := by
  intro D S
  obtain ⟨c', A, r, W, h⟩ := adm_setting hc hR hp hT hJ hf hy
  obtain ⟨K₀, hK₀, K, hcb⟩ := cbr_adm hc h₁ h₄ hδ hR hJ h
  set σ := t₀ - 1 with hσ
  have h1σ : 1 + σ = t₀ := by rw [hσ]; ring
  have hDσ : T - t₀ + 1 + σ = T := by rw [hσ]; ring
  have hE1 : weightedEnt (R.shift σ) (fun t => y (t + σ)) (fun t => f (t + σ)) 1 < ⊤ := by
    change weightedEnt R y f (1 + σ) < ⊤
    rw [h1σ]; exact h0
  obtain ⟨⟨M, hM0, hM⟩, -⟩ := prod_finite h hE1
  -- the weight is integrable
  have hw : ∀ q ∈ Icc 1 (T - t₀ + 1), (∫⁻ x : ℝ, ENNReal.ofReal (K₀ * (A q (y (q + σ) x) + r q (y (q + σ) x)))) ≤
      ENNReal.ofReal K₀ * (ENNReal.ofReal (kc c' * (c'.Cl 1 + c'.C)) * (1 + ENNReal.ofReal M) +
        ENNReal.ofReal (kc c' * c'.C) * (1 + ENNReal.ofReal M)) := by
    intro q hq
    have hym : Measurable (y (q + σ)) := (y_mono h hq).measurable
    have hmA : Measurable fun x => ENNReal.ofReal (A q (y (q + σ) x)) :=
      ENNReal.measurable_ofReal.comp ((h.ref.A_meas.comp (measurable_const.prodMk measurable_id)).comp hym)
    calc _ ≤ ∫⁻ x : ℝ, ENNReal.ofReal K₀ * (ENNReal.ofReal (A q (y (q + σ) x)) + ENNReal.ofReal (r q (y (q + σ) x))) := by
          refine lintegral_mono fun x => ?_
          rw [ENNReal.ofReal_mul hK₀]
          exact mul_le_mul' le_rfl ENNReal.ofReal_add_le
      _ ≤ _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hmA]
          refine mul_le_mul' le_rfl (add_le_add ((A_int1 h hq).trans ?_) ((r_int1 h hq).trans ?_))
          · exact mul_le_mul' le_rfl (add_le_add le_rfl (hM q hq))
          · exact mul_le_mul' le_rfl (add_le_add le_rfl (hM q hq))
  have hMw : ENNReal.ofReal K₀ * (ENNReal.ofReal (kc c' * (c'.Cl 1 + c'.C)) * (1 + ENNReal.ofReal M) +
        ENNReal.ofReal (kc c' * c'.C) * (1 + ENNReal.ofReal M)) ≠ ⊤ := by finiteness
  obtain ⟨iD, iS⟩ := limit_int h hE1 hcb hMw hw
  -- the functions at the moved time
  have eD : ∀ q : ℝ × ℝ, dTh (R.shift σ) (fun t => y (t + σ)) (fun t => f (t + σ)) q = D (q.1 + σ, q.2) := fun q => rfl
  have eS : ∀ q : ℝ × ℝ, sTm (R.shift σ) χ₁ χ₄ (fun t => δ₂ * radR c.b ε (t + σ)) (fun t => y (t + σ)) (fun t => f (t + σ)) q =
      S (q.1 + σ, q.2) := by
    intro q
    have e0 : balance (R.shift σ) q.1 (y (q.1 + σ) q.2) (fun v => f (q.1 + σ) (q.2, v)) =
        balance R (q.1 + σ) (y (q.1 + σ) q.2) (fun v => f (q.1 + σ) (q.2, v)) := by
      unfold balance
      rw [(R.shift_derivs σ q.1 (y (q.1 + σ) q.2)).2.2.1]
      rfl
    have e1 : ∀ v, corRD (R.shift σ) χ₁ χ₄ (fun t => δ₂ * radR c.b ε (t + σ)) q.1 (y (q.1 + σ) q.2)
        (fun v => v 0 * dens (fun v => f (q.1 + σ) (q.2, v)) - massFlux fun v => f (q.1 + σ) (q.2, v)) v =
        phiIIDeriv R χ₁ χ₄ δ₂ c.b ε (q.1 + σ) (y (q.1 + σ) q.2)
          (fun v => v 0 * dens (fun v => f (q.1 + σ) (q.2, v)) - massFlux fun v => f (q.1 + σ) (q.2, v)) v := by
      intro v
      unfold corRD phiIIDeriv
      rw [show deriv (fun s => corR (R.shift σ) χ₁ χ₄ (fun t => δ₂ * radR c.b ε (t + σ)) s (y (q.1 + σ) q.2) v) q.1 = _ from
        deriv_comp_add_const (fun s => phiII R χ₁ χ₄ δ₂ c.b ε s (y (q.1 + σ) q.2) v) σ q.1]
      rfl
    unfold sTm
    simp only [S, pointT]
    rw [e0]
    simp only [e1]
    rfl
  -- the change of variables
  have hmp : MeasurePreserving (fun q : ℝ × ℝ => (q.1 + σ, q.2)) (volume : Measure (ℝ × ℝ)) volume :=
    (measurePreserving_add_right (volume : Measure ℝ) σ).prod (MeasurePreserving.id volume)
  have hme : MeasurableEmbedding (fun q : ℝ × ℝ => (q.1 + σ, q.2)) :=
    ((MeasurableEquiv.addRight σ).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
  have hpre : ∀ t, (fun q : ℝ × ℝ => (q.1 + σ, q.2)) ⁻¹' (Icc t₀ t ×ˢ univ) = Icc 1 (t - σ) ×ˢ univ := by
    intro t
    ext q
    simp only [mem_preimage, mem_prod, mem_Icc, mem_univ, and_true]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  have hTσ : T - σ = T - t₀ + 1 := by rw [hσ]; ring
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · rw [← hmp.integrableOn_comp_preimage hme, hpre, hTσ]
    exact iD
  · rw [← hmp.integrableOn_comp_preimage hme, hpre, hTσ]
    exact iS.congr_fun (fun q _ => eS q) (measurableSet_Icc.prod MeasurableSet.univ)
  · have h2 := limit_balance h hE1 hcb hMw hw (t := t - σ) ⟨by rw [hσ]; linarith [ht.1], by rw [hσ]; linarith [ht.2]⟩
    have h3 : (∫ q in Icc 1 (t - σ) ×ˢ (univ : Set ℝ), (sTm (R.shift σ) χ₁ χ₄ (fun t => δ₂ * radR c.b ε (t + σ))
        (fun t => y (t + σ)) (fun t => f (t + σ)) q - dTh (R.shift σ) (fun t => y (t + σ)) (fun t => f (t + σ)) q)) =
        ∫ q in Icc t₀ t ×ˢ (univ : Set ℝ), (S q - D q) := by
      rw [← hmp.setIntegral_preimage_emb hme (fun q => S q - D q) (Icc t₀ t ×ˢ univ), hpre]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only [eS, eD]
    rw [h3] at h2
    have e4 : ∀ s, weightedEnt (R.shift σ) (fun t => y (t + σ)) (fun t => f (t + σ)) s = weightedEnt R y f (s + σ) := fun s => rfl
    have e5 : ∀ s, (∫ z : Phase, f (s + σ) z * corR (R.shift σ) χ₁ χ₄ (fun t => δ₂ * radR c.b ε (t + σ)) s (y (s + σ) z.1) z.2) =
        ∫ z : Phase, f (s + σ) z * phiII R χ₁ χ₄ δ₂ c.b ε (s + σ) (y (s + σ) z.1) z.2 := fun s => rfl
    rw [e4, e4, e5, e5, sub_add_cancel, h1σ] at h2
    exact h2

end TwoBal

end GasFollowsEuler
