-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerEstimatesAux10

public import GasFollowsEuler.Steps.LayerEstimatesAux11

@[expose] public section

/-! # Tools for the initial layer, 15: the first time interval, and the iteration of the steps -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

/-- All differences on a time interval of a bounded length have the size of the ones at its beginning. -/
lemma diffs_fixed {p CQ W ν ℓ CS : ℝ} (hp : 6 < p) (hC : QConst p CQ) (hν : 0 < ν) (hLS : LSConst p W (ν / 2) ℓ CS)
    {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k) (T : ℝ) : ∀ k : ℕ, 1 ≤ k → ∃ C ≥ (0 : ℝ), ∀ (a b : ℝ), a ≤ b → b - a ≤ T →
      ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p a (Icc a b) f f₀ → (∀ t ∈ Icc a b, PB p W (f t)) →
      (∀ t ∈ Icc a b, ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => f t (x, w)) v) → ∀ τ : ℝ, 0 ≤ τ →
      (∀ j, 1 ≤ j → j ≤ k → DB p j (f a) (K j * τ ^ j)) → ∀ t ∈ Icc a b, DB p k (f t) (C * τ ^ k) := by
  have hCS := hLS.nonneg.2
  have hC0 := hC.1
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have h1 : ∀ j : ℕ, ∃ C ≥ (0 : ℝ), 1 ≤ j → j < n + 1 → ∀ (a b : ℝ), a ≤ b → b - a ≤ T →
      ∀ (f : ℝ → Phase → ℝ) (f₀ : Phase → ℝ), IsSolution 1 p a (Icc a b) f f₀ → (∀ t ∈ Icc a b, PB p W (f t)) →
      (∀ t ∈ Icc a b, ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => f t (x, w)) v) → ∀ τ : ℝ, 0 ≤ τ →
      (∀ i, 1 ≤ i → i ≤ j → DB p i (f a) (K i * τ ^ i)) → ∀ t ∈ Icc a b, DB p j (f t) (C * τ ^ j) := by
      intro j
      by_cases hj : 1 ≤ j ∧ j < n + 1
      · obtain ⟨C, h2, h3⟩ := ih j hj.2 hj.1
        exact ⟨C, h2, fun _ _ => h3⟩
      · exact ⟨0, le_rfl, fun h2 h3 => absurd ⟨h2, h3⟩ hj⟩
    choose C hC1 hC2 using h1
    set P₀ : ℝ := ∑ i ∈ Finset.range (n + 1), C i * C (n + 1 - i) with hP₀
    have hP₀0 : 0 ≤ P₀ := Finset.sum_nonneg fun i _ => mul_nonneg (hC1 _) (hC1 _)
    refine ⟨CS * Real.exp (CS * T) * (K (n + 1) + 4 ^ (n + 1) * (CQ * P₀)), by have := hK (n + 1); positivity, ?_⟩
    intro a b hab hbT f f₀ hf hfb hfν τ hτ hin t ht
    have hs := diff_step hp hC hν hLS hab hf hfb hfν (n := n) (P := P₀ * τ ^ (n + 1)) (by positivity) (fun s hs i j hi hj hij => by
      refine ⟨C i * τ ^ i, C j * τ ^ j, ?_, ?_, ?_⟩
      · exact hC2 i hi (by omega) a b hab hbT f f₀ hf hfb hfν τ hτ (fun l h1 h2 => hin l h1 (by omega)) s hs
      · exact hC2 j hj (by omega) a b hab hbT f f₀ hf hfb hfν τ hτ (fun l h1 h2 => hin l h1 (by omega)) s hs
      · have e : C i * τ ^ i * (C j * τ ^ j) = C i * C j * τ ^ (n + 1) := by rw [← hij, pow_add]; ring
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h2 := Finset.single_le_sum (f := fun i => C i * C (n + 1 - i)) (fun i _ => mul_nonneg (hC1 _) (hC1 _))
          (Finset.mem_range.mpr (by omega : i < n + 1))
        have e2 : n + 1 - i = j := by omega
        rwa [e2] at h2) (hin (n + 1) (by omega) le_rfl) t ht
    refine hs.mono ?_
    have hK' := hK (n + 1)
    have h3 : CS * Real.exp (CS * (t - a)) ≤ CS * Real.exp (CS * T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [ht.2]) hCS.le)) hCS.le
    calc _ ≤ CS * Real.exp (CS * T) * (K (n + 1) * τ ^ (n + 1) + 4 ^ (n + 1) * (CQ * (P₀ * τ ^ (n + 1)))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring

/-- The homogeneous solutions depend on `(t, x, v)` in a measurable way. It is needed only for the distance to them. -/
def PhiM (φ : ℝ → ℝ → Vec3 → ℝ) : Prop := Measurable fun q : (ℝ × ℝ) × Vec3 => φ q.1.1 q.1.2 q.2

/-- What is known at the end `T₁` of the first time interval. -/
structure StartOut (p W₀ Cr lam T₁ C₁ : ℝ) (N : ℕ) (F : ℝ → Vec3 → ℝ) (φ : ℝ → ℝ → Vec3 → ℝ) (t₀ : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  sol : IsSolution 1 p 0 (Icc 0 T₁) f (scF F t₀)
  bdd : ∀ t ∈ Icc 0 T₁, PB p W₀ (f t)
  near : PhiM φ → ∀ t ∈ Icc 0 T₁, PB p (C₁ * (1 / t₀)) (fun z => f t z - φ t (z.1 / t₀) z.2)
  d1 : DB p 1 (f T₁) (C₁ * (1 / t₀))
  dN : DB p N (f T₁) (C₁ * (1 / t₀) ^ N)
  dev : PB p (C₁ * (1 / t₀) + Cr * Real.exp (-lam * T₁)) (fun z => f T₁ z - LMz (f T₁) z)
  drift : PB p (C₁ * (1 / t₀)) (fun z => LMz (f T₁) z - (gasState (F (z.1 / t₀))).gas z.2)

/-- **Step 1**: on a fixed time interval the gas follows the homogeneous solutions. -/
theorem start (H : CitedInputs) (HR : HomogeneousInputs) {p L₀ : ℝ} (hp : 6 < p) {F : ℝ → Vec3 → ℝ} (hF : IsFarDatum p L₀ F)
    {φ : ℝ → ℝ → Vec3 → ℝ}
    (hφ : ∀ x, IsHomSolution p (fun τ => φ τ x) (F x)) :
    ∃ W₀ ≥ (1 : ℝ), ∃ Cr ≥ (1 : ℝ), ∃ lam ∈ Ioo (0 : ℝ) 1,
      (∀ x, ∀ t ≥ 0, VB p (Cr * Real.exp (-lam * t)) (fun v => φ t x v - (gasState (F x)).gas v)) ∧
      ∀ T₁ ≥ (0 : ℝ), ∀ N ≥ (1 : ℕ), ∃ ts ≥ (1 : ℝ), ∃ C₁ ≥ (1 : ℝ), ∀ t₀ ≥ ts, ∃ f, StartOut p W₀ Cr lam T₁ C₁ N F φ t₀ f := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨CQ, hC⟩ := exists_QConst H hp
  obtain ⟨m, B, hm, hm1, hB, hbox⟩ := far_box hp hF
  obtain ⟨K, hK, hFb, hFl, hFd⟩ := far_diff hF
  have hFm : ∀ x, Measurable (F x) := fun x => hF.meas.comp (measurable_const.prodMk measurable_id)
  have hV : ∀ x, HomV p (fun τ => φ τ x) (F x) := fun x => homV_iff.mp (hφ x)
  obtain ⟨lam, hlam, Cr, hCr, hrel⟩ := hom_gen H HR (m := m) (B := B) (P := K 0 + 1) hp hm (by linarith [hK 0])
  obtain ⟨KM, hKM, hKMb⟩ := mx_vb (p := p) hp0 hm hB
  have hdec : ∀ x, ∀ t ≥ 0, VB p (Cr * Real.exp (-lam * t)) (fun v => φ t x v - (gasState (F x)).gas v) := by
    intro x t ht
    rw [far_state hF x]
    exact (hrel (F x) (hFm x) (hF.nonneg x) ((hFb x).mono (by linarith)) (hbox x)).2 _ (hV x) t ht
  set Wφ : ℝ := Cr + KM with hWφ
  have hφb : ∀ x, ∀ t ≥ 0, VB p Wφ (φ t x) := by
    intro x t ht
    have h1 := hKMb _ _ _ (state_box (far_inbox hF (hbox x)))
    refine (((hdec x t ht).add h1).congr (Eventually.of_forall fun v => by unfold State.gas; ring)).mono ?_
    have : Real.exp (-lam * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hlam.1])
    nlinarith
  have hφpar : ∀ x, ∀ t ≥ 0, dens (φ t x) = dens (F x) ∧ meanV (φ t x) = meanV (F x) ∧ tempV (φ t x) = tempV (F x) := fun x t ht =>
    hom_params hp hC (hV x) (hFm x) (hFb x) ht
  obtain ⟨ν, hν, hνb⟩ := nu_low hp (ρ₀ := m / 2) (A := Wφ + 1) (by linarith) (by linarith)
  obtain ⟨W', s₀, hloc⟩ := exists_Loc (p := p) (P := Wφ + 1) hp (by linarith)
  have hW' : Wφ + 1 ≤ W' := hloc.2.1
  obtain ⟨ℓ, CS, hLS⟩ := exists_LS H (p := p) (W := W') (ν := ν / 2) hp (by linarith) (by linarith)
  have hℓ := hLS.1
  have hCS := hLS.2.1
  obtain ⟨r', hr', CL₀, hCL₀, hLM⟩ := lm_lip hp hm hm1 hB
  obtain ⟨CG, hCG, hG⟩ := gau_poly (bet_pos (by linarith : 0 < 2 * B)) hp0
  have hφν : ∀ x, ∀ t ≥ 0, ∀ v, ν * ang v ≤ nu (φ t x) v := fun x t ht v =>
    hνb _ ((hV x).cur t) ((hV x).nonneg t ht) ((hφb x t ht).mono (by linarith)) (by rw [(hφpar x t ht).1]; linarith [(hbox x).1]) v
  refine ⟨Wφ + 1, by linarith, Cr, hCr, lam, hlam, hdec, ?_⟩
  intro T₁ hT₁ N hN
  set E : ℝ := CS * Real.exp (CS * T₁) with hE
  have hE0 : 0 < E := by positivity
  have hℓ0 : 0 < ℓ := by linarith
  have hK1 := hK 1
  obtain ⟨Cd1, hCd1, hd1⟩ := diffs_fixed hp hC hν hLS hK T₁ 1 le_rfl
  obtain ⟨CdN, hCdN, hdN⟩ := diffs_fixed hp hC hν hLS hK T₁ N hN
  set J₂ : ℝ := ∫ v : Vec3, ang v ^ (-(p - 2)) with hJ₂
  have hJ₂0 : 0 ≤ J₂ := integral_nonneg fun v => (Real.rpow_pos_of_pos (ang_pos v) _).le
  set c₁ : ℝ := 2 * (E * (ℓ * K 1)) + E * K 1 with hc₁
  have hc₁0 : 0 ≤ c₁ := by positivity
  set C₁ : ℝ := 1 + c₁ + Cd1 + CdN + CL₀ * CG * c₁ with hC₁
  have hx1 : 0 ≤ CL₀ * CG * c₁ := by positivity
  have hC₁1 : 1 ≤ C₁ := by linarith
  set Kb : ℝ := 1 + 2 * (E * (ℓ * K 1)) + c₁ * J₂ * (2 / m) + c₁ / r' with hKb
  have y1 : 0 ≤ 2 * (E * (ℓ * K 1)) := by positivity
  have y2 : 0 ≤ c₁ * J₂ * (2 / m) := by positivity
  have y3 : 0 ≤ c₁ / r' := by positivity
  refine ⟨Kb, by linarith, C₁, hC₁1, ?_⟩
  intro t₀ ht₀
  have ht₀1 : 1 ≤ t₀ := by linarith
  have ht₀0 : 0 < t₀ := by linarith
  set τ : ℝ := 1 / t₀ with hτ
  have hτ0 : 0 < τ := by positivity
  have hX : ∀ X, X ≤ Kb → X * τ ≤ 1 := fun X hX => by
    rw [hτ, mul_one_div, div_le_one ht₀0]; linarith
  have x1 : 2 * (E * (ℓ * (K 1 * τ))) ≤ 1 := by
    have := hX (2 * (E * (ℓ * K 1))) (by linarith)
    linarith [show 2 * (E * (ℓ * (K 1 * τ))) = 2 * (E * (ℓ * K 1)) * τ by ring]
  have x2 : c₁ * τ * J₂ ≤ m / 2 := by
    have := hX (c₁ * J₂ * (2 / m)) (by linarith)
    have e : c₁ * τ * J₂ = (c₁ * J₂ * (2 / m) * τ) * (m / 2) := by field_simp
    rw [e]; exact mul_le_of_le_one_left (by positivity) this
  have x3 : c₁ * τ ≤ r' := by
    have := hX (c₁ / r') (by linarith)
    rw [div_mul_eq_mul_div, div_le_one hr'] at this; exact this
  have h00 : (0 : ℝ) ∈ Icc 0 T₁ := left_mem_Icc.mpr hT₁
  have hTT : T₁ ∈ Icc 0 T₁ := right_mem_Icc.mpr hT₁
  have hEt : ∀ t ∈ Icc 0 T₁, CS * Real.exp (CS * (t - 0)) ≤ E := fun t ht => by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
    exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) (by linarith)
  have hF0m := scF_meas hF.meas t₀
  -- two homogeneous solutions
  have hφφ : ∀ x y, ∀ t ∈ Icc 0 T₁, VB p (E * (K 1 * |x - y|)) (fun v => φ t x v - φ t y v) := by
    intro x y t ht
    have h1 := homV_sol (hV x) (a := 0) (b := T₁)
    have h2 := homV_sol (hV y) (a := 0) (b := T₁)
    have h3 := cmp hp hν hLS hT₁ h1 h2 (fun t ht => pb_vel.mpr ((hφb x _ (sub_nonneg.mpr ht.1)).mono (by linarith)))
      (fun t ht => pb_vel.mpr ((hφb y _ (sub_nonneg.mpr ht.1)).mono (by linarith)))
      (fun t ht => Eventually.of_forall fun _ v => hφν y _ (sub_nonneg.mpr ht.1) v) (one_ok ℓ hℓ) (A := K 1 * |x - y|) (by
        have h4 := pb_vel.mpr (hFl x y)
        have h5 := ae_vel.mpr (hV x).init
        have h6 := ae_vel.mpr (hV y).init
        filter_upwards [h4, h5, h6] with z k1 k2 k3
        rw [one_mul, sub_self, k2, k3]; exact k1) t ht
    have h4 : PB p (E * (K 1 * |x - y|)) (fun z : Phase => φ t x z.2 - φ t y z.2) := by
      refine (h3.congr (Eventually.of_forall fun z => ?_)).mono (mul_le_mul_of_nonneg_right (hEt t ht) (by positivity))
      dsimp only; rw [one_mul, sub_zero]
    exact pb_vel.mp h4
  -- the solution
  obtain ⟨f, hf, hfb, hfr⟩ := cont (r := fun y t z => φ (t - 0) (y / t₀) z.2) (r₀ := fun y z => F (y / t₀) z.2) (δ := ℓ * (K 1 * τ))
    (Y := univ) hp hν hloc hLS hT₁ hF0m (fun z => hF.nonneg _ _) dense_univ
    (fun y _ => ⟨homV_sol (hV (y / t₀)), fun t ht => pb_vel.mpr (hφb _ _ (sub_nonneg.mpr ht.1)),
      fun t ht => Eventually.of_forall fun _ v => hφν _ _ (sub_nonneg.mpr ht.1) v⟩) (by positivity)
    (by
      have h1 := mul_le_mul_of_nonneg_right (hEt T₁ hTT) (by positivity : 0 ≤ ℓ * (K 1 * τ))
      linarith)
    (fun y _ => by
      have h1 : PB p (ℓ * (K 1 * τ)) (fun z => om ℓ y z.1 * (scF F t₀ z - F (y / t₀) z.2)) := by
        refine PB.of_slice (((om_meas ℓ y).comp measurable_fst).mul (hF0m.sub ((hFm _).comp measurable_snd)))
          (Eventually.of_forall fun x => ?_)
        filter_upwards [hFl (x / t₀) (y / t₀)] with v hv
        obtain ⟨o1, o2⟩ := (om_ok hℓ y).1 x
        have hT0 := tp_pos p v
        have e : |x / t₀ - y / t₀| = |x - y| * τ := by rw [← sub_div, abs_div, abs_of_pos ht₀0, hτ, mul_one_div]
        rw [e] at hv
        have o3 := om_mul hℓ y x
        rw [abs_mul, abs_of_pos o1]
        have hv' : |scF F t₀ (x, v) - F (y / t₀) v| ≤ K 1 * (|x - y| * τ) * ang v ^ (-p) := hv
        calc _ ≤ om ℓ y x * (K 1 * (|x - y| * τ) * ang v ^ (-p)) := mul_le_mul_of_nonneg_left hv' o1.le
          _ = (om ℓ y x * |x - y|) * (K 1 * τ * ang v ^ (-p)) := by ring
          _ ≤ ℓ * (K 1 * τ * ang v ^ (-p)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            linarith
          _ = _ := by ring
      refine h1.congr ?_
      have h2 := ae_vel.mpr (hV (y / t₀)).init
      filter_upwards [h2] with z hz
      rw [sub_self, hz])
  have hfm := hf.meas
  -- near the homogeneous solution
  have hφzm : PhiM φ → ∀ t, Measurable (fun z : Phase => φ t (z.1 / t₀) z.2) := fun hφm t =>
    hφm.comp ((measurable_const.prodMk (measurable_fst.div_const t₀)).prodMk measurable_snd)
  have hnx : ∀ t ∈ Icc 0 T₁, ∀ᵐ x : ℝ, VB p (c₁ * τ) (fun v => f t (x, v) - φ t (x / t₀) v) := by
    intro t ht
    refine cover_x dense_univ fun y _ => ?_
    have h1 := near_of_om hℓ (hfr y (mem_univ y) t ht)
    have h2 := slice_near (c := fun v => φ (t - 0) (y / t₀) v) h1
    filter_upwards [h2] with x h3 h4
    have h5 := hφφ (y / t₀) (x / t₀) t ht
    have h6 := h3 h4
    rw [sub_zero] at h6
    refine ((h6.add h5).congr (Eventually.of_forall fun v => by ring)).mono ?_
    have e : |y / t₀ - x / t₀| = |x - y| * τ := by
      rw [abs_sub_comm, ← sub_div, abs_div, abs_of_pos ht₀0, hτ, mul_one_div]
    rw [e, hc₁]
    have k1 := mul_le_mul_of_nonneg_right (hEt t ht) (by positivity : 0 ≤ ℓ * (K 1 * τ))
    have k2 : E * (K 1 * (|x - y| * τ)) ≤ E * (K 1 * (1 * τ)) := by gcongr
    rw [sub_zero] at k1
    linarith
  have hnear : PhiM φ → ∀ t ∈ Icc 0 T₁, PB p (c₁ * τ) (fun z => f t z - φ t (z.1 / t₀) z.2) := fun h t ht =>
    PB.of_slice ((cur hfm t).sub (hφzm h t)) (hnx t ht)
  have hfν : ∀ t ∈ Icc 0 T₁, ∀ᵐ x : ℝ, ∀ v, ν * ang v ≤ nu (fun w => f t (x, w)) v := by
    intro t ht
    filter_upwards [hnx t ht, (hfb t ht).slice] with x h1 h2
    have h3 := dens_near hp (slc (cur hfm t) x) ((hV (x / t₀)).cur t) h2 ((hφb _ t ht.1).mono (by linarith)) h1
    have h4 := (hbox (x / t₀)).1
    rw [(hφpar (x / t₀) t ht.1).1] at h3
    exact hνb _ (slc (cur hfm t) x) (fun v => hf.nonneg t ht _) h2 (by linarith)
  have hfW : ∀ t ∈ Icc 0 T₁, PB p W' (f t) := fun t ht => (hfb t ht).mono hW'
  have hin : ∀ j, DB p j (f 0) (K j * τ ^ j) := fun j => (hFd t₀ ht₀1 j).congr hf.init.symm
  have hML : PB p (CL₀ * CG * c₁ * τ) (fun z => LMz (f T₁) z - (gasState (F (z.1 / t₀))).gas z.2) := by
    refine PB.of_slice ((LMz_meas (cur hfm T₁)).sub ?_) ?_
    · have e : (fun z : Phase => (gasState (F (z.1 / t₀))).gas z.2) = LMz (scF F t₀) := by
        ext z; rw [far_state hF]; rfl
      rw [e]; exact LMz_meas hF0m
    · filter_upwards [hnx T₁ hTT, (hfb T₁ hTT).slice] with x h1 h2
      refine Eventually.of_forall fun v => ?_
      have h3 : GBox m B (φ T₁ (x / t₀)) := by
        obtain ⟨k1, k2, k3⟩ := hφpar (x / t₀) T₁ hT₁
        unfold GBox; rw [k1, k2, k3]; exact hbox _
      have h4 := (hLM _ _ _ _ (slc (cur hfm T₁) x) ((hV (x / t₀)).cur T₁) h2 ((hφb _ T₁ hT₁).mono (by linarith)) h3 h1 x3).2 v
      have h5 : locMax (φ T₁ (x / t₀)) = (gasState (F (x / t₀))).gas := by
        rw [far_state hF]
        obtain ⟨k1, k2, k3⟩ := hφpar (x / t₀) T₁ hT₁
        unfold locMax; rw [k1, k2, k3]
      rw [h5] at h4
      refine h4.trans ?_
      calc _ ≤ CL₀ * (c₁ * τ) * (CG * ang v ^ (-p)) := mul_le_mul_of_nonneg_left (hG v) (by positivity)
        _ = _ := by ring
  refine ⟨f, hf, hfb, fun h t ht => (hnear h t ht).mono (mul_le_mul_of_nonneg_right (by linarith) hτ0.le), ?_, ?_, ?_, ?_⟩
  · have h1 := hd1 0 T₁ hT₁ (by linarith) f _ hf hfW hfν τ hτ0.le (fun j _ _ => hin j) T₁ hTT
    rw [pow_one] at h1
    exact h1.mono (mul_le_mul_of_nonneg_right (by linarith) hτ0.le)
  · exact (hdN 0 T₁ hT₁ (by linarith) f _ hf hfW hfν τ hτ0.le (fun j _ _ => hin j) T₁ hTT).mono
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · refine PB.mono (PB.of_slice (A := c₁ * τ + Cr * Real.exp (-lam * T₁) + CL₀ * CG * c₁ * τ)
      ((cur hfm T₁).sub (LMz_meas (cur hfm T₁))) ?_) ?_
    · filter_upwards [hnx T₁ hTT, hML.slice] with x k1 k2
      exact ((k1.add (hdec (x / t₀) T₁ hT₁)).sub k2).congr (Eventually.of_forall fun v => by ring)
    have : c₁ * τ + CL₀ * CG * c₁ * τ ≤ C₁ * τ := by rw [← add_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hτ0.le
    linarith
  · exact hML.mono (mul_le_mul_of_nonneg_right (by linarith) hτ0.le)

end GasFollowsEuler.LayerAux
