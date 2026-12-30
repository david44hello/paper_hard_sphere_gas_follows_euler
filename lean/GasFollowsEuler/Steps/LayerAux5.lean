-- Copyright (C) Dave Goel 2026--now. See LICENSE.

module

public import GasFollowsEuler.Steps.LayerAux4

public import GasFollowsEuler.Steps.ExpandingMain

@[expose] public section

/-! # Tools for Theorem 1.3 with an initial layer, 2: the theorem, from the estimates for the layer -/

namespace GasFollowsEuler.LayerAux

open MeasureTheory Set Filter BoltzmannRelaxation

open scoped ENNReal Topology

lemma sol_Icc {ε p T : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (h : IsSolution ε p 0 (Ici 0) f f₀) : IsSolution ε p 0 (Icc 0 T) f f₀ where
  meas := h.meas
  nonneg := fun t ht => h.nonneg t ht.1
  bounded := fun T hT => h.bounded T hT.1
  init := h.init
  mild := by filter_upwards [h.mild] with z hz t ht; exact hz t ht.1

lemma sol_Ici {ε p : ℝ} {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ} (h : ∀ n : ℕ, IsSolution ε p 0 (Icc 0 n) f f₀) : IsSolution ε p 0 (Ici 0) f f₀ where
  meas := (h 0).meas
  nonneg := fun t ht => by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact (h n).nonneg t ⟨ht, hn⟩
  bounded := fun T hT => by
    obtain ⟨n, hn⟩ := exists_nat_ge T
    exact (h n).bounded T ⟨hT, hn⟩
  init := (h 0).init
  mild := by
    have h1 : ∀ᵐ z : Phase, ∀ n : ℕ, ∀ t ∈ Icc (0 : ℝ) n,
        IntervalIntegrable (fun s => Q (fun w => f s (z.1 + (s - 0) * z.2 0, w)) z.2) volume 0 t ∧
        f t (z.1 + (t - 0) * z.2 0, z.2) = f 0 z + ε⁻¹ * ∫ s in (0 : ℝ)..t, Q (fun w => f s (z.1 + (s - 0) * z.2 0, w)) z.2 :=
      ae_all_iff.mpr fun n => (h n).mild
    filter_upwards [h1] with z hz t ht
    obtain ⟨n, hn⟩ := exists_nat_ge t
    exact hz n t ⟨ht, hn⟩

lemma sol_mono_eps {ε p b b' : ℝ} (hb : b' ≤ b) {f : ℝ → Phase → ℝ} {f₀ : Phase → ℝ}
    (h : IsSolution ε p 0 (Icc 0 b) f f₀) : IsSolution ε p 0 (Icc 0 b') f f₀ where
  meas := h.meas
  nonneg := fun t ht => h.nonneg t ⟨ht.1, ht.2.trans hb⟩
  bounded := fun T hT => h.bounded T ⟨hT.1, hT.2.trans hb⟩
  init := h.init
  mild := by filter_upwards [h.mild] with z hz t ht; exact hz t ⟨ht.1, ht.2.trans hb⟩

/-- **Theorem 1.3, the last sentence**, from the estimates for the layer. -/
theorem thm_expanding (H : CitedInputs) {p L₀ m B : ℝ} {C₀ : ℕ → ℝ} {S : ℝ → State}
    {U : ℝ → ℝ → State} {G : Ref} {X : ℝ → ℝ → ℝ} (hp : 6 < p) (hU : IsExpandingFlow L₀ m B C₀ S U G X)
    {F : ℝ → Vec3 → ℝ} (hFU : ∀ x, gasState (F x) = S x) {Λ α C tL : ℝ} (hΛ : 0 < Λ) (hα : 0 < α) (hC : 1 ≤ C)
    (hlay : ∀ t₀ ≥ tL, ∃ f : ℝ → Phase → ℝ, IsSolution 1 p 0 (Icc 0 (Λ * Real.log t₀)) f (fun z => F (z.1 / t₀) z.2) ∧
      (∀ t ∈ Icc 0 (Λ * Real.log t₀), PB p C (f t)) ∧
      relEnt (f (Λ * Real.log t₀)) (fun z => (gasState (F (z.1 / t₀))).gas z.2) ≤ ENNReal.ofReal (C * t₀ ^ (-α))) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∃ Λ > (0 : ℝ), ∃ C : ℝ, ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      ∃ f : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) f (fun z => F z.1 z.2) ∧
        (∀ g : ℝ → Phase → ℝ, IsSolution ε p 0 (Ici 0) g (fun z => F z.1 z.2) → ∀ t ≥ 0, g t =ᵐ[volume] f t) ∧
        (∀ t ≥ 0, phaseNorm p (f t) ≤ ENNReal.ofReal C) ∧
        (∀ t ≥ Λ * ε * |Real.log ε|, relEnt (f t) (flowGas U t) ≤ ENNReal.ofReal (C * ε)) ∧
        Tendsto (fun t => phaseNorm p (fun z => f t z - flowGas U t z)) atTop (𝓝 0) := by
  have hp0 : 0 ≤ p := by linarith
  have hm := hU.m_pos
  have hB := hU.one_le_B
  obtain ⟨ε', hε', C₂, hexp⟩ := expanding_flow_survives H (P := C) (h := C) hp (by linarith) (by linarith) hU
  obtain ⟨K, hK, hslow⟩ := slow_flow hU
  obtain ⟨Cc, hCc, hchg⟩ := relEnt_change hm hB
  obtain ⟨Cg, hCg, hgl⟩ := gas_lip_p hp0 hm hB
  -- the numbers
  have hev : ∀ᶠ t₀ : ℝ in atTop, 2 ≤ t₀ ∧ tL ≤ t₀ ∧ 1 / ε' ≤ t₀ ∧ Λ * ((1 + Real.log t₀) * t₀ ^ (-(1 / 2 : ℝ))) ≤ 1 := by
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop tL, eventually_ge_atTop (1 / ε'),
      ev_log2 (K := Λ) (by norm_num : (0 : ℝ) < 1 / 2) one_pos] with x a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨ts, hts⟩ := eventually_atTop.mp hev
  set tm : ℝ := max 2 ts with htm
  have htm2 : 2 ≤ tm := le_max_left _ _
  have hε₀1 : 1 / tm < 1 := by rw [div_lt_one (by linarith)]; linarith
  set C₃ : ℝ := Cc * max C₂ 0 + Cc * (K ^ 2) * (2 * K) with hC₃
  refine ⟨1 / tm, ⟨by positivity, hε₀1⟩, Λ, hΛ, max (max C C₂) C₃, ?_⟩
  intro ε hε
  have hε0 := hε.1
  set t₀ : ℝ := ε⁻¹ with ht₀
  have ht0 : 0 < t₀ := inv_pos.mpr hε0
  have htmt : tm ≤ t₀ := by rw [ht₀, le_inv_comm₀ (by linarith) hε0, ← one_div]; exact hε.2
  obtain ⟨c1, c2, c3, c4⟩ := hts t₀ ((le_max_right _ _).trans htmt)
  have hεt : t₀⁻¹ = ε := by rw [ht₀, inv_inv]
  have ht1 : 1 ≤ t₀ := by linarith
  set lg := Real.log t₀ with hlg
  have hlg0 : 0 ≤ lg := Real.log_nonneg ht1
  set s₁ : ℝ := Λ * lg * ε with hs₁
  have hs₁0 : 0 ≤ s₁ := by positivity
  have hs₁t : s₁ * t₀ = Λ * lg := by rw [hs₁, ht₀]; field_simp
  have hs₁e : Λ * ε * |Real.log ε| = s₁ := by
    have h1 : Real.log ε < 0 := Real.log_neg hε0 (hε.2.trans_lt hε₀1)
    rw [hs₁, hlg, ht₀, Real.log_inv, abs_of_neg h1]; ring
  -- `s₁² ≤ ε`
  have hs₁2 : s₁ ^ 2 ≤ ε := by
    have h1 : Λ * (lg * t₀ ^ (-(1 / 2 : ℝ))) ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg ht0.le _)) hΛ.le) c4
    have h2 : 0 ≤ Λ * (lg * t₀ ^ (-(1 / 2 : ℝ))) := by have := Real.rpow_nonneg ht0.le (-(1 / 2 : ℝ)); positivity
    have h3 : (Λ * (lg * t₀ ^ (-(1 / 2 : ℝ)))) ^ 2 ≤ 1 := pow_le_one₀ h2 h1
    have h4 : (t₀ ^ (-(1 / 2 : ℝ))) ^ 2 = ε := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← hεt, ← Real.rpow_neg_one]; norm_num
    have e : s₁ ^ 2 = (Λ * (lg * t₀ ^ (-(1 / 2 : ℝ)))) ^ 2 * ε := by rw [hs₁, mul_pow, mul_pow, mul_pow, mul_pow, h4]; ring
    rw [e]; exact mul_le_of_le_one_left hε0.le h3
  have hs₁1 : s₁ ≤ 1 := by
    have h1 : ε ≤ 1 := (hε.2.trans_lt hε₀1).le
    nlinarith
  obtain ⟨fL, hL, hLb, hLe⟩ := hlay t₀ c2
  have hΛlg : 0 ≤ Λ * lg := by positivity
  have hend : Λ * lg ∈ Icc 0 (Λ * lg) := right_mem_Icc.mpr hΛlg
  set d : Phase → ℝ := fL (Λ * lg) with hd
  have hdm : Measurable d := cur hL.meas _
  set dε : Phase → ℝ := fun z => d (z.1 * t₀, z.2) with hdε
  have hdεm : Measurable dε := hdm.comp (by fun_prop)
  have hU0 : ∀ x, U 0 x = S x := fun x => by rw [hU.init]
  have hdεe : relEnt dε (flowGas U 0) ≤ ENNReal.ofReal (C * ε) := by
    have e1 : flowGas U 0 = fun z : Phase => (fun z : Phase => (gasState (F (z.1 / t₀))).gas z.2) (z.1 * t₀, z.2) := by
      ext z; unfold flowGas; dsimp only; rw [hU0, mul_div_cancel_right₀ _ ht0.ne', hFU]
    rw [e1, hdε, relEnt_scale ht0 d (fun z : Phase => (gasState (F (z.1 / t₀))).gas z.2)]
    refine (mul_le_mul_right hLe _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), hεt]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : t₀ ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by linarith)
    calc _ ≤ ε * (C * 1) := by gcongr
      _ = _ := by ring
  have hεε' : ε ∈ Ioc (0 : ℝ) ε' := ⟨hε0, by
    rw [one_div, ht₀] at c3
    exact (inv_le_inv₀ hε' hε0).mp c3⟩
  obtain ⟨g, hg, _, hgb, hgt⟩ := hexp ε hεε' dε hdεm (fun z => hL.nonneg _ hend _)
    ((pb_iff (by linarith)).mpr (pb_scale ht0.ne' (hLb _ hend))) hdεe
  -- the joined solution
  set f : ℝ → Phase → ℝ := fun t z => if t ≤ s₁ then fL (t * t₀) (z.1 * t₀, z.2) else g (t - s₁) z with hf
  have hfs : ∀ n : ℕ, IsSolution ε p 0 (Icc 0 n) f (fun z => F z.1 z.2) := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : IsSolution t₀⁻¹ p 0 (Icc 0 n) g dε := by rw [hεt]; exact sol_Icc hg
    have h2 := sol_tshift (of_eps ht0 hn h1) (Λ * lg)
    rw [zero_add] at h2
    have e1 : (fun z : Phase => dε (z.1 / t₀, z.2)) = d := by
      ext z; rw [hdε]; dsimp only; rw [div_mul_cancel₀ _ ht0.ne']
    rw [e1] at h2
    have h3 := solution_glue hp hΛlg (by have : (0 : ℝ) ≤ n * t₀ := by positivity
                                         linarith) hL h2
    have h4 : IsSolution t₀⁻¹ p 0 (Icc 0 (n + s₁)) _ _ := to_eps ht0 (by positivity) (by
      have e2 : (n + s₁) * t₀ = n * t₀ + Λ * lg := by rw [add_mul, hs₁t]
      rw [e2]; exact h3)
    rw [hεt] at h4
    have h5 := sol_mono_eps (by linarith : (n : ℝ) ≤ n + s₁) h4
    have e3 : (fun (s : ℝ) (z : Phase) => (fun t => if t ≤ Λ * lg then fL t else
        (fun t (z : Phase) => g (t / t₀) (z.1 / t₀, z.2)) (t - Λ * lg)) (s * t₀) (z.1 * t₀, z.2)) = f := by
      ext s z
      rw [hf]; dsimp only
      have h6 : s * t₀ ≤ Λ * lg ↔ s ≤ s₁ := by rw [← hs₁t]; exact mul_le_mul_iff_left₀ ht0
      by_cases h7 : s ≤ s₁
      · rw [if_pos (h6.mpr h7), if_pos h7]
      · rw [if_neg (fun h => h7 (h6.mp h)), if_neg h7]
        rw [mul_div_cancel_right₀ _ ht0.ne', ← hs₁t, ← sub_mul, mul_div_cancel_right₀ _ ht0.ne']
    have e4 : (fun z : Phase => (fun z : Phase => F (z.1 / t₀) z.2) (z.1 * t₀, z.2)) = fun z => F z.1 z.2 := by
      ext z; dsimp only; rw [mul_div_cancel_right₀ _ ht0.ne']
    rw [e3, e4] at h5
    exact h5
  have hsol := sol_Ici hfs
  -- after the layer
  have hlate : ∀ t ≥ s₁, f t =ᵐ[volume] g (t - s₁) := by
    intro t ht
    rcases ht.eq_or_lt with h1 | h1
    · filter_upwards [hg.init] with z hz
      rw [hf]; dsimp only
      rw [if_pos h1.ge, ← h1, sub_self, hz, hs₁t]
    · refine Eventually.of_forall fun z => ?_
      rw [hf]; dsimp only
      rw [if_neg (not_le.mpr h1)]
  have hmeasU : ∀ s ≥ 0, Measurable (fun z : Phase => (U s z.1).gas z.2) := by
    intro s hs
    obtain ⟨L, hUL⟩ := hU.flow (s + 1) (by linarith)
    obtain ⟨m', B', K', _, _, _, _, _, hl, _⟩ := flow_bounds hUL
    have h1 := flow_gas_meas (U := U s) (K := K') (fun x x' => by
      have := hl s ⟨hs, by linarith⟩ s ⟨hs, by linarith⟩ x x'
      simpa using this) 1
    simp only [div_one] at h1
    exact h1
  have hK0 : 0 < K := by linarith
  refine ⟨f, hsol, ?_, ?_, ?_, ?_⟩
  · -- uniqueness
    intro g' hg' t ht
    have h1 : IsSolution t₀⁻¹ p 0 (Icc 0 t) f (fun z => F z.1 z.2) := by rw [hεt]; exact sol_Icc hsol
    have h2 : IsSolution t₀⁻¹ p 0 (Icc 0 t) g' (fun z => F z.1 z.2) := by rw [hεt]; exact sol_Icc hg'
    exact uniq_eps hp ht0 ht h1 h2 t ⟨ht, le_rfl⟩
  · -- the norm
    intro t ht
    by_cases h1 : t ≤ s₁
    · have h2 : PB p C (f t) := by
        have h3 := pb_scale ht0.ne' (hLb (t * t₀) ⟨by have : (0 : ℝ) ≤ t := ht
                                                      positivity, by
          rw [← hs₁t]; exact mul_le_mul_of_nonneg_right h1 ht0.le⟩)
        refine h3.congr (Eventually.of_forall fun z => ?_)
        rw [hf]; dsimp only; rw [if_pos h1]
      exact ((pb_iff (by linarith)).mpr h2).trans (ENNReal.ofReal_le_ofReal ((le_max_left _ _).trans (le_max_left _ _)))
    · have h2 : f t = g (t - s₁) := by rw [hf]; ext z; dsimp only; rw [if_neg h1]
      rw [h2]
      exact (hgb (t - s₁) (by have := not_le.mp h1; exact (by linarith : (0 : ℝ) ≤ t - s₁))).1.trans
        (ENNReal.ofReal_le_ofReal ((le_max_right _ _).trans (le_max_left _ _)))
  · -- the entropy
    intro t ht
    rw [hs₁e] at ht
    have hs : 0 ≤ t - s₁ := sub_nonneg.mpr ht
    set s := t - s₁ with hsd
    have hst : s + s₁ = t := by rw [hsd]; ring
    have h1s : 0 < 1 + s := by linarith
    rw [relEnt_congr (hlate t ht)]
    have h1 := hchg (U s) (U t) (g s) (K * s₁ / (1 + s)) (K * (1 + s)) (hU.box s hs) (hU.box t (hs₁0.trans ht))
      (hmeasU s hs) (hmeasU t (hs₁0.trans ht)) (cur hg.meas s) (hg.nonneg s hs) (by positivity)
      (fun x => by rw [← hst]; exact (hslow s hs s₁ ⟨hs₁0, hs₁1⟩ x).1) (fun x hx => by rw [← hst]; exact (hslow s hs s₁ ⟨hs₁0, hs₁1⟩ x).2 hx)
    refine h1.trans ?_
    have h2 : relEnt (g s) (fun z => (U s z.1).gas z.2) ≤ ENNReal.ofReal (max C₂ 0 * ε) :=
      (hgb s hs).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hε0.le))
    refine (add_le_add (mul_le_mul_right h2 _) le_rfl).trans ?_
    have hx0 : 0 ≤ max C₂ 0 := le_max_right _ _
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : Cc * (K * s₁ / (1 + s)) ^ 2 * (2 * (K * (1 + s))) = Cc * K ^ 2 * (2 * K) * (s₁ ^ 2 / (1 + s)) := by field_simp
    have h3 : s₁ ^ 2 / (1 + s) ≤ ε := (div_le_self (sq_nonneg _) (by linarith)).trans hs₁2
    have h4 : Cc * K ^ 2 * (2 * K) * (s₁ ^ 2 / (1 + s)) ≤ Cc * K ^ 2 * (2 * K) * ε := mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [e1]
    calc _ ≤ Cc * (max C₂ 0 * ε) + Cc * K ^ 2 * (2 * K) * ε := add_le_add le_rfl h4
      _ = C₃ * ε := by rw [hC₃]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hε0.le
  · -- the convergence
    refine tendsto_zero_of fun κ hκ => ?_
    have hsh : Tendsto (fun t : ℝ => t - s₁) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have l1 : ∀ᶠ t : ℝ in atTop, phaseNorm p (fun z => g (t - s₁) z - flowGas U (t - s₁) z) ≤ ENNReal.ofReal (κ / 2) :=
      hsh.eventually ((ENNReal.tendsto_nhds_zero.mp hgt) (ENNReal.ofReal (κ / 2)) (ENNReal.ofReal_pos.mpr (by positivity)))
    have l2 : ∀ᶠ t : ℝ in atTop, Cg * (K * s₁ / (1 + (t - s₁))) ≤ κ / 2 := by
      have h1 : Tendsto (fun t : ℝ => Cg * (K * s₁ / (1 + (t - s₁)))) atTop (𝓝 (Cg * 0)) :=
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ _ hsh)).const_mul Cg
      rw [mul_zero] at h1
      exact (h1.eventually (gt_mem_nhds (by positivity : 0 < κ / 2))).mono fun x hx => hx.le
    filter_upwards [l1, l2, eventually_ge_atTop s₁] with t k1 k2 ht
    have hs : 0 ≤ t - s₁ := sub_nonneg.mpr ht
    refine (pb_iff hκ.le).mpr ?_
    have k3 := (pb_iff (by positivity : 0 ≤ κ / 2)).mp k1
    have k4 : PB p (κ / 2) (fun z : Phase => flowGas U (t - s₁) z - flowGas U t z) := by
      refine Eventually.of_forall fun z => ?_
      refine (hgl (U (t - s₁) z.1) (U t z.1) (hU.box _ hs _) (hU.box t (hs₁0.trans ht) _) z.2).trans
        (mul_le_mul_of_nonneg_right (le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) k2) (tp_pos p z.2).le)
      have := (hslow (t - s₁) hs s₁ ⟨hs₁0, hs₁1⟩ z.1).1
      rwa [sub_add_cancel] at this
    refine PB.mono (PB.congr (k3.add k4) ?_) (by linarith : κ / 2 + κ / 2 ≤ κ)
    filter_upwards [hlate t ht] with z hz
    rw [hz]; ring

end GasFollowsEuler.LayerAux
