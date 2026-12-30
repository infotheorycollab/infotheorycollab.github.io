import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.GaussTri
import InfoTheory.PaperProofs.LdpMinimaxKlSharpSupport.LdpLimit

/-!
# Weak-privacy lower limits (Theorem 5, lower bounds)
-/

open scoped BigOperators ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory

namespace InfoTheory.PaperProofs.LdpMinimaxKlSharp

/-- Poisson law with real rate. -/
noncomputable def poi (r : ℝ) : Measure ℕ := poissonMeasure r.toNNReal

instance (r : ℝ) : IsProbabilityMeasure (poi r) := by unfold poi; infer_instance

lemma poi_singleton {r : ℝ} (hr : 0 ≤ r) (m : ℕ) : poi r {m} = ENNReal.ofReal (poiP r m) := by
  rw [poi, poissonMeasure_singleton, Real.coe_toNNReal r hr]; rfl

/-- **Poisson interpolation profile** `V_P(λ) = inf_v sup_{h ≥ 0} E_{Y ~ Pois(λ+h)} φ(h, v(Y))`. -/
noncomputable def VP (lam : ℝ) : ℝ≥0∞ :=
  mmx (fun h : Set.Ici (0:ℝ) => poi (lam + h)) (fun h (_ : Unit) => (h : ℝ))

lemma poi_ac {r s : ℝ} (hs : 0 < s) : poi r ≪ poi s := by
  intro A hA
  have : A = ∅ := by
    by_contra hne
    obtain ⟨m, hm⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have h1 : poi s {m} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hm) hA
    rw [poi_singleton hs.le, ENNReal.ofReal_eq_zero] at h1
    have h2 : 0 < poiP s m := by unfold poiP; positivity
    linarith
  rw [this, measure_empty]

theorem VP_eq_iSup_bayes {lam : ℝ} (hl : 0 ≤ lam) :
    VP lam = ⨆ (M : ℕ) (θ : Fin M → Set.Ici (0:ℝ)) (w : Fin M → ℝ≥0) (_ : ∑ j, w j = 1),
      bayes (fun j => poi (lam + θ j)) (fun j (_ : Unit) => (θ j : ℝ)) w :=
  mmx_eq_iSup_bayes (P := fun h : Set.Ici (0:ℝ) => poi (lam + h)) (H := fun h (_ : Unit) => (h : ℝ))
    ⟨1, Set.mem_Ici.mpr zero_le_one⟩ (fun θ => poi_ac (by show 0 < lam + 1; linarith)) fun θ _ => θ.2

variable {J : Type*} [Fintype J]

/-- Passage from scalar Bernoulli Bayes limits to the unrestricted LDP risk. -/
theorem lower_frame {d : ℕ} {N : ℕ → ℕ} {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {h : J → ℝ} (hh : ∀ l, 0 ≤ h l) (w : J → ℝ≥0) (hw : ∑ l, w l = 1) {β : ℝ≥0∞}
    (hβ : ∀ (i : Fin d) (H : Fin d → J),
      β ≤ liminf (fun j => ENNReal.ofReal (seqG (N j) (simQ (ε j) h (L j) i H) h fun l => w l)) atTop) :
    (d : ℝ≥0∞) * β ≤ liminf (fun j => ENNReal.ofReal (L j) * ldpRisk (d + 1) (ε j) (N j)) atTop := by
  rcases Nat.eq_zero_or_pos d with h0 | h0
  · subst h0; simp
  have hd0 : (d : ℝ≥0∞) ≠ 0 := by exact_mod_cast h0.ne'
  have hdt : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt)]
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl hd0) (Or.inl hdt), mul_comm]
  have h1 : ∀ᶠ j in atTop, ∀ (i : Fin d) (H : Fin d → J),
      c ≤ ENNReal.ofReal (seqG (N j) (simQ (ε j) h (L j) i H) h fun l => w l) :=
    eventually_all.mpr fun i => eventually_all.mpr fun H =>
      (eventually_lt_of_lt_liminf (hc.trans_le (hβ i H))).mono fun _ h => h.le
  have h2 : ∀ᶠ j in atTop, ∀ H : Fin d → J, ∑ i, h (H i) < L j :=
    eventually_all.mpr fun H => hL.eventually_gt_atTop _
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [h1, h2, hL.eventually_gt_atTop 0] with j h3 h4 h5
  have hL0 := (ENNReal.ofReal_pos.mpr h5).ne'
  unfold ldpRisk
  rw [ENNReal.mul_iInf_of_ne hL0 ENNReal.ofReal_ne_top]
  refine le_iInf fun m => ?_
  rw [ENNReal.mul_iInf_of_ne hL0 ENNReal.ofReal_ne_top]
  refine le_iInf fun Q => ?_
  rw [ENNReal.mul_iInf_of_ne hL0 ENNReal.ofReal_ne_top]
  exact le_iInf fun hQ => ldp_prior_lower (hε j) Q hQ (N j) h5 hh w hw h4 h3

lemma tendsto_frac {d : ℕ} (h : J → ℝ) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (i : Fin d) (H : Fin d → J) :
    Tendsto (fun j => 1 - ∑ l ∈ Finset.univ.erase i, h (H l) / L j) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j => ∑ l ∈ Finset.univ.erase i, h (H l) / L j) atTop (𝓝 (∑ l ∈ Finset.univ.erase i, (0:ℝ))) :=
    tendsto_finsetSum _ fun l _ => hL.const_div_atTop _
  simpa using h1.const_sub 1

lemma tendsto_frac' {d : ℕ} (h : J → ℝ) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop) (i : Fin d) (H : Fin d → J) (c : ℝ) :
    Tendsto (fun j => c / (1 - ∑ l ∈ Finset.univ.erase i, h (H l) / L j)) atTop (𝓝 c) := by
  have h1 : Tendsto (fun j => c / (1 - ∑ l ∈ Finset.univ.erase i, h (H l) / L j)) atTop (𝓝 (c / 1)) :=
    tendsto_const_nhds.div (tendsto_frac h hL i H) one_ne_zero
  rwa [div_one] at h1

lemma tendsto_dratio {E : ℕ → ℝ} (hE : Tendsto E atTop atTop) :
    Tendsto (fun j => (E j - 1) / (E j + 1)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j => 1 - 2 / (E j + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_atTop_add_const_right _ 1 hE).const_div_atTop 2).const_sub 1
  refine h1.congr' ?_
  filter_upwards [hE.eventually_gt_atTop 0] with j hj
  have : E j + 1 ≠ 0 := by linarith
  field_simp; ring

lemma tendsto_Eratio {E : ℕ → ℝ} (hE : Tendsto E atTop atTop) (c : ℝ) :
    Tendsto (fun j => E j / (E j + c)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun j => 1 - c / (E j + c)) atTop (𝓝 1) := by
    simpa using ((tendsto_atTop_add_const_right _ c hE).const_div_atTop c).const_sub 1
  refine h1.congr' ?_
  filter_upwards [hE.eventually_gt_atTop (-c)] with j hj
  have : E j + c ≠ 0 := by linarith
  field_simp; ring

/-- **Poisson-window lower bound** over all `ε`-LDP channels. -/
theorem weak_lower_poisson (d : ℕ) {N : ℕ → ℕ} {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hN : Tendsto N atTop atTop)
    (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop) {lam : ℝ} (hl : 0 ≤ lam)
    (hlam : Tendsto (fun j => (N j : ℝ) / Real.exp (ε j)) atTop (𝓝 lam)) :
    (d : ℝ≥0∞) * VP lam ≤ liminf (fun j => (N j : ℝ≥0∞) * ldpRisk (d + 1) (ε j) (N j)) atTop := by
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  rw [VP_eq_iSup_bayes hl]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun M => iSup_le fun θ => iSup_le fun w => iSup_le fun hw => ?_
  have hθ : ∀ l, 0 ≤ (θ l : ℝ) := fun l => (θ l).2
  have hmain := lower_frame (d := d) (N := N) hε hNr hθ w hw
    (β := bayes (fun j => poi (lam + θ j)) (fun j (_ : Unit) => (θ j : ℝ)) w) fun i H => ?_
  · simpa only [ENNReal.ofReal_natCast] using hmain
  have hgood : ∀ᶠ j in atTop, ∀ H : Fin d → Fin M, ∑ i, (θ (H i) : ℝ) < N j :=
    eventually_all.mpr fun H => hNr.eventually_gt_atTop _
  obtain ⟨j₀, hj₀⟩ := (hgood.and (hNr.eventually_gt_atTop 0)).exists_forall_of_atTop
  -- shift to indices where the prior is feasible
  have hsh : Tendsto (fun j => j + j₀) atTop atTop := tendsto_add_atTop_nat j₀
  have hq := fun j l => simQ_mem (hε (j + j₀)) hθ (hj₀ (j + j₀) (Nat.le_add_left _ _)).2
    (hj₀ (j + j₀) (Nat.le_add_left _ _)).1 i H l
  have hrate : ∀ l, Tendsto (fun j => (N j : ℝ) * simQ (ε j) (fun l => (θ l : ℝ)) (N j) i H l) atTop (𝓝 (lam + θ l)) := by
    intro l
    have h1 : Tendsto (fun j => (N j : ℝ) / (Real.exp (ε j) + 1)) atTop (𝓝 lam) := by
      have := hlam.mul (tendsto_Eratio hE 1)
      rw [mul_one] at this
      refine this.congr fun j => ?_
      have := (Real.exp_pos (ε j)).ne'
      have h2 : Real.exp (ε j) + 1 ≠ 0 := by positivity
      field_simp
    have h2 := (tendsto_dratio hE).mul (tendsto_frac' (fun l => (θ l : ℝ)) hNr i H (θ l : ℝ))
    rw [one_mul] at h2
    refine (h1.add h2).congr' ?_
    filter_upwards [hNr.eventually_gt_atTop 0] with j hj
    unfold simQ
    set t := 1 - ∑ l ∈ Finset.univ.erase i, (θ (H l) : ℝ) / N j
    set D := (Real.exp (ε j) - 1) / (Real.exp (ε j) + 1)
    have : (N j : ℝ) * (D * ((θ l : ℝ) / N j / t)) = D * ((θ l : ℝ) / t) := by
      rw [div_right_comm]; field_simp
    rw [mul_add, this]; ring
  have hF := poisson_le_liminf_binG (hN.comp hsh) (q := fun j => simQ (ε (j + j₀)) (fun l => (θ l : ℝ)) (N (j + j₀)) i H)
    (r := fun l => lam + θ l) (fun l => add_nonneg hl (hθ l)) (fun j l => (hq j l).1.le) (fun j l => (hq j l).2.le)
    (fun l => (hrate l).comp hsh) hθ w
  refine (bayes_le_tsum_gG (P := fun l => poi (lam + θ l)) (g := fun l m => poiP (lam + θ l) m)
    (fun l m => poiP_nonneg (add_nonneg hl (hθ l)) m) (fun l m => poi_singleton (add_nonneg hl (hθ l)) m)
    (fun l => inferInstance) hθ w hw).trans (hF.trans (le_of_eq ?_))
  rw [← Filter.liminf_nat_add (fun j => ENNReal.ofReal (seqG (N j) (simQ (ε j) (fun l => (θ l : ℝ)) (N j) i H)
    (fun l => (θ l : ℝ)) fun l => w l)) j₀]
  refine liminf_congr (Eventually.of_forall fun j => ?_)
  simp only [Function.comp]
  rw [seqG_eq_binG (fun l => (hq j l).1.le) (fun l => (hq j l).2.le) _ fun l => (w l).coe_nonneg]

/-- Gaussian-window scaling `√n (E - 1) / √E`. -/
noncomputable def Hn (ε : ℝ) (n : ℕ) : ℝ := Real.sqrt n * (Real.exp ε - 1) / Real.sqrt (Real.exp ε)

lemma Hn_tendsto {N : ℕ → ℕ} {ε : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop) : Tendsto (fun j => Hn (ε j) (N j)) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_sqrt_natCast hN)
  filter_upwards [hE.eventually_ge_atTop 4] with j hj
  unfold Hn
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (Real.exp_pos _))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith

/-- **Gaussian-window lower bound** over all `ε`-LDP channels. -/
theorem weak_lower_gauss (d : ℕ) {N : ℕ → ℕ} {ε : ℕ → ℝ} (hε : ∀ j, 0 < ε j) (hN : Tendsto N atTop atTop)
    (hE : Tendsto (fun j => Real.exp (ε j)) atTop atTop)
    (hlam : Tendsto (fun j => (N j : ℝ) / Real.exp (ε j)) atTop atTop) :
    (d : ℝ≥0∞) * V1e ≤ liminf (fun j => ENNReal.ofReal (Hn (ε j) (N j)) * ldpRisk (d + 1) (ε j) (N j)) atTop := by
  have hNr : Tendsto (fun j => (N j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  have hLt := Hn_tendsto hN hE
  rw [V1e, gaussV_eq_iSup_bayes Matrix.PosDef.one]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun M => iSup_le fun θ => iSup_le fun w => iSup_le fun hw => ?_
  let g : Fin M → ℝ := fun l => (θ l).1 0
  have hθ : ∀ l, 0 ≤ g l := fun l => (θ l).2 0
  have hθe : ∀ l, (θ l).1 = fun _ => g l := fun l => by
    funext x; rw [Subsingleton.elim x 0]
  simp only [hθe]
  refine lower_frame (d := d) (N := N) hε hLt hθ w hw fun i H => ?_
  have hgood : ∀ᶠ j in atTop, ∀ H : Fin d → Fin M, ∑ i, g (H i) < Hn (ε j) (N j) :=
    eventually_all.mpr fun H => hLt.eventually_gt_atTop _
  obtain ⟨j₀, hj₀⟩ := (hgood.and (hLt.eventually_gt_atTop 0)).exists_forall_of_atTop
  have hsh : Tendsto (fun j => j + j₀) atTop atTop := tendsto_add_atTop_nat j₀
  have hq := fun j l => simQ_mem (hε (j + j₀)) hθ (hj₀ (j + j₀) (Nat.le_add_left _ _)).2
    (hj₀ (j + j₀) (Nat.le_add_left _ _)).1 i H l
  let b : ℕ → ℝ := fun j => 1 / (Real.exp (ε j) + 1)
  have hE1 := tendsto_atTop_add_const_right _ (1:ℝ) hE
  have hb0 : ∀ j, 0 < b j := fun j => by simp only [b]; positivity
  have hb1 : ∀ j, b j < 1 := fun j => by
    simp only [b]; rw [div_lt_one (by positivity)]; linarith [Real.exp_pos (ε j)]
  have hb : Tendsto b atTop (𝓝 0) := hE1.const_div_atTop 1
  have hNb : Tendsto (fun j => (N j : ℝ) * b j) atTop atTop := by
    have := hlam.atTop_mul_pos one_pos (tendsto_Eratio hE 1)
    refine this.congr fun j => ?_
    have := (Real.exp_pos (ε j)).ne'
    have h2 : Real.exp (ε j) + 1 ≠ 0 := by positivity
    simp only [b]; field_simp
  have hrate : ∀ l, Tendsto (fun j => (N j : ℝ) * (simQ (ε j) g (Hn (ε j) (N j)) i H l - b j) /
      Real.sqrt (N j * b j)) atTop (𝓝 (g l)) := by
    intro l
    have h1 : Tendsto (fun j => Real.sqrt (Real.exp (ε j) / (Real.exp (ε j) + 1))) atTop (𝓝 1) := by
      have := (Real.continuous_sqrt.tendsto 1).comp (tendsto_Eratio hE 1)
      rwa [Real.sqrt_one] at this
    have h2 := h1.mul (tendsto_frac' g hLt i H (g l))
    rw [one_mul] at h2
    refine h2.congr' ?_
    filter_upwards [hNr.eventually_gt_atTop 0, hE.eventually_gt_atTop 1] with j hj hj1
    unfold simQ
    set t := 1 - ∑ l ∈ Finset.univ.erase i, g (H l) / Hn (ε j) (N j)
    set F := Real.exp (ε j)
    have hF : 0 < F := by linarith
    have e1 : Real.sqrt (N j * b j) = Real.sqrt (N j) / Real.sqrt (F + 1) := by
      simp only [b]; rw [mul_one_div, Real.sqrt_div (Nat.cast_nonneg _)]
    have s1 : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
    have s2 : 0 < Real.sqrt (F + 1) := Real.sqrt_pos.mpr (by linarith)
    have s3 : 0 < Real.sqrt (N j : ℝ) := Real.sqrt_pos.mpr hj
    have q2 : F + 1 = Real.sqrt (F + 1) * Real.sqrt (F + 1) := (Real.mul_self_sqrt (by linarith)).symm
    have q3 : (N j : ℝ) = Real.sqrt (N j) * Real.sqrt (N j) := (Real.mul_self_sqrt hj.le).symm
    have hF1 : F - 1 ≠ 0 := by linarith
    have e2 : (1 / (F + 1) + (F - 1) / (F + 1) * (g l / Hn (ε j) (N j) / t) - b j) =
        (F - 1) / (F + 1) * (g l / Hn (ε j) (N j) / t) := by simp only [b]; ring
    rw [e2, e1, Real.sqrt_div hF.le]
    have hHn : Hn (ε j) (N j) = Real.sqrt (N j) * (F - 1) / Real.sqrt F := rfl
    rw [hHn]
    generalize Real.sqrt F = x at *
    generalize hy : Real.sqrt (F + 1) = y at *
    generalize hz : Real.sqrt (N j : ℝ) = z at *
    rw [q2, q3, div_right_comm (g l)]
    generalize g l / t = u
    field_simp
  have hF := gauss_le_liminf_seqG (hN.comp hsh) (fun j => hb0 (j + j₀)) (fun j => hb1 (j + j₀)) (hb.comp hsh)
    (hNb.comp hsh) (q := fun j => simQ (ε (j + j₀)) g (Hn (ε (j + j₀)) (N (j + j₀))) i H)
    (fun j l => (hq j l).1) (fun j l => (hq j l).2) hθ (fun l => (hrate l).comp hsh) w hw
  refine hF.trans (le_of_eq ?_)
  exact Filter.liminf_nat_add (fun j => ENNReal.ofReal (seqG (N j) (simQ (ε j) g (Hn (ε j) (N j)) i H) g fun l => w l)) j₀

end InfoTheory.PaperProofs.LdpMinimaxKlSharp
