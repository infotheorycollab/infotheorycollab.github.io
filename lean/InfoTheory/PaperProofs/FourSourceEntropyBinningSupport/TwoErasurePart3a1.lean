import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart2c
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Minimax
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConverseTools
import Mathlib.Analysis.Convex.Caratheodory

/-!
# Theorem 4 (Part 3a): Legendre–Fenchel Conjugate, Converse Bracket, and Compactness of `RmBounded`

Establishes:
1. Properties of the Legendre–Fenchel conjugate `erasureConj` of the erasure profile `G(q)`.
2. The arbitrary-alphabet converse bracket (`two_erasure_converse_bracket`):
   `max_{t ∈ [0, L]} (ℓ(t) - C(t)) ≤ g_Y ≤ max_{(t, u) ∈ K} (u - C(t))`
   via Csiszár's sum identity (`mutualInfo_diff_csiszar`) and `bilinear_minimax` on `K × epi(G)`.
3. Compactness of `RmBounded P m B` (`RmBounded_isCompact`) and `convexHull ℝ (RmBounded P m B)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 1. Legendre–Fenchel Conjugate of the Erasure Profile -/

/-- The Legendre–Fenchel conjugate `C(t) = sup_{q ∈ [0, 1]} (q t - G(q))` of `erasureProfile`. -/
noncomputable def erasureConj {X : Type} [Fintype X] (PX : ProbDist X) (n K : ℕ)
    (f : (Fin n → X) → Fin K) (t : ℝ) : ℝ :=
  sSup ((fun q => q * t - erasureProfile PX n K f q) '' Set.Icc (0 : ℝ) 1)

private lemma convexOn_subgrad_of_hasDerivAt {G : ℝ → ℝ}
    (hGconv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) G) {q g : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hg : HasDerivAt G g q) :
    ∀ q' ∈ Set.Icc (0 : ℝ) 1, G q + g * (q' - q) ≤ G q' := by
  intro q' hq'
  rcases lt_trichotomy q' q with hlt | rfl | hgt
  · have hlim : Filter.Tendsto (slope G q) (nhdsWithin q (Set.Iio q)) (nhds g) :=
      (hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsWithin_mono q fun x (hx : x < q) => ne_of_lt hx)
    have hge : ∀ᶠ x in nhdsWithin q (Set.Iio q), (G q' - G q) / (q' - q) ≤ slope G q x := by
      filter_upwards [Ioo_mem_nhdsLT hlt] with x hx
      rw [slope_def_field]
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hq'.1 hx.1.le, le_trans hx.2.le hq.2⟩
      exact hGconv.secant_mono hq hq' hx_mem (ne_of_lt hlt) (ne_of_lt hx.2) hx.1.le
    have hle : (G q' - G q) / (q' - q) ≤ g := ge_of_tendsto hlim hge
    have hneg : q' - q < 0 := sub_neg.mpr hlt
    have := (div_le_iff_of_neg hneg).mp hle
    linarith
  · simp
  · have hlim : Filter.Tendsto (slope G q) (nhdsWithin q (Set.Ioi q)) (nhds g) :=
      (hasDerivAt_iff_tendsto_slope.mp hg).mono_left (nhdsWithin_mono q fun x (hx : q < x) => ne_of_gt hx)
    have hle_ev : ∀ᶠ x in nhdsWithin q (Set.Ioi q), slope G q x ≤ (G q' - G q) / (q' - q) := by
      filter_upwards [Ioo_mem_nhdsGT hgt] with x hx
      rw [slope_def_field]
      have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans hq.1 hx.1.le, le_trans hx.2.le hq'.2⟩
      exact hGconv.secant_mono hq hx_mem hq' (ne_of_gt hx.1) (ne_of_gt hgt) hx.2.le
    have hle : g ≤ (G q' - G q) / (q' - q) := le_of_tendsto hlim hle_ev
    have hpos : 0 < q' - q := sub_pos.mpr hgt
    have := (le_div_iff₀ hpos).mp hle
    linarith

lemma erasureConj_properties {X : Type} [Fintype X] (PX : ProbDist X) {n K : ℕ} (hn : 1 ≤ n)
    (f : (Fin n → X) → Fin K) :
    let G := erasureProfile PX n K f
    let C := erasureConj PX n K f
    let L := shannonEntropy PX
    C 0 = 0 ∧
    C L = L - G 1 ∧
    (∀ t₁ t₂, t₁ ≤ t₂ → 0 ≤ C t₂ - C t₁ ∧ C t₂ - C t₁ ≤ t₂ - t₁) ∧
    Continuous C ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ t, q * t - C t ≤ G q) ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) L, q * t - C t = G q) := by
  intro G C L
  obtain ⟨hG0, hG1, hGderiv, hGconv⟩ := erasureProfile_properties PX hn f
  have hG_cont : ContinuousOn G (Set.Icc 0 1) := fun q hq => by
    obtain ⟨g, hg, _, _⟩ := hGderiv q hq
    exact hg.continuousAt.continuousWithinAt
  have hG_mono : MonotoneOn G (Set.Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hG_cont
      (fun q hq => by
        rw [interior_Icc] at hq
        obtain ⟨g, hg, _, _⟩ := hGderiv q ⟨hq.1.le, hq.2.le⟩
        exact hg.differentiableAt.differentiableWithinAt)
      (fun q hq => by
        rw [interior_Icc] at hq
        obtain ⟨g, hg, hg0, _⟩ := hGderiv q ⟨hq.1.le, hq.2.le⟩
        rw [hg.deriv]; exact hg0)
  have hG_lip : ∀ q₁ ∈ Set.Icc (0 : ℝ) 1, ∀ q₂ ∈ Set.Icc (0 : ℝ) 1, q₁ ≤ q₂ →
      G q₂ - G q₁ ≤ L * (q₂ - q₁) := fun q₁ hq₁ q₂ hq₂ hle => by
    have hsub : MonotoneOn (fun q => L * q - G q) (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        ((continuous_const.mul continuous_id).continuousOn.sub hG_cont)
        (fun q hq => by
          rw [interior_Icc] at hq
          obtain ⟨g, hg, _, _⟩ := hGderiv q ⟨hq.1.le, hq.2.le⟩
          exact (((hasDerivAt_id q).const_mul L).sub hg).differentiableAt.differentiableWithinAt)
        (fun q hq => by
          rw [interior_Icc] at hq
          obtain ⟨g, hg, _, hgL⟩ := hGderiv q ⟨hq.1.le, hq.2.le⟩
          have hd : HasDerivAt (fun q => L * q - G q) (L * 1 - g) q :=
            ((hasDerivAt_id q).const_mul L).sub hg
          rw [hd.deriv]; linarith)
    have := hsub hq₁ hq₂ hle; dsimp only at this; linarith
  have hIcc_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, le_rfl, zero_le_one⟩
  have hbdd : ∀ t, BddAbove ((fun q => q * t - G q) '' Set.Icc (0 : ℝ) 1) := fun t => by
    have hcmp : IsCompact ((fun q => q * t - G q) '' Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.image_of_continuousOn (((continuous_id.mul continuous_const).continuousOn).sub hG_cont)
    exact hcmp.bddAbove
  have hle_C : ∀ t, ∀ q ∈ Set.Icc (0 : ℝ) 1, q * t - G q ≤ C t := fun t q hq =>
    le_csSup (hbdd t) ⟨q, hq, rfl⟩
  have hC_le : ∀ t M, (∀ q ∈ Set.Icc (0 : ℝ) 1, q * t - G q ≤ M) → C t ≤ M := fun t M hM =>
    csSup_le (hIcc_ne.image _) (by rintro _ ⟨q, hq, rfl⟩; exact hM q hq)
  have hC0 : C 0 = 0 := by
    apply le_antisymm
    · refine hC_le 0 0 fun q hq => ?_
      have hnn : 0 ≤ G q := by rw [← hG0]; exact hG_mono ⟨le_rfl, zero_le_one⟩ hq hq.1
      linarith
    · have := hle_C 0 0 ⟨le_rfl, zero_le_one⟩; linarith [hG0]
  have hCL : C L = L - G 1 := by
    apply le_antisymm
    · refine hC_le L (L - G 1) fun q hq => ?_
      have := hG_lip q hq 1 ⟨zero_le_one, le_rfl⟩ hq.2; linarith
    · have := hle_C L 1 ⟨zero_le_one, le_rfl⟩; linarith
  have hClip : ∀ t₁ t₂, t₁ ≤ t₂ → 0 ≤ C t₂ - C t₁ ∧ C t₂ - C t₁ ≤ t₂ - t₁ := fun t₁ t₂ hle => by
    constructor
    · have : C t₁ ≤ C t₂ := hC_le t₁ (C t₂) fun q hq => by
        have := hle_C t₂ q hq
        have : q * t₁ ≤ q * t₂ := mul_le_mul_of_nonneg_left hle hq.1
        linarith
      linarith
    · have : C t₂ ≤ C t₁ + (t₂ - t₁) := hC_le t₂ (C t₁ + (t₂ - t₁)) fun q hq => by
        have := hle_C t₁ q hq
        have : q * (t₂ - t₁) ≤ 1 * (t₂ - t₁) := mul_le_mul_of_nonneg_right hq.2 (sub_nonneg.mpr hle)
        linarith
      linarith
  have hC_cont : Continuous C := by
    rw [Metric.continuous_iff]
    intro t ε hε
    refine ⟨ε, hε, fun t' ht' => ?_⟩
    rw [Real.dist_eq] at ht' ⊢
    rcases le_total t t' with hle | hle
    · have h := hClip t t' hle
      rw [abs_of_nonneg h.1]; rw [abs_of_nonneg (sub_nonneg.mpr hle)] at ht'; linarith
    · have h := hClip t' t hle
      rw [abs_sub_comm, abs_of_nonneg h.1]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at ht'; linarith
  have hduality : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∀ t, q * t - C t ≤ G q := fun q hq t => by
    linarith [hle_C t q hq]
  have hattain : ∀ q ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) L, q * t - C t = G q := by
    intro q hq
    obtain ⟨g, hg, hg0, hgL⟩ := hGderiv q hq
    refine ⟨g, ⟨hg0, hgL⟩, ?_⟩
    -- By convexity of G on [0, 1], G(q') ≥ G(q) + g * (q' - q) for all q' ∈ [0, 1]!
    have hsubgrad : ∀ q' ∈ Set.Icc (0 : ℝ) 1, G q + g * (q' - q) ≤ G q' :=
      convexOn_subgrad_of_hasDerivAt hGconv hq hg
    have hC_le_g : C g ≤ q * g - G q := hC_le g (q * g - G q) fun q' hq' => by linarith [hsubgrad q' hq']
    have hC_ge_g : q * g - G q ≤ C g := hle_C g q hq
    linarith
  exact ⟨hC0, hCL, hClip, hC_cont, hduality, hattain⟩

/-! ### 2. Converse Bracket via Csiszár's Sum Identity and `bilinear_minimax` -/

/-- For any single-letter Markov chain `U - X - E_q(X)`, `I(U; E_q(X)) = q * I(U; X)`. -/
lemma mutualInfo_erasure_channel {X U : Type} [Fintype X] [DecidableEq X] [Fintype U]
    (PX : ProbDist X) (Q : Channel X U) (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    let J := coupleAux (jointOfChannel PX (erasureChannelGen q hq0 hq1)) Q
    mutualInfo (J.map (fun t => (t.1, t.2.2))) = q * mutualInfo (J.map (fun t => (t.1, t.2.1))) := by
  classical
  intro J
  let P0 : ProbDist (X × (∀ _ : Fin 1, Option X)) :=
    (jointOfChannel PX (erasureChannelGen q hq0 hq1)).map (fun xy => (xy.1, fun _ => xy.2))
  obtain ⟨w, post, havg, hHX, hHY⟩ := source_posterior_decomp P0 Q
  have hP0_fst : P0.fst = PX := by
    dsimp only [P0]; rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
    change (jointOfChannel PX (erasureChannelGen q hq0 hq1)).map Prod.fst = PX
    rw [← fst_eq_map]; exact jointOfChannel_fst PX _
  have hsrc : ∀ x, 0 < PX.pmf x → sourceChannel P0 0 x = erasureChannelGen q hq0 hq1 x := by
    intro x hpos; apply ProbDist.ext_pmf; funext o
    have hpos' : 0 < P0.fst.pmf x := by rwa [hP0_fst]
    dsimp only [sourceChannel]; rw [dif_pos hpos']; dsimp only; rw [hP0_fst]
    have hpmf : (P0.map (fun t => (t.1, t.2 0))).pmf (x, o) = PX.pmf x * (erasureChannelGen q hq0 hq1 x).pmf o := by
      have hm : P0.map (fun t => (t.1, t.2 0)) = jointOfChannel PX (erasureChannelGen q hq0 hq1) := by
        dsimp only [P0]; rw [InfoTheory.Bridge.map_comp_eq]
        apply ProbDist.ext_pmf; funext xo; dsimp only [ProbDist.map]
        rw [Finset.sum_eq_single xo]
        · simp
        · intro a _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hm]; rfl
    rw [hpmf]; field_simp [hpos.ne']
  have hpost_eq : ∀ u, 0 < w.pmf u →
      pushforward (post u) (sourceChannel P0 0) = pushforward (post u) (erasureChannelGen q hq0 hq1) := by
    intro u hu; apply ProbDist.ext_pmf; funext o
    dsimp only [pushforward, ProbDist.snd, jointOfChannel]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : 0 < PX.pmf x
    · rw [hsrc x hx]
    · have hx0 : PX.pmf x = 0 := le_antisymm (not_lt.mp hx) (PX.nonneg x)
      have havg_x := havg x; rw [hP0_fst, hx0] at havg_x
      have hle : w.pmf u * (post u).pmf x ≤ ∑ u', w.pmf u' * (post u').pmf x :=
        Finset.single_le_sum (fun u' _ => mul_nonneg (w.nonneg u') ((post u').nonneg x)) (Finset.mem_univ u)
      have h0 : (post u).pmf x = 0 := by nlinarith [(post u).nonneg x]
      simp [h0]
  have hEq_H : shannonEntropy (pushforward PX (erasureChannelGen q hq0 hq1)) =
      binaryEntropy q + q * shannonEntropy PX := shannonEntropy_pushforward_erasure PX q hq0 hq1
  have hHY_val : condEntropy (J.map (fun t => (t.2.2, t.1))) =
      binaryEntropy q + q * condEntropy (J.map (fun t => (t.2.1, t.1))) := by
    have h1 : J.map (fun t => (t.2.2, t.1)) = (coupleAux P0 Q).map (fun t => (t.2.2 0, t.1)) := by
      apply ProbDist.ext_pmf; funext ⟨o, u⟩
      dsimp only [J, P0, ProbDist.map, coupleAux]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Fintype.sum_prod_type]
          trans ∑ x : X, ∑ y : Option X,
              if (y, u) = (o, u) then (jointOfChannel PX (erasureChannelGen q hq0 hq1)).pmf (x, y) * (Q x).pmf u else 0
          · refine Finset.sum_congr rfl fun x _ => ?_
            dsimp only
            let e1 : (Fin 1 → Option X) ≃ Option X :=
              { toFun := fun f => f 0, invFun := fun y _ => y
                left_inv := fun f => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl }
            refine Fintype.sum_equiv e1 _ _ fun f => ?_
            dsimp only [e1, Equiv.coe_fn_mk]
            have hf : (fun _ : Fin 1 => f 0) = f := funext fun i => by fin_cases i; rfl
            by_cases hy : (f 0, u) = (o, u)
            · simp only [hy, ↓reduceIte]; congr 1
              rw [Finset.sum_eq_single (x, f 0)]
              · simp [hf]
              · intro a _ hne; simp [show (a.1, fun _ : Fin 1 => a.2) ≠ (x, f) from fun h =>
                  hne (Prod.ext (Prod.mk.inj h).1 (by have := congrFun (Prod.mk.inj h).2 0; exact this))]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp [hy]
          · symm; rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
              dsimp only; split_ifs <;> rfl
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : J.map (fun t => (t.2.1, t.1)) = (coupleAux P0 Q).map (fun t => (t.2.1, t.1)) := by
      apply ProbDist.ext_pmf; funext ⟨x, u⟩
      dsimp only [J, P0, ProbDist.map, coupleAux]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
          · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · simp only [↓reduceIte, ← Finset.sum_mul]
              congr 1; symm
              let e1 : (Fin 1 → Option X) ≃ Option X :=
                { toFun := fun f => f 0, invFun := fun y _ => y
                  left_inv := fun f => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl }
              refine Fintype.sum_equiv e1 _ _ fun f => ?_
              dsimp only [e1, Equiv.coe_fn_mk]
              have hf : (fun _ : Fin 1 => f 0) = f := funext fun i => by fin_cases i; rfl
              rw [Finset.sum_eq_single (x, f 0)]
              · simp [hf]
              · intro a _ hne; simp [show (a.1, fun _ : Fin 1 => a.2) ≠ (x, f) from fun h =>
                  hne (Prod.ext (Prod.mk.inj h).1 (congrFun (Prod.mk.inj h).2 0))]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2, hHY 0, hHX]
    trans ∑ u, w.pmf u * (binaryEntropy q + q * shannonEntropy (post u))
    · refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hu : 0 < w.pmf u
      · rw [hpost_eq u hu, shannonEntropy_pushforward_erasure (post u) q hq0 hq1]
      · have hu0 : w.pmf u = 0 := le_antisymm (not_lt.mp hu) (w.nonneg u)
        simp [hu0]
    · simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, w.sum_one, one_mul,
        ← mul_assoc, mul_comm _ q, mul_assoc, ← Finset.mul_sum]
  rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
    mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
  have hswY : (J.map (fun t => (t.1, t.2.2))).map Prod.swap = J.map (fun t => (t.2.2, t.1)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have hswX : (J.map (fun t => (t.1, t.2.1))).map Prod.swap = J.map (fun t => (t.2.1, t.1)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have hfstY : (J.map (fun t => (t.2.2, t.1))).fst = pushforward PX (erasureChannelGen q hq0 hq1) := by
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
    have hm := congrArg (fun d => d.map Prod.snd) (coupleAux_marg (jointOfChannel PX (erasureChannelGen q hq0 hq1)) Q)
    rw [InfoTheory.Bridge.map_comp_eq] at hm; exact hm.trans (snd_eq_map _).symm
  have hfstX : (J.map (fun t => (t.2.1, t.1))).fst = PX := by
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
    have hm := congrArg (fun d => d.map Prod.fst) (coupleAux_marg (jointOfChannel PX (erasureChannelGen q hq0 hq1)) Q)
    rw [InfoTheory.Bridge.map_comp_eq] at hm; exact hm.trans ((fst_eq_map _).symm.trans (jointOfChannel_fst PX _))
  rw [hswY, hswX, hfstY, hfstX, hEq_H, hHY_val]; ring

private lemma mem_mutualInfoCurve_of_channel {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]
    (PX : ProbDist X) (W : Channel X Y) (Q : Channel X U) :
    (mutualInfo ((coupleAux (jointOfChannel PX W) Q).map (fun t => (t.1, t.2.1))),
     mutualInfo ((coupleAux (jointOfChannel PX W) Q).map (fun t => (t.1, t.2.2)))) ∈ mutualInfoCurve PX W := by
  refine ⟨U, ‹Fintype U›, Q, ?_⟩
  exact Prod.ext
    (congrArg mutualInfo (ProbDist.ext_pmf (funext fun _ => rfl)))
    (congrArg mutualInfo (ProbDist.ext_pmf (funext fun _ => rfl)))

set_option maxHeartbeats 800000 in
/-- **Converse Bracket for Theorem 4 (`eq:two-erasure-bracket`)**:
    For any finite `X, Y`, `PX : ProbDist X`, `W : Channel X Y`, and encoder `f : X^n → Fin K`,
    letting `G = erasureProfile PX n K f`, `C = erasureConj PX n K f`, and `g_Y = I(f(X^n); Y^n) / n`,
    we have
    `∀ t ∈ [0, H(X)], lowerBoundary PX W t - C t ≤ g_Y`
    and
    `g_Y ≤ sSup { p.2 - C p.1 | p ∈ mutualInfoCurve PX W }`. -/
theorem two_erasure_converse_bracket {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    (PX : ProbDist X) (W : Channel X Y) {n K : ℕ} (hn : 1 ≤ n) (f : (Fin n → X) → Fin K) :
    let L := shannonEntropy PX
    let C := erasureConj PX n K f
    let gY := mutualInfo ((prodDist (jointOfChannel PX W) n).map
      (fun z => (f (fun i => (z i).1), fun i => (z i).2))) / (n : ℝ)
    (∀ t ∈ Set.Icc (0 : ℝ) L, lowerBoundary PX W t - C t ≤ gY) ∧
    gY ≤ sSup { r : ℝ | ∃ p ∈ mutualInfoCurve PX W, r = p.2 - C p.1 } := by
  classical
  intro L C gY
  let G := erasureProfile PX n K f
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨hG0, hG1, hGderiv, hGconv⟩ := erasureProfile_properties PX hn f
  obtain ⟨hC0, hCL, hClip, hC_cont, hC_dual, hC_att⟩ := erasureConj_properties PX hn f
  -- Key Csiszár identity: for every q ∈ [0, 1], gY - G q is an average of u_i - q * t_i over (t_i, u_i) ∈ K!
  have hcsiszar : ∀ (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
      ∃ pts : Fin n → ℝ × ℝ, (∀ i, pts i ∈ mutualInfoCurve PX W) ∧
        gY - G q = (∑ i : Fin n, ((pts i).2 - q * (pts i).1)) / (n : ℝ) := by
    intro q hq0 hq1
    -- Couple X, Y, E_q independently given X
    let P_XYE : ProbDist (X × Y × Option X) :=
      { pmf := fun t => PX.pmf t.1 * (W t.1).pmf t.2.1 * (erasureChannelGen q hq0 hq1 t.1).pmf t.2.2
        nonneg := fun t => mul_nonneg (mul_nonneg (PX.nonneg _) ((W _).nonneg _)) ((erasureChannelGen _ _ _ _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type]
          trans ∑ x : X, PX.pmf x
          · refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_prod_type]
            trans ∑ y : Y, PX.pmf x * (W x).pmf y
            · refine Finset.sum_congr rfl fun y _ => by
                trans (PX.pmf x * (W x).pmf y) * ∑ o : Option X, (erasureChannelGen q hq0 hq1 x).pmf o
                · rw [Finset.mul_sum]
                · rw [(erasureChannelGen _ _ _ _).sum_one, mul_one]
            · rw [← Finset.mul_sum, (W x).sum_one, mul_one]
          · exact PX.sum_one }
    let Pn := prodDist P_XYE n
    let P_FYE : ProbDist (Fin K × (Fin n → Y) × (Fin n → Option X)) :=
      Pn.map (fun z => (f (fun i => (z i).1), fun i => (z i).2.1, fun i => (z i).2.2))
    have hYE_iid : P_FYE.map (fun t => fun i => (t.2.1 i, t.2.2 i)) = prodDist (P_XYE.map Prod.snd) n := by
      dsimp only [P_FYE, Pn]; rw [InfoTheory.Bridge.map_comp_eq, ← prodDist_map]; rfl
    have hdiff := mutualInfo_diff_csiszar P_FYE (P_XYE.map Prod.snd) hYE_iid
    -- Match I(F; Y^n) and I(F; E_q^n)
    have hFY : P_FYE.map (fun t => (t.1, t.2.1)) =
        (prodDist (jointOfChannel PX W) n).map (fun z => (f (fun i => (z i).1), fun i => (z i).2)) := by
      dsimp only [P_FYE, Pn]; rw [InfoTheory.Bridge.map_comp_eq]
      have hmarg : P_XYE.map (fun t => (t.1, t.2.1)) = jointOfChannel PX W := by
        apply ProbDist.ext_pmf; funext ⟨x, y⟩
        dsimp only [ProbDist.map, P_XYE, jointOfChannel]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
          · simp only [↓reduceIte, ← Finset.mul_sum, (erasureChannelGen _ _ _ _).sum_one, mul_one]
          · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hmarg, ← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
    have hFE : P_FYE.map (fun t => (t.1, t.2.2)) =
        (prodDist (jointOfChannel PX (erasureChannelGen q hq0 hq1)) n).map (fun z => (f (fun i => (z i).1), fun i => (z i).2)) := by
      dsimp only [P_FYE, Pn]; rw [InfoTheory.Bridge.map_comp_eq]
      have hmarg : P_XYE.map (fun t => (t.1, t.2.2)) = jointOfChannel PX (erasureChannelGen q hq0 hq1) := by
        apply ProbDist.ext_pmf; funext ⟨x, o⟩
        dsimp only [ProbDist.map, P_XYE, jointOfChannel]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single o]
          · simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum, (W x).sum_one, mul_one]
          · intro o' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [← hmarg, ← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
    -- For each i : Fin n, U_i := (F, Y_{< i}, E_{q, > i}) satisfies U_i - X_i - (Y_i, E_{q, i})!
    have hcoord : ∀ i : Fin n, ∃ (t_i u_i : ℝ), (t_i, u_i) ∈ mutualInfoCurve PX W ∧
        mutualInfo (P_FYE.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) = u_i ∧
        mutualInfo (P_FYE.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i))) = q * t_i := by
      intro i
      let U_i := Fin K × (Fin i.1 → Y) × (Fin (n - 1 - i.1) → Option X)
      letI : Fintype U_i := inferInstance
      let projU : (Fin n → X × Y × Option X) → U_i := fun z =>
        (f (fun j => (z j).1),
         InfoTheory.Bridge.prefixVec i (fun j => (z j).2.1),
         InfoTheory.Bridge.suffixVec i (fun j => (z j).2.2))
      -- Show Pn.map (fun z => (projU z, (z i).1, (z i).2.1, (z i).2.2)) factors as A(u, x) * W(y|x) * Eq(o|x)!
      let eSplit : (Fin n → X × Y × Option X) ≃ ((X × Y × Option X) × (∀ j : {j : Fin n // j ≠ i}, X × Y × Option X)) :=
        { toFun := fun z => (z i, fun j => z j.1)
          invFun := fun p j => if h : j = i then p.1 else p.2 ⟨j, h⟩
          left_inv := fun z => funext fun j => by by_cases h : j = i <;> simp [h]
          right_inv := fun ⟨a, r⟩ => Prod.ext (by simp) (funext fun ⟨j, hj⟩ => by simp [hj]) }
      -- Note: projU z depends ONLY on (z i).1 and (fun j : {j // j ≠ i} => z j)!
      let projU' : X → (∀ j : {j : Fin n // j ≠ i}, X × Y × Option X) → U_i := fun x r =>
        (f (fun j => if h : j = i then x else (r ⟨j, h⟩).1),
         fun j : Fin i.1 => (r ⟨⟨j.1, lt_trans j.2 i.2⟩, by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega⟩).2.1,
         fun j : Fin (n - 1 - i.1) => (r ⟨⟨i.1 + 1 + j.1, by omega⟩, by intro heq; have := congrArg Fin.val heq; dsimp only at this; omega⟩).2.2)
      let Q_i : Channel X U_i := fun x =>
        { pmf := fun u => ∑ r : (∀ j : {j : Fin n // j ≠ i}, X × Y × Option X),
            if projU' x r = u then ∏ j : {j : Fin n // j ≠ i}, P_XYE.pmf (r j) else 0
          nonneg := fun u => Finset.sum_nonneg fun r _ => by
            split_ifs
            · exact Finset.prod_nonneg fun _ _ => P_XYE.nonneg _
            · exact le_rfl
          sum_one := by
            rw [Finset.sum_comm]
            trans ∑ r : (∀ j : {j : Fin n // j ≠ i}, X × Y × Option X), ∏ j : {j : Fin n // j ≠ i}, P_XYE.pmf (r j)
            · refine Finset.sum_congr rfl fun r _ => ?_
              rw [Finset.sum_eq_single (projU' x r)]
              · exact if_pos rfl
              · intro u _ hne; exact if_neg (Ne.symm hne)
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [← Fintype.prod_sum]; exact Finset.prod_eq_one fun _ _ => P_XYE.sum_one }
      have hfactor : ∀ (u : U_i) (x : X) (y : Y) (o : Option X),
          (Pn.map (fun z => (projU z, z i))).pmf (u, x, y, o) =
          PX.pmf x * (W x).pmf y * (erasureChannelGen q hq0 hq1 x).pmf o * (Q_i x).pmf u := by
        intro u x y o
        dsimp only [ProbDist.map, Pn, prodDist, Q_i]
        trans ∑ p : (X × Y × Option X) × (∀ j : {j : Fin n // j ≠ i}, X × Y × Option X),
          if (projU' p.1.1 p.2, p.1) = (u, x, y, o) then
            P_XYE.pmf p.1 * ∏ j : {j : Fin n // j ≠ i}, P_XYE.pmf (p.2 j)
          else 0
        · refine Fintype.sum_equiv eSplit _ _ fun z => ?_
          dsimp only [eSplit, Equiv.coe_fn_mk]
          have hpu : projU z = projU' (z i).1 (fun j => z j.1) := by
            refine Prod.ext ?_ (Prod.ext rfl rfl)
            exact congrArg f (funext fun j => by by_cases h : j = i <;> simp [h])
          have hprod : (∏ j : Fin n, P_XYE.pmf (z j)) =
              P_XYE.pmf (z i) * ∏ j : {j : Fin n // j ≠ i}, P_XYE.pmf (z j.1) := by
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
            congr 1
            exact Finset.prod_subtype (Finset.univ.erase i) (p := fun j => j ≠ i)
              (fun j => Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))
              (fun j => P_XYE.pmf (z j))
          by_cases h : (projU z, z i) = (u, x, y, o)
          · have h' : (projU' (z i).1 (fun j => z j.1), z i) = (u, x, y, o) := by rwa [← hpu]
            rw [if_pos h, if_pos h', hprod]
          · have h' : (projU' (z i).1 (fun j => z j.1), z i) ≠ (u, x, y, o) := by rwa [← hpu]
            rw [if_neg h, if_neg h']
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single (x, y, o)]
          · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
            by_cases h : projU' x r = u <;> simp [h, P_XYE]
          · intro a _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
      have hUY : P_FYE.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i)) =
          (coupleAux (jointOfChannel PX W) Q_i).map (fun t => (t.1, t.2.2)) := by
        apply ProbDist.ext_pmf; funext ⟨u, y⟩
        have h1 : P_FYE.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i)) =
            (Pn.map (fun z => (projU z, z i))).map (fun p => (p.1, p.2.2.1)) := by
          dsimp only [P_FYE]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [h1]; dsimp only [ProbDist.map, coupleAux, jointOfChannel]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · rw [Fintype.sum_prod_type]; symm; rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_eq_single y]
            · symm; rw [Finset.sum_eq_single y]
              · dsimp only; simp only [↓reduceIte]
                trans ∑ o : Option X, (PX.pmf x * (W x).pmf y * (Q_i x).pmf u) * (erasureChannelGen q hq0 hq1 x).pmf o
                · rw [← Finset.mul_sum, (erasureChannelGen _ _ _ _).sum_one, mul_one]
                · refine Finset.sum_congr rfl fun o _ => ?_
                  have hfac := hfactor u x y o
                  dsimp only [ProbDist.map] at hfac
                  rw [hfac]; ring
              · intro y' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hUE : P_FYE.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i)) =
          (coupleAux (jointOfChannel PX (erasureChannelGen q hq0 hq1)) Q_i).map (fun t => (t.1, t.2.2)) := by
        apply ProbDist.ext_pmf; funext ⟨u, o⟩
        have h1 : P_FYE.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i)) =
            (Pn.map (fun z => (projU z, z i))).map (fun p => (p.1, p.2.2.2)) := by
          dsimp only [P_FYE]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [h1]; dsimp only [ProbDist.map, coupleAux, jointOfChannel]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · rw [Fintype.sum_prod_type]; symm; rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single o]
            · symm; rw [Finset.sum_eq_single o]
              · dsimp only; simp only [↓reduceIte]
                trans ∑ y : Y, (PX.pmf x * (erasureChannelGen q hq0 hq1 x).pmf o * (Q_i x).pmf u) * (W x).pmf y
                · rw [← Finset.mul_sum, (W x).sum_one, mul_one]
                · refine Finset.sum_congr rfl fun y _ => ?_
                  have hfac := hfactor u x y o
                  dsimp only [ProbDist.map] at hfac
                  rw [hfac]; ring
              · intro o' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro o' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hUX_eq : (coupleAux (jointOfChannel PX (erasureChannelGen q hq0 hq1)) Q_i).map (fun t => (t.1, t.2.1)) =
          (coupleAux (jointOfChannel PX W) Q_i).map (fun t => (t.1, t.2.1)) := by
        apply ProbDist.ext_pmf; funext ⟨u, x⟩
        dsimp only [ProbDist.map, coupleAux, jointOfChannel]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
            · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
              · simp only [↓reduceIte, ← Finset.sum_mul, ← Finset.mul_sum,
                  (W x).sum_one, (erasureChannelGen _ _ _ _).sum_one, mul_one]
              · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      refine ⟨_, _, mem_mutualInfoCurve_of_channel PX W Q_i, ?_, ?_⟩
      · rw [hUY]
      · rw [hUE, mutualInfo_erasure_channel PX Q_i q hq0 hq1, hUX_eq]
    choose tPts uPts hpts_mem hu_eq ht_eq using hcoord
    refine ⟨fun i => (tPts i, uPts i), hpts_mem, ?_⟩
    have hEq_val := erasureProfile_eq_mutualInfo PX hn f q hq0 hq1
    have hnum : mutualInfo (P_FYE.map (fun t => (t.1, t.2.1))) -
        mutualInfo (P_FYE.map (fun t => (t.1, t.2.2))) = ∑ i : Fin n, (uPts i - q * tPts i) := by
      rw [hdiff]; exact Finset.sum_congr rfl fun i _ => by rw [hu_eq i, ht_eq i]
    dsimp only [gY, G]
    rw [← hEq_val, ← hFY, ← hFE, ← sub_div, hnum]
  constructor
  · -- Part 1: lower bound ∀ t ∈ [0, L], ℓ(t) - C(t) ≤ gY
    intro t ht
    obtain ⟨hq_mem, _, hq_supp⟩ := leftSlope_props PX W
    set q := leftSlope PX W t
    have hq := hq_mem t ht
    obtain ⟨pts, hpts_mem, hcs⟩ := hcsiszar q hq.1 hq.2
    have hsum_ge : ∑ i : Fin n, ((pts i).2 - q * (pts i).1) ≥ (n : ℝ) * (lowerBoundary PX W t - q * t) := by
      have hle : ∀ i : Fin n, lowerBoundary PX W t - q * t ≤ (pts i).2 - q * (pts i).1 := fun i => by
        have := hq_supp t ht (pts i) (hpts_mem i); linarith
      calc (n : ℝ) * (lowerBoundary PX W t - q * t)
          = ∑ _i : Fin n, (lowerBoundary PX W t - q * t) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ i : Fin n, ((pts i).2 - q * (pts i).1) := Finset.sum_le_sum fun i _ => hle i
    have hdiv_ge : lowerBoundary PX W t - q * t ≤ gY - G q := by
      rw [hcs, le_div_iff₀ hn_pos]; linarith
    have hdual := hC_dual q hq t
    linarith
  · -- Part 2: upper bound gY ≤ sSup { u - C(t) | (t, u) ∈ K } via bilinear_minimax on K × epi(G)!
    let A : Set (Fin 2 → ℝ) := (fun p : ℝ × ℝ => ![p.1, p.2]) '' mutualInfoCurve PX W
    let B : Set (Fin 2 → ℝ) := { y : Fin 2 → ℝ | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ G (y 0) ≤ y 1 ∧ y 1 ≤ L }
    have hAne : A.Nonempty := ⟨![0, 0], ⟨(0, 0), zero_mem_mutualInfoCurve PX W, rfl⟩⟩
    have hBne : B.Nonempty := ⟨![0, 0], by
      refine ⟨⟨le_rfl, zero_le_one⟩, ?_, shannonEntropy_nonneg PX⟩
      dsimp only [G, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]; rw [hG0]⟩
    have hAcmp : IsCompact A :=
      (mutualInfoCurve_isCompact PX W).image (continuous_pi fun i => by fin_cases i; exact continuous_fst; exact continuous_snd)
    have hG_cont : ContinuousOn G (Set.Icc 0 1) := fun q hq => by
      obtain ⟨g, hg, _, _⟩ := hGderiv q hq; exact hg.continuousAt.continuousWithinAt
    have hB_sub : B ⊆ Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun i => if i = 0 then 1 else L) := by
      intro y hy
      have hG_nn : 0 ≤ G (y 0) := by
        have hG_mono : MonotoneOn G (Set.Icc 0 1) :=
          monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hG_cont
            (fun q hq => by rw [interior_Icc] at hq; obtain ⟨g, hg, _, _⟩ := hGderiv q ⟨hq.1.le, hq.2.le⟩; exact hg.differentiableAt.differentiableWithinAt)
            (fun q hq => by rw [interior_Icc] at hq; obtain ⟨g, hg, hg0, _⟩ := hGderiv q ⟨hq.1.le, hq.2.le⟩; rw [hg.deriv]; exact hg0)
        rw [← hG0]; exact hG_mono ⟨le_rfl, zero_le_one⟩ hy.1 hy.1.1
      refine ⟨fun i => ?_, fun i => ?_⟩
      · fin_cases i
        · exact hy.1.1
        · change 0 ≤ y 1; linarith [hy.2.1]
      · fin_cases i
        · exact hy.1.2
        · exact hy.2.2
    have hB_closed : IsClosed B := by
      have h1 : IsClosed { y : Fin 2 → ℝ | y 0 ∈ Set.Icc (0 : ℝ) 1 } :=
        isClosed_Icc.preimage (continuous_apply 0)
      have h2 : IsClosed { y : Fin 2 → ℝ | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ G (y 0) ≤ y 1 } := by
        rw [← isSeqClosed_iff_isClosed]
        intro u y hu hlim
        have hy0 : y 0 ∈ Set.Icc (0 : ℝ) 1 := isClosed_Icc.mem_of_tendsto ((continuous_apply 0).continuousAt.tendsto.comp hlim)
          (Filter.Eventually.of_forall fun k => (hu k).1)
        refine ⟨hy0, ?_⟩
        have hGu : Filter.Tendsto (fun k => G (u k 0)) Filter.atTop (nhds (G (y 0))) :=
          (hG_cont (y 0) hy0).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((continuous_apply 0).continuousAt.tendsto.comp hlim) (Filter.Eventually.of_forall fun k => (hu k).1))
        exact le_of_tendsto_of_tendsto hGu ((continuous_apply 1).continuousAt.tendsto.comp hlim)
          (Filter.Eventually.of_forall fun k => (hu k).2)
      have h3 : IsClosed { y : Fin 2 → ℝ | y 1 ≤ L } := isClosed_Iic.preimage (continuous_apply 1)
      have hBeq : B = { y : Fin 2 → ℝ | y 0 ∈ Set.Icc (0 : ℝ) 1 ∧ G (y 0) ≤ y 1 } ∩ { y : Fin 2 → ℝ | y 1 ≤ L } := by
        ext y; simp [B, and_assoc]
      rw [hBeq]; exact h2.inter h3
    have hBcmp : IsCompact B := isCompact_Icc.of_isClosed_subset hB_closed hB_sub
    have hAcvx : Convex ℝ A := by
      rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩ a b ha hb hab
      refine ⟨a • p₁ + b • p₂, mutualInfoCurve_convex PX W hp₁ hp₂ ha hb hab, ?_⟩
      funext i; fin_cases i <;> simp [smul_eq_mul]
    have hBcvx : Convex ℝ B := by
      intro y₁ hy₁ y₂ hy₂ a b ha hb hab
      refine ⟨convex_Icc 0 1 hy₁.1 hy₂.1 ha hb hab, ?_, ?_⟩
      · have hcv := hGconv.2 hy₁.1 hy₂.1 ha hb hab
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcv ⊢
        nlinarith [hy₁.2.1, hy₂.2.1]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc a * y₁ 1 + b * y₂ 1 ≤ a * L + b * L := by gcongr; exact hy₁.2.2; exact hy₂.2.2
          _ = L := by rw [← add_mul, hab, one_mul]
    let M : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun x y => y 1 + x 1 - y 0 * x 0
    have hM_cont : Continuous (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) => M p.1 p.2) :=
      (((continuous_apply 1).comp continuous_snd).add ((continuous_apply 1).comp continuous_fst)).sub
        (((continuous_apply 0).comp continuous_snd).mul ((continuous_apply 0).comp continuous_fst))
    have hM_affL : ∀ y ∈ B, ∀ x₁ ∈ A, ∀ x₂ ∈ A, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        M (a • x₁ + b • x₂) y = a * M x₁ y + b * M x₂ y := fun y _ x₁ _ x₂ _ a b _ _ hab => by
      simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc y 1 + (a * x₁ 1 + b * x₂ 1) - y 0 * (a * x₁ 0 + b * x₂ 0)
          = (a + b) * y 1 + (a * x₁ 1 + b * x₂ 1) - y 0 * (a * x₁ 0 + b * x₂ 0) := by rw [hab, one_mul]
        _ = _ := by ring
    have hM_affR : ∀ x ∈ A, ∀ y₁ ∈ B, ∀ y₂ ∈ B, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
        M x (a • y₁ + b • y₂) = a * M x y₁ + b * M x y₂ := fun x _ y₁ _ y₂ _ a b _ _ hab => by
      simp only [M, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * y₁ 1 + b * y₂ 1 + x 1 - (a * y₁ 0 + b * y₂ 0) * x 0
          = a * y₁ 1 + b * y₂ 1 + (a + b) * x 1 - (a * y₁ 0 + b * y₂ 0) * x 0 := by rw [hab, one_mul]
        _ = _ := by ring
    have hminmax := bilinear_minimax A B hAne hBne hAcmp hBcmp hAcvx hBcvx M hM_cont hM_affL hM_affR
    -- Step A: gY ≤ sInf_{y ∈ B} sSup_{x ∈ A} M x y
    have hgY_le_inf : gY ≤ sInf { sSup { M x y | x ∈ A } | y ∈ B } := by
      have hne_B : { sSup { M x y | x ∈ A } | y ∈ B }.Nonempty :=
        ⟨sSup { M x hBne.some | x ∈ A }, ⟨hBne.some, hBne.some_mem, rfl⟩⟩
      apply le_csInf hne_B
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨pts, hpts_mem, hcs⟩ := hcsiszar (y 0) hy.1.1 hy.1.2
      have hsup_bdd : BddAbove { M x y | x ∈ A } :=
        (hAcmp.image (hM_cont.comp (continuous_id.prodMk continuous_const))).bddAbove
      have hterm_le : ∀ i : Fin n, (pts i).2 - y 0 * (pts i).1 ≤ sSup { M x y | x ∈ A } - y 1 := fun i => by
        have hmem : M ![ (pts i).1, (pts i).2 ] y ∈ { M x y | x ∈ A } :=
          ⟨![(pts i).1, (pts i).2], ⟨pts i, hpts_mem i, rfl⟩, rfl⟩
        have hle := le_csSup hsup_bdd hmem
        simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hle
        linarith
      have hsum_le : ∑ i : Fin n, ((pts i).2 - y 0 * (pts i).1) ≤ (n : ℝ) * (sSup { M x y | x ∈ A } - y 1) := by
        calc ∑ i : Fin n, ((pts i).2 - y 0 * (pts i).1)
            ≤ ∑ _i : Fin n, (sSup { M x y | x ∈ A } - y 1) := Finset.sum_le_sum fun i _ => hterm_le i
          _ = (n : ℝ) * (sSup { M x y | x ∈ A } - y 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdiv_le : gY - G (y 0) ≤ sSup { M x y | x ∈ A } - y 1 := by
        rw [hcs, div_le_iff₀ hn_pos]; linarith
      linarith [hy.2.1]
    -- Step B: sSup_{x ∈ A} sInf_{y ∈ B} M x y ≤ sSup { p.2 - C p.1 | p ∈ K }
    have hsup_le : sSup { sInf { M x y | y ∈ B } | x ∈ A } ≤
        sSup { r : ℝ | ∃ p ∈ mutualInfoCurve PX W, r = p.2 - C p.1 } := by
      have hbdd_rhs : BddAbove { r : ℝ | ∃ p ∈ mutualInfoCurve PX W, r = p.2 - C p.1 } := by
        have hcmp : IsCompact ((fun p : ℝ × ℝ => p.2 - C p.1) '' mutualInfoCurve PX W) :=
          (mutualInfoCurve_isCompact PX W).image (continuous_snd.sub (hC_cont.comp continuous_fst))
        convert hcmp.bddAbove using 1; ext r; simp [eq_comm]
      have hne_A : { sInf { M x y | y ∈ B } | x ∈ A }.Nonempty :=
        ⟨sInf { M hAne.some y | y ∈ B }, ⟨hAne.some, hAne.some_mem, rfl⟩⟩
      apply csSup_le hne_A
      rintro _ ⟨x, ⟨p, hp, rfl⟩, rfl⟩
      have hinf_le : sInf { M ![p.1, p.2] y | y ∈ B } ≤ p.2 - C p.1 := by
        -- For every q ∈ [0, 1], y = ![q, G q] ∈ B (since G q ≤ G 1 ≤ L)!
        have hG_le_L : ∀ q ∈ Set.Icc (0 : ℝ) 1, G q ≤ L := fun q hq => by
          have hG_mono : MonotoneOn G (Set.Icc 0 1) :=
            monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hG_cont
              (fun q' hq' => by rw [interior_Icc] at hq'; obtain ⟨g, hg, _, _⟩ := hGderiv q' ⟨hq'.1.le, hq'.2.le⟩; exact hg.differentiableAt.differentiableWithinAt)
              (fun q' hq' => by rw [interior_Icc] at hq'; obtain ⟨g, hg, hg0, _⟩ := hGderiv q' ⟨hq'.1.le, hq'.2.le⟩; rw [hg.deriv]; exact hg0)
          have h1 : G q ≤ G 1 := hG_mono hq ⟨zero_le_one, le_rfl⟩ hq.2
          have h2 : G 1 ≤ L := by dsimp only [G]; rw [hG1]; have := div_nonneg (condEntropy_nonneg ((prodDist PX n).map (fun x => (x, f x)))) hn_pos.le; linarith
          linarith
        have hbdd_M : BddBelow { M ![p.1, p.2] y | y ∈ B } := by
          have hcmp : IsCompact ((fun y : Fin 2 → ℝ => M ![p.1, p.2] y) '' B) :=
            hBcmp.image (hM_cont.comp ((continuous_const (y := (![p.1, p.2] : Fin 2 → ℝ))).prodMk continuous_id))
          exact hcmp.bddBelow
        have hle_all : ∀ q ∈ Set.Icc (0 : ℝ) 1, sInf { M ![p.1, p.2] y | y ∈ B } ≤ G q + p.2 - q * p.1 := fun q hq => by
          have hyB : ![q, G q] ∈ B := ⟨hq, le_rfl, hG_le_L q hq⟩
          have hle := csInf_le hbdd_M ⟨![q, G q], hyB, rfl⟩
          have hMval : M ![p.1, p.2] ![q, G q] = G q + p.2 - q * p.1 := by
            simp only [M, Matrix.cons_val_zero, Matrix.cons_val_one]
          linarith
        have hC_le : C p.1 ≤ p.2 - sInf { M ![p.1, p.2] y | y ∈ B } := by
          apply csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _)
          rintro _ ⟨q, hq, rfl⟩; linarith [hle_all q hq]
        linarith
      exact le_trans hinf_le (le_csSup hbdd_rhs ⟨p, hp, rfl⟩)
    linarith [hgY_le_inf, hminmax, hsup_le]


end InfoTheory.PaperProofs.FourSourceEntropyBinning
