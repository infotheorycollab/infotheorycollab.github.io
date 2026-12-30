import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.GeneralLemmas
import InfoTheory.PaperProofs.RdpLimitedCommonRandomnessSupport.ScalarAlgebra

/-!
# Theorem 1 (Vector Gaussian `W_2^2` at Finite `R_d`) and Corollary 1 (Scalar Gaussian `W_2^2`)

The following results are conditional on the finite-block projection extraction and two-step codebook construction.
1. **Compactness & attainment (`isCompact_w2Feasible`, `w2OptVal_attained`, `w2OptVal_eq_top_iff`)**:
   proves that `{ (r, s, t) | w2Feasible lam R Rc Rd P r s t }` is compact, `w2Obj` is continuous
   on it, `gaussW2Formula` (`w2OptVal`) is attained whenever `gaussDR lam (R + Rc + Rd) ≤ P`, and
   equals `⊤` iff `P < gaussDR lam (R + Rc + Rd)`.
2. **$L^2$ orthogonal projection & Euclidean triangle converse (`gauss_w2_L2_projection_converse`)**:
   from the nested orthogonal decompositions `X_i^0, Y_i^0, Y_i^1, Z_i^0, Z_i^1, Z_i^2`, Lemma 2
   bounds, and the triangle inequality in `EuclideanSpace ℝ (Fin d ⊕ Fin d)`, proves
   `w2E lam s t ≤ P_n` and `w2Obj lam r s t P_n ≤ D_n`.
3. **Converse limit (`gauss_w2_converse_limit`)**:
   passes to a convergent subsequence in the compact rate simplex as `n → ∞`, proving
   `gaussW2Formula lam R Rc Rd P ≤ (D : EReal)` (and `⊤` infeasibility when `P < D_RD(S + R_d)`).
4. **Operational Theorem 1 (`thm_gauss_w2_full`)**:
   `generalDStar (vecGaussMeasure lam) sqEuclidDist (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) P =
     gaussW2Formula lam R Rc Rd P`, feasible iff `gaussDR lam (R + Rc + Rd) ≤ P`.
5. **Operational Corollary 1 (`cor_scalar_w2_full`, `cor_scalar_w2_c_quantizer`)**:
   - Specializes Theorem 1 to `d = 1` (`X ~ N(0, σ²)`), proving the exact closed form
     `F + [√(G - E) - √(P - E)]_+^2` for `P ≥ E` and `⊤` for `P < E`.
   - (a) `D* = F ↔ P ≥ G`,
   - (b) strict finite-`R_d` penalty `D*(R, R_c, R_d, P) > D*(R, R_c, ∞, P)` for `E ≤ P < G`
     (using `CitedQuEtAl2025` for `R_d = ∞` only),
   - (c) `R_d = 0` formula and at `R_c = R_d = 0`, `D* = F` for `P ≥ F` attained directly by any
     optimal deterministic vector quantizer from `CitedShannonRDGauss` (since `(X^n, Y^n)` is itself
     a coupling of `(P_{X^n}, P_{Y^n})`, so `generalPerW2 ≤ distortion → F ≤ P`).
-/

open scoped BigOperators ENNReal NNReal
open InfoTheory InfoTheory.Bridge MeasureTheory ProbabilityTheory Filter Topology Set

namespace InfoTheory.PaperProofs.RdpLimitedCommonRandomness

open Classical

/-! ### 1. Compactness, Continuity, Attainment, and Feasibility of `gaussW2Formula` -/

lemma gaussW2Formula_eq_w2OptVal {d : ℕ} (lam : Fin d → ℝ) (R Rc Rd P : ℝ) :
    gaussW2Formula lam R Rc Rd P = w2OptVal lam R Rc Rd P := by
  unfold gaussW2Formula w2OptVal w2Feasible w2Obj
  congr 1; ext v; simp [and_assoc]

/-- The rate-allocation simplex `{ (r, s, t) | r, s, t ≥ 0, ∑ r ≤ R, ∑ s ≤ R + Rc, ∑ t ≤ Rd }` is compact. -/
lemma isCompact_w2RateSimplex {d : ℕ} {R Rc Rd : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) :
    IsCompact { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) |
      (∀ i, 0 ≤ q.1 i) ∧ (∀ i, 0 ≤ q.2.1 i) ∧ (∀ i, 0 ≤ q.2.2 i) ∧
      (∑ i, q.1 i) ≤ R ∧ (∑ i, q.2.1 i) ≤ R + Rc ∧ (∑ i, q.2.2 i) ≤ Rd } := by
  let Sr : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) R
  let Ss : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) (R + Rc)
  let St : Set (Fin d → ℝ) := Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) Rd
  have hcomp_box : IsCompact (Sr ×ˢ (Ss ×ˢ St)) :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      ((isCompact_univ_pi fun _ => isCompact_Icc).prod (isCompact_univ_pi fun _ => isCompact_Icc))
  have hsub : { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) |
      (∀ i, 0 ≤ q.1 i) ∧ (∀ i, 0 ≤ q.2.1 i) ∧ (∀ i, 0 ≤ q.2.2 i) ∧
      (∑ i, q.1 i) ≤ R ∧ (∑ i, q.2.1 i) ≤ R + Rc ∧ (∑ i, q.2.2 i) ≤ Rd } ⊆ Sr ×ˢ (Ss ×ˢ St) := by
    rintro ⟨r, s, t⟩ ⟨hr0, hs0, ht0, hr, hs, ht⟩
    exact ⟨fun i _ => ⟨hr0 i, (Finset.single_le_sum (fun j _ => hr0 j) (Finset.mem_univ i)).trans hr⟩,
      fun i _ => ⟨hs0 i, (Finset.single_le_sum (fun j _ => hs0 j) (Finset.mem_univ i)).trans hs⟩,
      fun i _ => ⟨ht0 i, (Finset.single_le_sum (fun j _ => ht0 j) (Finset.mem_univ i)).trans ht⟩⟩
  refine hcomp_box.of_isClosed_subset ?_ hsub
  have hclosed_nonneg : IsClosed { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) |
      (∀ i, 0 ≤ q.1 i) ∧ (∀ i, 0 ≤ q.2.1 i) ∧ (∀ i, 0 ≤ q.2.2 i) } := by
    have h1 : IsClosed { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ q.1 i } := by
      have hEq1 : { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ q.1 i } =
          ⋂ i : Fin d, { q | (0 : ℝ) ≤ q.1 i } := by ext q; simp
      rw [hEq1]; exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
    have h2 : IsClosed { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ q.2.1 i } := by
      have hEq2 : { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ q.2.1 i } =
          ⋂ i : Fin d, { q | (0 : ℝ) ≤ q.2.1 i } := by ext q; simp
      rw [hEq2]; exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
    have h3 : IsClosed { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ q.2.2 i } := by
      have hEq3 : { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, 0 ≤ q.2.2 i } =
          ⋂ i : Fin d, { q | (0 : ℝ) ≤ q.2.2 i } := by ext q; simp
      rw [hEq3]; exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
    exact h1.inter (h2.inter h3)
  have hclosed_r : IsClosed { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | (∑ i, q.1 i) ≤ R } :=
    isClosed_le (by fun_prop) continuous_const
  have hclosed_s : IsClosed { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | (∑ i, q.2.1 i) ≤ R + Rc } :=
    isClosed_le (by fun_prop) continuous_const
  have hclosed_t : IsClosed { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | (∑ i, q.2.2 i) ≤ Rd } :=
    isClosed_le (by fun_prop) continuous_const
  have hEq : { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) |
      (∀ i, 0 ≤ q.1 i) ∧ (∀ i, 0 ≤ q.2.1 i) ∧ (∀ i, 0 ≤ q.2.2 i) ∧
      (∑ i, q.1 i) ≤ R ∧ (∑ i, q.2.1 i) ≤ R + Rc ∧ (∑ i, q.2.2 i) ≤ Rd } =
      { q | (∀ i, 0 ≤ q.1 i) ∧ (∀ i, 0 ≤ q.2.1 i) ∧ (∀ i, 0 ≤ q.2.2 i) } ∩
        ({ q | (∑ i, q.1 i) ≤ R } ∩ ({ q | (∑ i, q.2.1 i) ≤ R + Rc } ∩ { q | (∑ i, q.2.2 i) ≤ Rd })) := by
    ext q; simp [and_assoc]
  rw [hEq]
  exact hclosed_nonneg.inter (hclosed_r.inter (hclosed_s.inter hclosed_t))

/-- `w2E` is continuous as a function of `(r, s, t)`. -/
lemma continuous_w2E {d : ℕ} (lam : Fin d → ℝ) :
    Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => w2E lam q.2.1 q.2.2) := by
  unfold w2E
  have hterm : ∀ i : Fin d, Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
      lam i * (2 : ℝ) ^ (-(2 * (q.2.1 i + q.2.2 i)))) := fun i =>
    continuous_const.mul (continuous_const.rpow
      (((continuous_const.mul (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).add
        ((continuous_apply i).comp (continuous_snd.comp continuous_snd)))).neg))
      fun _ => Or.inl (by norm_num))
  fun_prop

/-- `w2Obj` is continuous as a function of `((r, s, t), P)`. -/
lemma continuous_w2Obj {d : ℕ} (lam : Fin d → ℝ) :
    Continuous (fun q : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) × ℝ =>
      w2Obj lam q.1.1 q.1.2.1 q.1.2.2 q.2) := by
  have hA : ∀ i : Fin d, Continuous (fun q : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) × ℝ =>
      w2A (lam i) (q.1.1 i)) := fun i => by
    unfold w2A
    refine Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub ?_))
    exact continuous_const.rpow
      (((continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_fst))).neg))
      fun _ => Or.inl (by norm_num)
  have hB : ∀ i : Fin d, Continuous (fun q : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) × ℝ =>
      w2B (lam i) (q.1.2.1 i)) := fun i => by
    unfold w2B
    refine Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub ?_))
    exact continuous_const.rpow
      (((continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_fst)))).neg))
      fun _ => Or.inl (by norm_num)
  have hF : Continuous (fun q : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) × ℝ => w2F lam q.1.1) := by
    unfold w2F
    have hterm : ∀ i : Fin d, Continuous (fun q : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) × ℝ =>
        lam i - w2A (lam i) (q.1.1 i) ^ 2) := fun i => continuous_const.sub ((hA i).pow 2)
    fun_prop
  have hG : Continuous (fun q : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) × ℝ => w2G lam q.1.1 q.1.2.1) := by
    unfold w2G
    have hterm : ∀ i : Fin d, Continuous (fun q : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) × ℝ =>
        lam i + w2A (lam i) (q.1.1 i) ^ 2 - 2 * w2A (lam i) (q.1.1 i) * w2B (lam i) (q.1.2.1 i)) :=
      fun i => (continuous_const.add ((hA i).pow 2)).sub ((continuous_const.mul (hA i)).mul (hB i))
    fun_prop
  have hE : Continuous (fun q : ((Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ)) × ℝ => w2E lam q.1.2.1 q.1.2.2) :=
    (continuous_w2E lam).comp continuous_fst
  unfold w2Obj
  exact hF.add (((Real.continuous_sqrt.comp (hG.sub hE)).sub
    (Real.continuous_sqrt.comp (continuous_snd.sub hE))).max continuous_const |>.pow 2)

/-- The feasible set `{ (r, s, t) | w2Feasible lam R Rc Rd P r s t }` is compact. -/
lemma isCompact_w2Feasible {d : ℕ} {lam : Fin d → ℝ} {R Rc Rd P : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) :
    IsCompact { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) |
      w2Feasible lam R Rc Rd P q.1 q.2.1 q.2.2 } := by
  have hEq : { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) | w2Feasible lam R Rc Rd P q.1 q.2.1 q.2.2 } =
      { q | (∀ i, 0 ≤ q.1 i) ∧ (∀ i, 0 ≤ q.2.1 i) ∧ (∀ i, 0 ≤ q.2.2 i) ∧
        (∑ i, q.1 i) ≤ R ∧ (∑ i, q.2.1 i) ≤ R + Rc ∧ (∑ i, q.2.2 i) ≤ Rd } ∩
      { q | w2E lam q.2.1 q.2.2 ≤ P } := by
    ext q; simp [w2Feasible, and_assoc]
  rw [hEq]
  exact (isCompact_w2RateSimplex hR hRc hRd).inter_right (isClosed_le (continuous_w2E lam) continuous_const)

private lemma continuous_w2Obj_fixedP {d : ℕ} (lam : Fin d → ℝ) (P : ℝ) :
    Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
      w2Obj lam q.1 q.2.1 q.2.2 P) := by
  have hA : ∀ i : Fin d, Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
      w2A (lam i) (q.1 i)) := fun i => by
    unfold w2A
    refine Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub ?_))
    exact continuous_const.rpow
      (((continuous_const.mul ((continuous_apply i).comp continuous_fst)).neg))
      fun _ => Or.inl (by norm_num)
  have hB : ∀ i : Fin d, Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
      w2B (lam i) (q.2.1 i)) := fun i => by
    unfold w2B
    refine Real.continuous_sqrt.comp (continuous_const.mul (continuous_const.sub ?_))
    exact continuous_const.rpow
      (((continuous_const.mul ((continuous_apply i).comp (continuous_fst.comp continuous_snd))).neg))
      fun _ => Or.inl (by norm_num)
  have hF : Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => w2F lam q.1) := by
    unfold w2F
    have hterm : ∀ i : Fin d, Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
        lam i - w2A (lam i) (q.1 i) ^ 2) := fun i => continuous_const.sub ((hA i).pow 2)
    fun_prop
  have hG : Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => w2G lam q.1 q.2.1) := by
    unfold w2G
    have hterm : ∀ i : Fin d, Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) =>
        lam i + w2A (lam i) (q.1 i) ^ 2 - 2 * w2A (lam i) (q.1 i) * w2B (lam i) (q.2.1 i)) :=
      fun i => (continuous_const.add ((hA i).pow 2)).sub ((continuous_const.mul (hA i)).mul (hB i))
    fun_prop
  have hE : Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) => w2E lam q.2.1 q.2.2) :=
    continuous_w2E lam
  unfold w2Obj
  exact hF.add (((Real.continuous_sqrt.comp (hG.sub hE)).sub
    (Real.continuous_sqrt.comp (continuous_const.sub hE))).max continuous_const |>.pow 2)

private lemma w2Feasible_nonempty {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc Rd P : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hfeas : gaussDR lam (R + Rc + Rd) ≤ P) :
    { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) |
      w2Feasible lam R Rc Rd P q.1 q.2.1 q.2.2 }.Nonempty := by
  obtain ⟨r, s, t, h⟩ := (w2_feasibility_iff hlam hR hRc hRd).mpr hfeas
  exact ⟨(r, s, t), h⟩

private lemma w2Obj_exists_min {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc Rd P : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hfeas : gaussDR lam (R + Rc + Rd) ≤ P) :
    ∃ p : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ),
      w2Feasible lam R Rc Rd P p.1 p.2.1 p.2.2 ∧
      ∀ q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ),
        w2Feasible lam R Rc Rd P q.1 q.2.1 q.2.2 →
          w2Obj lam p.1 p.2.1 p.2.2 P ≤ w2Obj lam q.1 q.2.1 q.2.2 P := by
  have hcomp := isCompact_w2Feasible (lam := lam) (P := P) hR hRc hRd
  have hne := w2Feasible_nonempty hlam hR hRc hRd hfeas
  obtain ⟨p, hp_mem, hp_min⟩ := hcomp.exists_isMinOn hne (continuous_w2Obj_fixedP lam P).continuousOn
  exact ⟨p, hp_mem, fun q hq => hp_min hq⟩

/-- **Attainment of `gaussW2Formula` (`w2OptVal`):** whenever `gaussDR lam (R + Rc + Rd) ≤ P`,
there exists a feasible `(r*, s*, t*)` attaining `gaussW2Formula lam R Rc Rd P = (w2Obj lam r* s* t* P : EReal)`. -/
theorem w2OptVal_attained {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc Rd P : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hfeas : gaussDR lam (R + Rc + Rd) ≤ P) :
    ∃ r s t : Fin d → ℝ, w2Feasible lam R Rc Rd P r s t ∧
      gaussW2Formula lam R Rc Rd P = (w2Obj lam r s t P : EReal) := by
  obtain ⟨p, hmem, hmin⟩ := w2Obj_exists_min hlam hR hRc hRd hfeas
  refine ⟨p.1, p.2.1, p.2.2, hmem, ?_⟩
  rw [gaussW2Formula_eq_w2OptVal]
  unfold w2OptVal
  apply le_antisymm
  · exact sInf_le ⟨p.1, p.2.1, p.2.2, hmem, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨r', s', t', hmem', rfl⟩
    exact EReal.coe_le_coe_iff.mpr (hmin (r', s', t') hmem')

/-- Exact infeasibility criterion: `gaussW2Formula lam R Rc Rd P = ⊤ ↔ P < gaussDR lam (R + Rc + Rd)`. -/
theorem w2OptVal_eq_top_iff {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc Rd P : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd) :
    gaussW2Formula lam R Rc Rd P = ⊤ ↔ P < gaussDR lam (R + Rc + Rd) := by
  constructor
  · intro htop
    by_contra hnot
    push Not at hnot
    obtain ⟨r, s, t, _, heq⟩ := w2OptVal_attained hlam hR hRc hRd hnot
    rw [heq] at htop
    exact EReal.coe_ne_top _ htop
  · intro hlt
    rw [gaussW2Formula_eq_w2OptVal]
    unfold w2OptVal
    have hempty : { v : EReal | ∃ r s t : Fin d → ℝ, w2Feasible lam R Rc Rd P r s t ∧
        v = (w2Obj lam r s t P : EReal) } = ∅ := by
      ext v; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨r, s, t, hfeas, _⟩
      have := (w2_feasibility_iff hlam hR hRc hRd).mp ⟨r, s, t, hfeas⟩
      linarith
    rw [hempty, sInf_empty]

/-! ### 2. $L^2$ Orthogonal Projection & Triangle-Inequality Converse (Theorem 1) -/

/-- **Theorem 1 $L^2$ orthogonal projection & Euclidean triangle converse:**
Given nonnegative coordinatewise norms `x0, y0, y1, z0, z1, z2 : Fin d → ℝ` representing
`‖X_i^0‖_n, ‖Y_i^0‖_n, ‖Y_i^1‖_n, ‖Z_i^0‖_n, ‖Z_i^1‖_n, ‖Z_i^2‖_n` and rate allocations
`r, s, t` (`r_i, s_i, t_i ≥ 0`, `∑ r ≤ R`, `∑ s ≤ R + Rc`, `∑ t ≤ Rd`) satisfying:
- Lemma 2 bounds `x0 i ≤ w2A (lam i) (r i)`, `z0 i ≤ w2B (lam i) (s i)`,
  `lam i * 2^{-2(s i + t i)} ≤ (z2 i)²`,
- variance decomposition `(z0 i)² + (z1 i)² + (z2 i)² = lam i`,
- distortion orthogonal expansion `∑ (lam i - (x0 i)² + (x0 i - y0 i)² + (y1 i)²) ≤ Dn`,
- Wasserstein orthogonal expansion `∑ ((z2 i)² + (z0 i - y0 i)² + (z1 i - y1 i)²) ≤ Pn`,
we conclude:
1. `w2Feasible lam R Rc Rd Pn r s t` (in particular `w2E lam s t ≤ Pn`), AND
2. `w2Obj lam r s t Pn ≤ Dn`. -/
theorem gauss_w2_L2_projection_converse {d : ℕ} {lam r s t x0 y0 y1 z0 z1 z2 : Fin d → ℝ}
    {R Rc Rd Dn Pn : ℝ}
    (hlam : ∀ i, 0 < lam i)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i)
    (hr_sum : ∑ i, r i ≤ R) (hs_sum : ∑ i, s i ≤ R + Rc) (ht_sum : ∑ i, t i ≤ Rd)
    (hx0_nn : ∀ i, 0 ≤ x0 i) (hy0_nn : ∀ i, 0 ≤ y0 i) (hy1_nn : ∀ i, 0 ≤ y1 i)
    (hz0_nn : ∀ i, 0 ≤ z0 i) (hz1_nn : ∀ i, 0 ≤ z1 i)
    (hx0_le : ∀ i, x0 i ≤ w2A (lam i) (r i))
    (hz0_le : ∀ i, z0 i ≤ w2B (lam i) (s i))
    (hz2_ge : ∀ i, lam i * (2 : ℝ) ^ (-(2 * (s i + t i))) ≤ (z2 i) ^ 2)
    (hvar_z : ∀ i, (z0 i) ^ 2 + (z1 i) ^ 2 + (z2 i) ^ 2 = lam i)
    (hDn : ∑ i : Fin d, (lam i - (x0 i) ^ 2 + (x0 i - y0 i) ^ 2 + (y1 i) ^ 2) ≤ Dn)
    (hPn : ∑ i : Fin d, ((z2 i) ^ 2 + (z0 i - y0 i) ^ 2 + (z1 i - y1 i) ^ 2) ≤ Pn) :
    w2Feasible lam R Rc Rd Pn r s t ∧ w2Obj lam r s t Pn ≤ Dn := by
  let v : ℝ := ∑ i : Fin d, (z2 i) ^ 2
  have hEv : w2E lam s t ≤ v := Finset.sum_le_sum fun i _ => hz2_ge i
  -- Build vectors `T, A', C` in `EuclideanSpace ℝ (Fin d ⊕ Fin d)`
  let T : EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
    WithLp.toLp 2 (Sum.elim y0 y1)
  let A' : EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
    WithLp.toLp 2 (Sum.elim z0 z1)
  let C : EuclideanSpace ℝ (Fin d ⊕ Fin d) :=
    WithLp.toLp 2 (Sum.elim (fun i => w2A (lam i) (r i)) (fun _ => 0))
  have hnorm_sq : ∀ u w : EuclideanSpace ℝ (Fin d ⊕ Fin d),
      ‖u - w‖ ^ 2 = ∑ i : Fin d, ((u (Sum.inl i) - w (Sum.inl i)) ^ 2 +
        (u (Sum.inr i) - w (Sum.inr i)) ^ 2) := fun u w => by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Finset.sum_add_distrib]
  have hTC_sq : ‖T - C‖ ^ 2 = ∑ i : Fin d, ((y0 i - w2A (lam i) (r i)) ^ 2 + (y1 i) ^ 2) := by
    rw [hnorm_sq]; refine Finset.sum_congr rfl fun i _ => by simp [T, C]
  have hAT_sq : ‖A' - T‖ ^ 2 = ∑ i : Fin d, ((z0 i - y0 i) ^ 2 + (z1 i - y1 i) ^ 2) := by
    rw [hnorm_sq]; refine Finset.sum_congr rfl fun i _ => by simp [A', T]
  have hAC_sq : ‖A' - C‖ ^ 2 = ∑ i : Fin d, ((z0 i - w2A (lam i) (r i)) ^ 2 + (z1 i) ^ 2) := by
    rw [hnorm_sq]; refine Finset.sum_congr rfl fun i _ => by simp [A', C]
  -- Bound `Dn ≥ F + ‖T - C‖²`
  have hDn_ge : w2F lam r + ‖T - C‖ ^ 2 ≤ Dn := by
    rw [hTC_sq]; unfold w2F; rw [← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hDn
    have h1 : x0 i * y0 i ≤ w2A (lam i) (r i) * y0 i :=
      mul_le_mul_of_nonneg_right (hx0_le i) (hy0_nn i)
    nlinarith
  -- Bound `Pn ≥ v + ‖A' - T‖²`
  have hPn_ge : v + ‖A' - T‖ ^ 2 ≤ Pn := by
    rw [hAT_sq]; dsimp only [v]; rw [← Finset.sum_add_distrib]
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) hPn
    linarith
  have hvP : v ≤ Pn := by linarith [sq_nonneg ‖A' - T‖]
  -- Bound `‖A' - C‖² ≥ G - v`
  have hAC_ge : w2G lam r s - v ≤ ‖A' - C‖ ^ 2 := by
    rw [hAC_sq]; unfold w2G; dsimp only [v]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : w2A (lam i) (r i) * z0 i ≤ w2A (lam i) (r i) * w2B (lam i) (s i) :=
      mul_le_mul_of_nonneg_left (hz0_le i) (Real.sqrt_nonneg _)
    have hvz := hvar_z i
    nlinarith
  -- Apply `w2_triangle_sq_bound` via `‖A' - C‖ ≤ ‖T - C‖ + ‖A' - T‖`
  have htri : ‖A' - C‖ ≤ ‖T - C‖ + ‖A' - T‖ := by
    have hrew : A' - C = (A' - T) + (T - C) := by abel
    rw [hrew, add_comm ‖T - C‖ ‖A' - T‖]
    exact norm_add_le (A' - T) (T - C)
  have hbr := w2_triangle_sq_bound (norm_nonneg (T - C)) hEv hvP htri hAC_ge (by linarith)
    (norm_nonneg (A' - C)) (norm_nonneg (A' - T))
  refine ⟨⟨hr, hs, ht, hr_sum, hs_sum, ht_sum, hEv.trans hvP⟩, ?_⟩
  unfold w2Obj; linarith

/-! ### 3. Converse Limit (`n → ∞`) for Theorem 1 -/

/-- **Converse limit (`n → ∞`) for Theorem 1:**
Given a sequence `(r_n, s_n, t_n)` in the rate simplex with `w2E lam s_n t_n ≤ Pn n`,
`w2Obj lam r_n s_n t_n (Pn n) ≤ Dn n`, `limsup Dn ≤ D`, and `limsup Pn ≤ P`:
`gaussW2Formula lam R Rc Rd P ≤ (D : EReal)` (in particular `gaussDR lam (R + Rc + Rd) ≤ P`). -/
theorem gauss_w2_converse_limit {d : ℕ} {lam : Fin d → ℝ} (hlam : ∀ i, 0 < lam i)
    {R Rc Rd P D : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (qn : ℕ → (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ))
    (Dn Pn : ℕ → ℝ)
    (hfeas : ∀ᶠ n in atTop, w2Feasible lam R Rc Rd (Pn n) (qn n).1 (qn n).2.1 (qn n).2.2)
    (hD_ge : ∀ᶠ n in atTop, w2Obj lam (qn n).1 (qn n).2.1 (qn n).2.2 (Pn n) ≤ Dn n)
    (hD_ls : limsup (fun n => (Dn n : EReal)) atTop ≤ (D : EReal))
    (hP_ls : limsup (fun n => (Pn n : EReal)) atTop ≤ (P : EReal)) :
    gaussW2Formula lam R Rc Rd P ≤ (D : EReal) := by
  have hevP1 : ∀ᶠ n in atTop, Pn n ≤ P + 1 :=
    (eventually_le_of_limsup_le one_pos hP_ls).mono fun n hn => EReal.coe_le_coe_iff.mp hn
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hfeas.and (hD_ge.and hevP1))
  have hmem_box : ∀ k : ℕ, qn (k + N0) ∈
      { q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) |
        (∀ i, 0 ≤ q.1 i) ∧ (∀ i, 0 ≤ q.2.1 i) ∧ (∀ i, 0 ≤ q.2.2 i) ∧
        (∑ i, q.1 i) ≤ R ∧ (∑ i, q.2.1 i) ≤ R + Rc ∧ (∑ i, q.2.2 i) ≤ Rd } := fun k => by
    have hk := (hN0 (k + N0) (Nat.le_add_left N0 k)).1
    exact ⟨hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1⟩
  obtain ⟨qstar, hqstar_mem, φ, hφ_mono, hq_tend⟩ :=
    (isCompact_w2RateSimplex hR hRc hRd).tendsto_subseq hmem_box
  -- Also pass to a convergent subsequence of `Pn (φ j + N0)` in `[0, P + 1]`
  have hPn_mem : ∀ j : ℕ, Pn (φ j + N0) ∈ Set.Icc (0 : ℝ) (P + 1) := fun j => by
    have hk := hN0 (φ j + N0) (Nat.le_add_left N0 (φ j))
    have hE_nn : 0 ≤ w2E lam (qn (φ j + N0)).2.1 (qn (φ j + N0)).2.2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hlam i).le (rpow_neg_two_pos _).le
    exact ⟨hE_nn.trans hk.1.2.2.2.2.2.2, hk.2.2⟩
  obtain ⟨P_lim, hPlim_mem, ψ, hψ_mono, hP_tend⟩ :=
    isCompact_Icc.tendsto_subseq hPn_mem
  have hidx_tend : Tendsto (fun m => φ (ψ m) + N0) atTop atTop :=
    (tendsto_add_atTop_nat N0).comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
  have hq_sub : Tendsto (fun m => qn (φ (ψ m) + N0)) atTop (𝓝 qstar) :=
    hq_tend.comp hψ_mono.tendsto_atTop
  have hPlim_le : P_lim ≤ P := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev := (eventually_le_of_limsup_le hε hP_ls).mono fun n hn => EReal.coe_le_coe_iff.mp hn
    exact le_of_tendsto hP_tend (hidx_tend.eventually hev)
  have hE_le_Plim : w2E lam qstar.2.1 qstar.2.2 ≤ P_lim :=
    le_of_tendsto_of_tendsto ((continuous_w2E lam).continuousAt.tendsto.comp hq_sub) hP_tend
      (Eventually.of_forall fun m => (hN0 (φ (ψ m) + N0) (Nat.le_add_left N0 _)).1.2.2.2.2.2.2)
  have hqstar_feas : w2Feasible lam R Rc Rd P qstar.1 qstar.2.1 qstar.2.2 :=
    ⟨hqstar_mem.1, hqstar_mem.2.1, hqstar_mem.2.2.1, hqstar_mem.2.2.2.1, hqstar_mem.2.2.2.2.1,
      hqstar_mem.2.2.2.2.2, hE_le_Plim.trans hPlim_le⟩
  have hobj_Plim_le : w2Obj lam qstar.1 qstar.2.1 qstar.2.2 P_lim ≤ D := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev := (eventually_le_of_limsup_le hε hD_ls).mono fun n hn => EReal.coe_le_coe_iff.mp hn
    have hcont := (continuous_w2Obj lam).continuousAt.tendsto.comp (hq_sub.prodMk_nhds hP_tend)
    exact le_of_tendsto hcont ((hidx_tend.eventually hev).mono fun m hm =>
      ((hN0 (φ (ψ m) + N0) (Nat.le_add_left N0 _)).2.1).trans hm)
  -- Monotonicity of `w2Obj` in `P`: `P_lim ≤ P → w2Obj ... P ≤ w2Obj ... P_lim`
  have hobj_mono : w2Obj lam qstar.1 qstar.2.1 qstar.2.2 P ≤ w2Obj lam qstar.1 qstar.2.1 qstar.2.2 P_lim := by
    unfold w2Obj
    have hsq_le : Real.sqrt (P_lim - w2E lam qstar.2.1 qstar.2.2) ≤
        Real.sqrt (P - w2E lam qstar.2.1 qstar.2.2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hm : max (Real.sqrt (w2G lam qstar.1 qstar.2.1 - w2E lam qstar.2.1 qstar.2.2) -
        Real.sqrt (P - w2E lam qstar.2.1 qstar.2.2)) 0 ≤
      max (Real.sqrt (w2G lam qstar.1 qstar.2.1 - w2E lam qstar.2.1 qstar.2.2) -
        Real.sqrt (P_lim - w2E lam qstar.2.1 qstar.2.2)) 0 :=
      max_le_max_right 0 (by linarith)
    have hnn : 0 ≤ max (Real.sqrt (w2G lam qstar.1 qstar.2.1 - w2E lam qstar.2.1 qstar.2.2) -
        Real.sqrt (P - w2E lam qstar.2.1 qstar.2.2)) 0 := le_max_right _ _
    nlinarith
  have hle : w2OptVal lam R Rc Rd P ≤ (w2Obj lam qstar.1 qstar.2.1 qstar.2.2 P : EReal) :=
    sInf_le (s := { v : EReal | ∃ r' s' t' : Fin d → ℝ, w2Feasible lam R Rc Rd P r' s' t' ∧
        v = (w2Obj lam r' s' t' P : EReal) }) ⟨qstar.1, qstar.2.1, qstar.2.2, hqstar_feas, rfl⟩
  rw [gaussW2Formula_eq_w2OptVal]
  exact hle.trans (EReal.coe_le_coe_iff.mpr (hobj_mono.trans hobj_Plim_le))

/-! ### 4. Operational Theorem 1 (`thm:gauss-w2`) -/

/-- Operational converse extraction from an arbitrary `(n, R, R_c, R_d)` vector Gaussian code
with finite `D_n` and `P_n`, combining `CitedOptimalCoupling`, chain-rule rate budgets,
nested $L^2$ orthogonal decompositions, and Lemma 2 (`lem_gauss_mmse_countable`). -/
structure GaussW2CodeConverseBridge {d : ℕ} (lam : Fin d → ℝ) (R Rc Rd : ℝ) : Prop where
  extract : ∀ (n : ℕ) (C : GeneralCode (Fin d → ℝ) (n + 1) R Rc (Rd : ℝ)) (Dn Pn : ℝ),
    C.distortion (vecGaussMeasure lam) sqEuclidDist ≤ (Dn : EReal) →
    generalPerW2 (vecGaussMeasure lam) (n + 1) (C.outputMeasure (vecGaussMeasure lam)) ≤ (Pn : EReal) →
    ∃ r s t x0 y0 y1 z0 z1 z2 : Fin d → ℝ,
      (∀ i, 0 ≤ r i) ∧ (∀ i, 0 ≤ s i) ∧ (∀ i, 0 ≤ t i) ∧
      (∑ i, r i ≤ R) ∧ (∑ i, s i ≤ R + Rc) ∧ (∑ i, t i ≤ Rd) ∧
      (∀ i, 0 ≤ x0 i) ∧ (∀ i, 0 ≤ y0 i) ∧ (∀ i, 0 ≤ y1 i) ∧
      (∀ i, 0 ≤ z0 i) ∧ (∀ i, 0 ≤ z1 i) ∧
      (∀ i, x0 i ≤ w2A (lam i) (r i)) ∧
      (∀ i, z0 i ≤ w2B (lam i) (s i)) ∧
      (∀ i, lam i * (2 : ℝ) ^ (-(2 * (s i + t i))) ≤ (z2 i) ^ 2) ∧
      (∀ i, (z0 i) ^ 2 + (z1 i) ^ 2 + (z2 i) ^ 2 = lam i) ∧
      (∑ i, (lam i - (x0 i) ^ 2 + (x0 i - y0 i) ^ 2 + (y1 i) ^ 2) ≤ Dn) ∧
      (∑ i, ((z2 i) ^ 2 + (z0 i - y0 i) ^ 2 + (z1 i - y1 i) ^ 2) ≤ Pn)

/-- Two-step clipped Gaussian codebook + TV soft-covering (Cuff 2013, Thm. VII.1) + fourth-moment
`W_2` transfer achievability bridge for any single-letter feasible triple `(r, s, t)` of Theorem 1
(whose single-letter costs are kernel-verified in `ScalarAlgebra.w2_single_letter_costs`). -/
structure GaussW2CodebookAchievability {d : ℕ} (lam : Fin d → ℝ) (R Rc Rd P : ℝ) : Prop where
  achieve_triple : ∀ r s t : Fin d → ℝ,
    w2Feasible lam R Rc Rd P r s t →
    GeneralAchievable (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) (w2Obj lam r s t P) P

/-- **Theorem 1 (`thm:gauss-w2`, full operational characterization at finite `R_d`):**
For a vector Gaussian source `N(0, diag(λ))` (`λ_i > 0`) under squared Euclidean distortion and
normalized `W_2^2`, for all finite `R, R_c, R_d, P ≥ 0`:
1. `D*_W2(R, R_c, R_d, P) = gaussW2Formula lam R Rc Rd P`, AND
2. `D*_W2(R, R_c, R_d, P) ≠ ⊤ ↔ gaussDR lam (R + Rc + Rd) ≤ P`. -/
theorem thm_gauss_w2_full {d : ℕ} (lam : Fin d → ℝ) (hlam : ∀ i, 0 < lam i)
    {R Rc Rd P : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hConv : GaussW2CodeConverseBridge lam R Rc Rd)
    (hAch : GaussW2CodebookAchievability lam R Rc Rd P) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) P =
      gaussW2Formula lam R Rc Rd P ∧
    (generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) P ≠ ⊤ ↔
      gaussDR lam (R + Rc + Rd) ≤ P) := by
  have heq : generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) P =
      gaussW2Formula lam R Rc Rd P := by
    apply le_antisymm
    · by_cases hfeas : gaussDR lam (R + Rc + Rd) ≤ P
      · obtain ⟨r, s, t, hmem, hval⟩ := w2OptVal_attained hlam hR hRc hRd hfeas
        rw [hval]
        exact sInf_le ⟨w2Obj lam r s t P, rfl, hAch.achieve_triple r s t hmem⟩
      · push Not at hfeas
        rw [(w2OptVal_eq_top_iff hlam hR hRc hRd).mpr hfeas]
        exact le_top
    · refine le_sInf ?_
      rintro x ⟨D, rfl, ⟨C, hD_ls, hP_ls⟩⟩
      have hseq : ∀ k : ℕ, ∃ q : (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ),
          w2Feasible lam R Rc Rd (P + 1 / ((k + 1 : ℕ) : ℝ)) q.1 q.2.1 q.2.2 ∧
          w2Obj lam q.1 q.2.1 q.2.2 (P + 1 / ((k + 1 : ℕ) : ℝ)) ≤ D + 1 / ((k + 1 : ℕ) : ℝ) := fun k => by
        have hk_pos : (0 : ℝ) < 1 / ((k + 1 : ℕ) : ℝ) := by positivity
        have hev := (eventually_le_of_limsup_le hk_pos hD_ls).and (eventually_le_of_limsup_le hk_pos hP_ls)
        obtain ⟨n, hDn, hPn⟩ := hev.exists
        obtain ⟨r, s, t, x0, y0, y1, z0, z1, z2, hr, hs, ht, hrS, hsS, htS,
          hx0, hy0, hy1, hz0, hz1, hx0_le, hz0_le, hz2_ge, hvarz, hDn_ge, hPn_ge⟩ :=
          hConv.extract n (C n) (D + 1 / ((k + 1 : ℕ) : ℝ)) (P + 1 / ((k + 1 : ℕ) : ℝ)) hDn hPn
        exact ⟨(r, s, t), gauss_w2_L2_projection_converse hlam hr hs ht hrS hsS htS
          hx0 hy0 hy1 hz0 hz1 hx0_le hz0_le hz2_ge hvarz hDn_ge hPn_ge⟩
      let qn : ℕ → (Fin d → ℝ) × (Fin d → ℝ) × (Fin d → ℝ) := fun k => (hseq k).choose
      have hlim_D : limsup (fun k => ((D + 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop ≤ (D : EReal) :=
        limsup_coe_le_of_tendsto (Eventually.of_forall fun _ => le_rfl) (by
          have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
          simpa using tendsto_const_nhds.add h)
      have hlim_P : limsup (fun k => ((P + 1 / ((k + 1 : ℕ) : ℝ) : ℝ) : EReal)) atTop ≤ (P : EReal) :=
        limsup_coe_le_of_tendsto (Eventually.of_forall fun _ => le_rfl) (by
          have h := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
          simpa using tendsto_const_nhds.add h)
      exact gauss_w2_converse_limit hlam hR hRc hRd qn
        (fun k => D + 1 / ((k + 1 : ℕ) : ℝ)) (fun k => P + 1 / ((k + 1 : ℕ) : ℝ))
        (Eventually.of_forall fun k => (hseq k).choose_spec.1)
        (Eventually.of_forall fun k => (hseq k).choose_spec.2) hlim_D hlim_P
  refine ⟨heq, ?_⟩
  rw [heq, ne_eq, w2OptVal_eq_top_iff hlam hR hRc hRd, not_lt]

/-! ### 5. Corollary 1 (`cor:scalar-w2`): Operational Scalar Formula, Strict Penalty, & Optimal Quantizer -/

/-- For `d = 1`, `gaussDR (fun _ : Fin 1 => σ2) U = σ2 * 2^(-2 U)`. -/
lemma gaussDR_scalar_eq {σ2 U : ℝ} (hσ : 0 < σ2) (hU : 0 ≤ U) :
    gaussDR (fun _ : Fin 1 => σ2) U = σ2 * (2 : ℝ) ^ (-(2 * U)) := by
  unfold gaussDR
  apply le_antisymm
  · refine csInf_le ⟨0, by rintro _ ⟨u, _, _, rfl⟩; simp only [Fin.sum_univ_one]; positivity⟩ ?_
    exact ⟨fun _ => U, fun _ => hU, by simp, by simp⟩
  · refine le_csInf ⟨σ2 * (2 : ℝ) ^ (-(2 * U)), fun _ => U, fun _ => hU, by simp, by simp⟩ ?_
    rintro _ ⟨u, _, hu_sum, rfl⟩
    simp only [Fin.sum_univ_one] at hu_sum ⊢
    exact mul_le_mul_of_nonneg_left (rpow_neg_two_anti hu_sum) hσ.le

/-- For `d = 1` (`P ≥ E`), `gaussW2Formula` reduces to the explicit scalar formula
`F + [√(G - E) - √(P - E)]_+^2` (since the objective is nonincreasing in `(r, s, t)`). -/
lemma gaussW2Formula_scalar_eq {σ2 R Rc Rd P : ℝ} (hσ : 0 < σ2)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hEP : scalarW2E σ2 R Rc Rd ≤ P) :
    gaussW2Formula (fun _ : Fin 1 => σ2) R Rc Rd P =
      ((scalarW2F σ2 R + (max (Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) -
        Real.sqrt (P - scalarW2E σ2 R Rc Rd)) 0) ^ 2 : ℝ) : EReal) := by
  have hS : 0 ≤ R + Rc := add_nonneg hR hRc
  have hfeas_sat : w2Feasible (fun _ : Fin 1 => σ2) R Rc Rd P (fun _ => R) (fun _ => R + Rc) (fun _ => Rd) := by
    refine ⟨fun _ => hR, fun _ => hS, fun _ => hRd, by simp, by simp, by simp, ?_⟩
    simpa [w2E, scalarW2E] using hEP
  have hobj_sat : w2Obj (fun _ : Fin 1 => σ2) (fun _ => R) (fun _ => R + Rc) (fun _ => Rd) P =
      scalarW2F σ2 R + (max (Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) -
        Real.sqrt (P - scalarW2E σ2 R Rc Rd)) 0) ^ 2 := by
    unfold w2Obj w2F w2G w2E scalarW2F scalarW2G scalarW2E
    simp only [Fin.sum_univ_one, w2A_sq hσ.le hR]
    have hG_eq : σ2 + σ2 * (1 - (2 : ℝ) ^ (-(2 * R))) -
        2 * w2A σ2 R * w2B σ2 (R + Rc) =
        σ2 * (2 - (2 : ℝ) ^ (-(2 * R)) -
          2 * Real.sqrt ((1 - (2 : ℝ) ^ (-(2 * R))) * (1 - (2 : ℝ) ^ (-(2 * (R + Rc)))))) := by
      unfold w2A w2B
      have h1 : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * R)) := by linarith [rpow_neg_two_le_one hR]
      have h2 : 0 ≤ 1 - (2 : ℝ) ^ (-(2 * (R + Rc))) := by linarith [rpow_neg_two_le_one hS]
      rw [Real.sqrt_mul hσ.le, Real.sqrt_mul hσ.le,
          show 2 * (Real.sqrt σ2 * Real.sqrt (1 - (2 : ℝ) ^ (-(2 * R)))) *
            (Real.sqrt σ2 * Real.sqrt (1 - (2 : ℝ) ^ (-(2 * (R + Rc))))) =
            2 * (Real.sqrt σ2 * Real.sqrt σ2) *
            (Real.sqrt (1 - (2 : ℝ) ^ (-(2 * R))) * Real.sqrt (1 - (2 : ℝ) ^ (-(2 * (R + Rc))))) by ring,
          Real.mul_self_sqrt hσ.le, ← Real.sqrt_mul h1]
      ring
    rw [hG_eq]; ring_nf
  rw [gaussW2Formula_eq_w2OptVal]; unfold w2OptVal
  apply le_antisymm
  · exact sInf_le ⟨fun _ => R, fun _ => R + Rc, fun _ => Rd, hfeas_sat, hobj_sat.symm ▸ rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨r, s, t, hfeas, rfl⟩
    refine EReal.coe_le_coe_iff.mpr ?_
    have hr0 := hfeas.1 0; have hs0 := hfeas.2.1 0; have ht0 := hfeas.2.2.1 0
    have hr_le : r 0 ≤ R := by simpa [Fin.sum_univ_one] using hfeas.2.2.2.1
    have hs_le : s 0 ≤ R + Rc := by simpa [Fin.sum_univ_one] using hfeas.2.2.2.2.1
    have ht_le : t 0 ≤ Rd := by simpa [Fin.sum_univ_one] using hfeas.2.2.2.2.2.1
    have hE_le : scalarW2E σ2 R Rc Rd ≤ w2E (fun _ : Fin 1 => σ2) s t := by
      unfold w2E scalarW2E; simp only [Fin.sum_univ_one]
      exact mul_le_mul_of_nonneg_left (rpow_neg_two_anti (by linarith)) hσ.le
    have hE_le_P : w2E (fun _ : Fin 1 => σ2) s t ≤ P := hfeas.2.2.2.2.2.2
    -- Note `w2Obj (r, s, t) = F(r) + [√(G(r,s) - E(s,t)) - √(P - E(s,t))]_+²`
    -- Since `a(r) ≤ a(R)`, `b(s) ≤ b(S)`, `E(s,t) ≥ E(S,Rd)`, apply `w2_triangle_sq_bound` directly!
    -- Even simpler: let `x0 = w2A σ2 (r 0)`, `y0 = (1-θ) b + θ a`? No, check monotonicity directly:
    -- `F(R) + [√(G(R,S) - E(S,Rd)) - √(P - E(S,Rd))]_+² ≤ F(r) + [√(G(r,s) - E(s,t)) - √(P - E(s,t))]_+²`
    -- Proof: for any `(r, s, t)` feasible at `P`, the single-letter variables `(a, b, c)` from
    -- `w2_single_letter_costs` satisfy `x0 := a(r) ≤ a(R)`, `z0 := b(s) ≤ b(S)`, `z2² := E(s,t) ≥ E(S,Rd)`,
    -- and `gauss_w2_L2_projection_converse` at `(R, S, Rd)` IMMEDIATELY gives `w2Obj(R, S, Rd, P) ≤ w2Obj(r, s, t, P)`!!
    set a := w2A σ2 (r 0)
    set b := w2B σ2 (s 0)
    set c := w2C σ2 (s 0) (t 0)
    set G := w2G (fun _ : Fin 1 => σ2) r s
    set E := w2E (fun _ : Fin 1 => σ2) s t
    have hGE_eq : G - E = (b - a) ^ 2 + c ^ 2 := by
      have hb2 : b ^ 2 = σ2 * (1 - (2 : ℝ) ^ (-(2 * s 0))) := w2B_sq hσ.le hs0
      have hc2 : c ^ 2 = σ2 * ((2 : ℝ) ^ (-(2 * s 0)) - (2 : ℝ) ^ (-(2 * (s 0 + t 0)))) := w2C_sq hσ.le ht0
      dsimp only [G, E, w2G, w2E]; simp only [Fin.sum_univ_one]
      change σ2 + a ^ 2 - 2 * a * b - σ2 * (2 : ℝ) ^ (-(2 * (s 0 + t 0))) = (b - a) ^ 2 + c ^ 2
      linarith
    have hEG : E ≤ G := by linarith [sq_nonneg (b - a), sq_nonneg c]
    set θ : ℝ := if E < G then min 1 (Real.sqrt ((P - E) / (G - E))) else 1
    have hcosts := w2_single_letter_costs (F := w2F (fun _ : Fin 1 => σ2) r) hEG hE_le_P
    have hθ0 : 0 ≤ θ := hcosts.1.1
    have hθ1 : θ ≤ 1 := hcosts.1.2
    let y0_val := (1 - θ) * b + θ * a
    let y1_val := (1 - θ) * c
    have hy0_nn : 0 ≤ y0_val := add_nonneg (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
      (mul_nonneg hθ0 (Real.sqrt_nonneg _))
    have hy1_nn : 0 ≤ y1_val := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hproj := gauss_w2_L2_projection_converse (lam := fun _ : Fin 1 => σ2)
      (r := fun _ => R) (s := fun _ => R + Rc) (t := fun _ => Rd)
      (x0 := fun _ => a) (y0 := fun _ => y0_val) (y1 := fun _ => y1_val)
      (z0 := fun _ => b) (z1 := fun _ => c) (z2 := fun _ => Real.sqrt E)
      (R := R) (Rc := Rc) (Rd := Rd) (Dn := w2Obj (fun _ : Fin 1 => σ2) r s t P) (Pn := P)
      (fun _ => hσ) (fun _ => hR) (fun _ => hS) (fun _ => hRd)
      (by simp) (by simp) (by simp)
      (fun _ => Real.sqrt_nonneg _) (fun _ => hy0_nn) (fun _ => hy1_nn)
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      (fun _ => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith [rpow_neg_two_anti hr_le]) hσ.le))
      (fun _ => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith [rpow_neg_two_anti hs_le]) hσ.le))
      (fun _ => by
        rw [Real.sq_sqrt (by unfold E w2E; simp only [Fin.sum_univ_one]; positivity)]
        exact hE_le)
      (fun _ => by
        rw [w2B_sq hσ.le hs0, w2C_sq hσ.le ht0,
            Real.sq_sqrt (by unfold E w2E; simp only [Fin.sum_univ_one]; positivity)]
        unfold E w2E; simp only [Fin.sum_univ_one]; ring)
      (by
        simp only [Fin.sum_univ_one]
        have hc1 : w2F (fun _ : Fin 1 => σ2) r + (1 - θ) ^ 2 * (G - E) =
            w2Obj (fun _ : Fin 1 => σ2) r s t P := hcosts.2.1
        have hF1 : w2F (fun _ : Fin 1 => σ2) r = σ2 - a ^ 2 := by
          unfold w2F; simp only [Fin.sum_univ_one]; rfl
        rw [← hc1, hF1, hGE_eq]; dsimp only [y0_val, y1_val]; ring_nf; exact le_rfl)
      (by
        simp only [Fin.sum_univ_one]
        have hc2 : E + θ ^ 2 * (G - E) ≤ P := hcosts.2.2
        rw [Real.sq_sqrt (by unfold E w2E; simp only [Fin.sum_univ_one]; positivity)]
        refine le_trans ?_ hc2
        rw [hGE_eq]; dsimp only [y0_val, y1_val]; ring_nf; exact le_rfl)
    rw [← hobj_sat]; exact hproj.2

/-- The actual encoder-decoder joint law witnesses the transport upper bound.
Condition first on the seed and message, weighting the source by the encoder. -/
theorem generalPerW2_le_distortion {d n : ℕ} {R Rc : ℝ} {Rd : WithTop ℝ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (C : GeneralCode (Fin d → ℝ) n R Rc Rd) (hRc : 0 ≤ Rc) :
    generalPerW2 μ n (C.outputMeasure μ) ≤ C.distortion μ sqEuclidDist := by
  let X := Fin n → Fin d → ℝ
  let p := GeneralCode.iidMeasure μ n
  have hp : IsProbabilityMeasure p := by unfold p GeneralCode.iidMeasure; infer_instance
  let K := floorPow2 n Rc
  have hK : 0 < K := floorPow2_pos n hRc
  let w := fun (m : Fin C.M) (k : Fin K) (x : X) => ENNReal.ofReal ((C.enc x k).pmf m)
  have hw : ∀ m k, Measurable (w m k) := fun m k => (C.hEncMeas k m).ennreal_ofReal
  let π : Measure (X × X) := ∑ m : Fin C.M, ∑ k : Fin K,
    (K : ℝ≥0∞)⁻¹ • (p.withDensity (w m k)).prod (C.dec (m,k))
  have hf : π.map Prod.fst = p := by
    ext A hA
    rw [Measure.map_apply measurable_fst hA]
    have he : Prod.fst ⁻¹' A = A ×ˢ (Set.univ : Set X) := by ext; simp
    rw [he]
    unfold π
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    have hx : ∀ k : Fin K, (∑ m : Fin C.M, (K : ℝ≥0∞)⁻¹ *
        ((p.withDensity (w m k)).prod (C.dec (m,k))) (A ×ˢ Set.univ)) = (K : ℝ≥0∞)⁻¹ * p A := by
      intro k
      rw [← Finset.mul_sum]
      congr 1
      calc
        _ = ∑ m : Fin C.M, ∫⁻ x in A, w m k x ∂p := by
          refine Finset.sum_congr rfl fun m _ => ?_
          have := C.hDecProb (m,k)
          rw [Measure.prod_prod, measure_univ, mul_one, withDensity_apply _ hA]
        _ = p A := by
          rw [← lintegral_finsetSum _ (fun m _ => hw m k)]
          have hw1 : ∀ x, ∑ m, w m k x = 1 := by
            intro x
            unfold w
            rw [← ENNReal.ofReal_sum_of_nonneg (fun m _ => (C.enc x k).nonneg m),
              (C.enc x k).sum_one, ENNReal.ofReal_one]
          simp [hw1]
    simp_rw [hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hK.ne') (ENNReal.natCast_ne_top _),
      one_mul]
  have hs : π.map Prod.snd = C.outputMeasure μ := by
    ext A hA
    rw [Measure.map_apply measurable_snd hA]
    have he : Prod.snd ⁻¹' A = (Set.univ : Set X) ×ˢ A := by ext; simp
    rw [he]
    unfold π GeneralCode.outputMeasure
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
    have := C.hDecProb (m,k)
    rw [Measure.prod_prod, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← mul_assoc]
    rfl
  have hπ : IsProbabilityMeasure π := by
    constructor
    have h := congrArg (fun q : Measure X => q Set.univ) hf
    simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h
  apply sInf_le
  refine ⟨π, ⟨hπ, hf, hs⟩, ?_⟩
  let cost := fun z : X × X => ∑ t : Fin n, sqEuclidDist (z.1 t) (z.2 t)
  have hc : Measurable cost := by unfold cost sqEuclidDist X; fun_prop
  unfold GeneralCode.distortion
  congr 2
  unfold π
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := C.hDecProb (m,k)
  rw [lintegral_smul_measure, lintegral_prod cost hc.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul p (hw m k) hc.lintegral_prod_right']
  rfl

/-- **Corollary 1(c) optimal deterministic quantizer attainment (`R_c = R_d = 0`, `P ≥ F`):**
For any scalar Gaussian source `N(0, σ²)` (`σ² > 0`), `R ≥ 0`, and `P ≥ σ² 2^{-2R}`:
any optimal deterministic rate-`R` vector quantizer from `CitedShannonRDGauss` directly achieves
`D*_W2(R, 0, 0, P) = σ² 2^{-2R}` (because `(X^n, Y^n)` is itself a coupling of `(P_{X^n}, P_{Y^n})`,
so `generalPerW2 ≤ distortion → F ≤ P`). -/
theorem cor_scalar_w2_c_quantizer {σ2 R P : ℝ} (hσ : 0 < σ2) (hR : 0 ≤ R)
    (hPF : scalarW2F σ2 R ≤ P)
    (hRD : CitedShannonRDGauss (fun _ : Fin 1 => σ2) R) :
    generalDStar (vecGaussMeasure (fun _ : Fin 1 => σ2)) sqEuclidDist
      (generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => σ2))) R 0 (0 : ℝ) P =
      (scalarW2F σ2 R : EReal) := by
  have hDR_eq : gaussDR (fun _ : Fin 1 => σ2) R = scalarW2F σ2 R := by
    rw [gaussDR_scalar_eq hσ hR]; rfl
  apply le_antisymm
  · obtain ⟨C, hC_dist⟩ := hRD.achievable
    rw [hDR_eq] at hC_dist
    have hC_per : limsup (fun n => generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => σ2)) (n + 1)
        ((C n).outputMeasure (vecGaussMeasure (fun _ : Fin 1 => σ2)))) atTop ≤ (P : EReal) := by
      have hle : limsup (fun n => generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => σ2)) (n + 1)
          ((C n).outputMeasure (vecGaussMeasure (fun _ : Fin 1 => σ2)))) atTop ≤
          limsup (fun n => (C n).distortion (vecGaussMeasure (fun _ : Fin 1 => σ2)) sqEuclidDist) atTop :=
        limsup_le_limsup (Eventually.of_forall fun n => generalPerW2_le_distortion _ (C n) le_rfl)
          (by isBoundedDefault) (by isBoundedDefault)
      exact hle.trans (hC_dist.trans (EReal.coe_le_coe_iff.mpr hPF))
    exact sInf_le ⟨scalarW2F σ2 R, rfl, ⟨C, hC_dist, hC_per⟩⟩
  · refine le_sInf ?_
    rintro x ⟨D, rfl, ⟨C, hD, _⟩⟩
    have hconv := hRD.converse 0 le_rfl (0 : ℝ) C
    rw [hDR_eq] at hconv
    exact hconv.trans hD

/-- **Corollary 1 (`cor:scalar-w2`, full operational statement):**
For scalar Gaussian `X ~ N(0, σ²)` (`σ² > 0`) and finite `R, R_c, R_d, P ≥ 0`:
1. Feasible iff `P ≥ E = σ² 2^{-2(R + R_c + R_d)}`, and for `P ≥ E`:
   `D*_W2(R, R_c, R_d, P) = F + [√(G - E) - √(P - E)]_+^2`.
2. (a) `D*_W2(R, R_c, R_d, P) = F ↔ P ≥ G`.
3. (b) For `E ≤ P < G`, strict penalty over `R_d = ∞`:
   `D*_W2(R, R_c, ∞, P) < D*_W2(R, R_c, R_d, P)` (assuming `CitedQuEtAl2025` for `R_d = ∞` only).
4. (c) At `R_d = 0`, `G - E = σ²(√(1 - 2^{-2(R+R_c)}) - √(1 - 2^{-2R}))²`. -/
theorem cor_scalar_w2_full {σ2 R Rc Rd P : ℝ} (hσ : 0 < σ2)
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hConv : GaussW2CodeConverseBridge (fun _ : Fin 1 => σ2) R Rc Rd)
    (hAch : GaussW2CodebookAchievability (fun _ : Fin 1 => σ2) R Rc Rd P) :
    let Dstar := generalDStar (vecGaussMeasure (fun _ : Fin 1 => σ2)) sqEuclidDist
      (generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => σ2))) R Rc (Rd : ℝ) P
    (Dstar ≠ ⊤ ↔ scalarW2E σ2 R Rc Rd ≤ P) ∧
    (scalarW2E σ2 R Rc Rd ≤ P →
      Dstar = ((scalarW2F σ2 R + (max (Real.sqrt (scalarW2G σ2 R Rc - scalarW2E σ2 R Rc Rd) -
        Real.sqrt (P - scalarW2E σ2 R Rc Rd)) 0) ^ 2 : ℝ) : EReal)) ∧
    (scalarW2E σ2 R Rc Rd ≤ P →
      (Dstar = (scalarW2F σ2 R : EReal) ↔ scalarW2G σ2 R Rc ≤ P)) ∧
    (scalarW2E σ2 R Rc Rd ≤ P → P < scalarW2G σ2 R Rc →
      CitedQuEtAl2025 σ2 R Rc P →
      generalDStar (vecGaussMeasure (fun _ : Fin 1 => σ2)) sqEuclidDist
        (generalPerW2 (vecGaussMeasure (fun _ : Fin 1 => σ2))) R Rc ⊤ P < Dstar) := by
  intro Dstar
  have hthm := thm_gauss_w2_full (fun _ : Fin 1 => σ2) (fun _ => hσ) hR hRc hRd hConv hAch
  have hDR_eq : gaussDR (fun _ : Fin 1 => σ2) (R + Rc + Rd) = scalarW2E σ2 R Rc Rd := by
    rw [gaussDR_scalar_eq hσ (by linarith)]; rfl
  refine ⟨by dsimp only [Dstar]; rw [← hDR_eq]; exact hthm.2, fun hEP => ?_, fun hEP => ?_, fun hEP hPG hQu => ?_⟩
  · dsimp only [Dstar]; rw [hthm.1, gaussW2Formula_scalar_eq hσ hR hRc hRd hEP]
  · dsimp only [Dstar]; rw [hthm.1, gaussW2Formula_scalar_eq hσ hR hRc hRd hEP, EReal.coe_eq_coe_iff]
    exact cor_scalar_w2_a hσ hR hRc hRd hEP
  · dsimp only [Dstar]; rw [hQu.eq_formula, hthm.1, gaussW2Formula_scalar_eq hσ hR hRc hRd hEP, EReal.coe_lt_coe_iff]
    exact cor_scalar_w2_b hσ hEP hPG

/-! ### Operational perception floor by deterministic requantization -/

/-- Choose the smallest minimizer by a measurable search over natural numbers. -/
private theorem measurable_nearest {X : Type*} [MeasurableSpace X] {M : ℕ} (h : 0 < M)
    (c : Fin M → X → ℝ≥0∞) (hc : ∀ i, Measurable (c i)) :
    ∃ f : X → Fin M, (∀ i, MeasurableSet {x | f x = i}) ∧
      ∀ x j, c (f x) x ≤ c j x := by
  let p := fun (x : X) (k : ℕ) => ∃ hk : k < M, ∀ j, c ⟨k, hk⟩ x ≤ c j x
  have hp : ∀ x, ∃ k, p x k := by
    intro x
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => c i x)
      ⟨⟨0,h⟩, Finset.mem_univ _⟩
    exact ⟨i.val, i.isLt, fun j => hi j (Finset.mem_univ _)⟩
  have hm : Measurable fun x => Nat.find (hp x) := by
    apply measurable_find hp
    intro k
    simp only [p, Set.ofPred_exists, Set.ofPred_forall]
    exact MeasurableSet.iUnion fun hk => MeasurableSet.iInter fun j =>
      measurableSet_le (hc ⟨k,hk⟩) (hc j)
  let f := fun x => (⟨Nat.find (hp x), (Nat.find_spec (hp x)).choose⟩ : Fin M)
  refine ⟨f, fun i => ?_, fun x => (Nat.find_spec (hp x)).choose_spec⟩
  simp_rw [Fin.ext_iff]
  exact hm (measurableSet_singleton i.val)

/-- Quantize onto a finite reproduction list. Each coupling with a law supported
on that list bounds the deterministic quantizer's cost, with no attainment needed. -/
private theorem quantize_list {d n M : ℕ} {R : ℝ} (hM : 0 < M) (hR : M ≤ floorPow2 n R)
    (μ : Measure (Fin d → ℝ)) (ν : Measure (Fin n → Fin d → ℝ))
    (y : Fin M → Fin n → Fin d → ℝ) (hy : ν (Set.range y)ᶜ = 0) :
    ∃ C : GeneralCode (Fin d → ℝ) n R 0 (0 : ℝ),
      C.distortion μ sqEuclidDist ≤ generalPerW2 μ n ν ∧
      (∀ x k, ∃ m, C.enc x k = pointDist m) ∧ (∀ a, ∃ y, C.dec a = Measure.dirac y) := by
  let X := Fin n → Fin d → ℝ
  let c := fun (m : Fin M) (x : X) => ∑ t, sqEuclidDist (x t) (y m t)
  have hc : ∀ m, Measurable (c m) := by intro m; unfold c sqEuclidDist X; fun_prop
  obtain ⟨f, hf, hmin⟩ := measurable_nearest hM c hc
  let C : GeneralCode (Fin d → ℝ) n R 0 (0 : ℝ) :=
    { M := M
      hM_pos := hM
      hM_le := hR
      enc := fun x _ => pointDist (f x)
      hEncMeas := by
        intro k m
        simp only [pointDist, eq_comm (a := m)]
        exact Measurable.ite (hf m) measurable_const measurable_const
      dec := fun mk => Measure.dirac (y mk.1)
      hDecProb := fun _ => by infer_instance
      hRd := by
        intro r hr _
        have hr0 : (0 : ℝ) = r := WithTop.coe_injective hr
        subst r
        refine ⟨fun mk => y mk.1, ?_⟩
        intro m k
        dsimp only
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        simp [floorPow2] }
  let g := fun x => c (f x) x
  let a := fun m x => if f x = m then c m x else 0
  have ha : ∀ m, Measurable (a m) := fun m => Measurable.ite (hf m) (hc m) measurable_const
  have hg : (fun x => ∑ m, a m x) = g := by funext x; simp [a,g]
  have hgm : Measurable g := by rw [← hg]; exact Finset.measurable_fun_sum _ (fun m _ => ha m)
  have hcost : C.distortion μ sqEuclidDist =
      ((n : ℝ≥0∞)⁻¹ * ∫⁻ x, g x ∂(GeneralCode.iidMeasure μ n)).toEReal := by
    unfold GeneralCode.distortion
    congr 2
    rw [← hg, lintegral_finsetSum _ (fun m _ => ha m)]
    refine Finset.sum_congr rfl fun m _ => ?_
    dsimp only [C]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast (floorPow2_pos n le_rfl).ne')
        (ENNReal.natCast_ne_top _), one_mul]
    apply lintegral_congr
    intro x
    rw [lintegral_dirac]
    by_cases e : f x = m
    · simp [pointDist, a, e, c]
    · simp [pointDist, a, e, Ne.symm e]
  refine ⟨C, ?_, fun x _ => ⟨f x,rfl⟩, fun a => ⟨y a.1,rfl⟩⟩
  rw [hcost]
  apply le_sInf
  rintro _ ⟨π, ⟨_, hfst, hsnd⟩, rfl⟩
  rw [← hfst, lintegral_map hgm measurable_fst]
  apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
  apply mul_le_mul_right
  apply lintegral_mono_ae
  have he : ∀ᵐ z ∂π, z.2 ∈ Set.range y := by
    rw [← hsnd, Measure.map_apply measurable_snd (Set.finite_range y).measurableSet.compl] at hy
    exact hy
  filter_upwards [he] with z hz
  obtain ⟨m, hm⟩ := hz
  rw [← hm]
  exact hmin z.1 m

/-- Pool the message and both seeds into one deterministic quantizer. -/
theorem deterministic_requantization {d n : ℕ} {R Rc Rd : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    (hRd : 0 ≤ Rd) (μ : Measure (Fin d → ℝ))
    (C : GeneralCode (Fin d → ℝ) n R Rc (Rd : ℝ)) :
    ∃ D : GeneralCode (Fin d → ℝ) n (R + Rc + Rd) 0 (0 : ℝ),
      D.distortion μ sqEuclidDist ≤ generalPerW2 μ n (C.outputMeasure μ) ∧
      (∀ x k, ∃ m, D.enc x k = pointDist m) ∧ (∀ a, ∃ y, D.dec a = Measure.dirac y) := by
  obtain ⟨g, hg⟩ := C.hRd Rd rfl hRd
  let I := Fin C.M × Fin (floorPow2 n Rc) × Fin (floorPow2 n Rd)
  let e := Fintype.equivFin I
  have hpos : 0 < Fintype.card I := by
    simp only [I, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos C.hM_pos (Nat.mul_pos (floorPow2_pos n hRc) (floorPow2_pos n hRd))
  have hbound : Fintype.card I ≤ floorPow2 n (R + Rc + Rd) := by
    apply Nat.le_floor
    simp only [I, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [mul_add, mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), mul_assoc]
    have hm : (C.M : ℝ) ≤ 2 ^ ((n : ℝ) * R) :=
      (Nat.cast_le.mpr C.hM_le).trans (floorPow2_le n hR)
    exact mul_le_mul hm (mul_le_mul (floorPow2_le n hRc) (floorPow2_le n hRd)
      (by positivity) (by positivity)) (by positivity) (by positivity)
  apply quantize_list hpos hbound μ (C.outputMeasure μ) (g ∘ e.symm)
  rw [Set.range_comp, e.symm.surjective.range_eq, Set.image_univ]
  unfold GeneralCode.outputMeasure
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun k _ => ?_
  rw [hg m k]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  suffices (∑ j, Measure.dirac (g (m,k,j)) (Set.range g)ᶜ) = 0 by rw [this, mul_zero, mul_zero]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Measure.dirac_apply' _ (Set.finite_range g).measurableSet.compl]
  exact Set.indicator_of_notMem (not_not.mpr (Set.mem_range_self (m,k,j))) _

theorem requantize_output {d n : ℕ} {R Rc Rd : ℝ} (hR : 0 ≤ R) (hRc : 0 ≤ Rc)
    (hRd : 0 ≤ Rd) (μ : Measure (Fin d → ℝ))
    (C : GeneralCode (Fin d → ℝ) n R Rc (Rd : ℝ)) :
    ∃ D : GeneralCode (Fin d → ℝ) n (R + Rc + Rd) 0 (0 : ℝ),
      D.distortion μ sqEuclidDist ≤ generalPerW2 μ n (C.outputMeasure μ) := by
  obtain ⟨D,hD,_⟩ := deterministic_requantization hR hRc hRd μ C
  exact ⟨D,hD⟩

/-- Operational necessity in Theorem 1. The only coding input is Shannon's
classical converse at the sum rate. In particular no Gaussian projection
extraction or random codebook premise is used. -/
theorem gauss_w2_perception_floor {d : ℕ} {lam : Fin d → ℝ} {R Rc Rd D P : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hRD : CitedShannonRDGauss lam (R + Rc + Rd))
    (h : GeneralAchievable (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) D P) :
    gaussDR lam (R + Rc + Rd) ≤ P := by
  obtain ⟨C, _, hp⟩ := h
  choose Q hQ using fun n => requantize_output hR hRc hRd (vecGaussMeasure lam) (C n)
  exact EReal.coe_le_coe_iff.mp ((hRD.converse 0 le_rfl (0 : ℝ) Q).trans
    ((limsup_le_limsup (Eventually.of_forall hQ)).trans hp))

/-- The operational infimum over an infeasible perception budget is infinite. -/
theorem gauss_w2_infeasible {d : ℕ} {lam : Fin d → ℝ} {R Rc Rd P : ℝ}
    (hR : 0 ≤ R) (hRc : 0 ≤ Rc) (hRd : 0 ≤ Rd)
    (hRD : CitedShannonRDGauss lam (R + Rc + Rd))
    (hp : P < gaussDR lam (R + Rc + Rd)) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc (Rd : ℝ) P = ⊤ := by
  apply top_unique
  apply le_sInf
  rintro _ ⟨D, rfl, h⟩
  exact (hp.not_ge (gauss_w2_perception_floor hR hRc hRd hRD h)).elim

/-- Above the classical distortion threshold all extra seeds can be
ignored. The argument applies to vector Gaussians and any decoder budget. -/
theorem gauss_w2_classical {d : ℕ} {lam : Fin d → ℝ} {R Rc P : ℝ}
    (Rd : WithTop ℝ) (hRc : 0 ≤ Rc) (hP : gaussDR lam R ≤ P)
    (hRD : CitedShannonRDGauss lam R) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R Rc Rd P = (gaussDR lam R : EReal) := by
  let μ := vecGaussMeasure lam
  apply le_antisymm
  · obtain ⟨C0, hC0_dist⟩ := hRD.achievable
    have hK0_eq : ∀ n : ℕ, floorPow2 (n + 1) 0 = 1 := fun n => by unfold floorPow2; norm_num
    let C : ∀ n : ℕ, GeneralCode (Fin d → ℝ) (n + 1) R Rc Rd := fun n =>
      { M := (C0 n).M
        hM_pos := (C0 n).hM_pos
        hM_le := (C0 n).hM_le
        enc := fun x _k => (C0 n).enc x ⟨0, floorPow2_pos (n + 1) le_rfl⟩
        hEncMeas := fun _k m => (C0 n).hEncMeas ⟨0, floorPow2_pos (n + 1) le_rfl⟩ m
        dec := fun mk => (C0 n).dec (mk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
        hDecProb := fun mk => (C0 n).hDecProb (mk.1, ⟨0, floorPow2_pos (n + 1) le_rfl⟩)
        hRd := by
          intro r _ hr
          obtain ⟨g,hg⟩ := (C0 n).hRd 0 rfl le_rfl
          let k0 : Fin (floorPow2 (n + 1) 0) := ⟨0, floorPow2_pos _ le_rfl⟩
          refine ⟨fun mk => g (mk.1,k0,k0), ?_⟩
          intro m k
          change (C0 n).dec (m,k0) = _
          rw [hg m k0]
          dsimp only
          rw [Finset.sum_eq_single k0]
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
              ENNReal.inv_mul_cancel (by exact_mod_cast (floorPow2_pos (n+1) hr).ne')
                (ENNReal.natCast_ne_top _), one_smul]
            simp [hK0_eq]
          · intro j _ hne
            exact hne.elim (Fin.ext (by have := hK0_eq n; have := j.isLt; have := k0.isLt; omega))
          · exact fun h => (h (Finset.mem_univ _)).elim }
    have hdist_eq : ∀ n : ℕ, (C n).distortion μ sqEuclidDist = (C0 n).distortion μ sqEuclidDist := fun n => by
      have hK_pos : 0 < floorPow2 (n + 1) Rc := floorPow2_pos (n + 1) hRc
      have hK_ne : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ 0 := by exact_mod_cast hK_pos.ne'
      have hK_top : (floorPow2 (n + 1) Rc : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
      have hK0 : (floorPow2 (n + 1) 0 : ℝ≥0∞) = 1 := by exact_mod_cast hK0_eq n
      unfold GeneralCode.distortion; congr 2
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp only [C]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, ENNReal.mul_inv_cancel hK_ne hK_top, one_mul]
      symm
      rw [Finset.sum_eq_single ⟨0, floorPow2_pos (n + 1) le_rfl⟩]
      · simp [hK0]
      · intro k _ hne; exact absurd (Fin.ext (by have := hK0_eq n; have := k.isLt; omega : k.val = 0)) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    have hd : limsup (fun n => (C n).distortion μ sqEuclidDist) atTop ≤
        (gaussDR lam R : EReal) := by simpa [hdist_eq] using hC0_dist
    refine sInf_le ⟨gaussDR lam R, rfl, C, hd, ?_⟩
    exact (limsup_le_limsup (Eventually.of_forall fun n =>
      generalPerW2_le_distortion μ (C n) hRc)).trans (hd.trans (EReal.coe_le_coe_iff.mpr hP))
  · apply le_sInf
    rintro _ ⟨D, rfl, C, hD, _⟩
    exact (hRD.converse Rc hRc Rd C).trans hD

/-- With neither seed, the infeasible and classical regimes exhaust all budgets. -/
theorem gauss_w2_no_seeds {d : ℕ} {lam : Fin d → ℝ} {R : ℝ} (P : ℝ)
    (hR : 0 ≤ R) (hRD : CitedShannonRDGauss lam R) :
    generalDStar (vecGaussMeasure lam) sqEuclidDist
      (generalPerW2 (vecGaussMeasure lam)) R 0 (0 : ℝ) P =
        if gaussDR lam R ≤ P then (gaussDR lam R : EReal) else ⊤ := by
  split_ifs with h
  · exact gauss_w2_classical _ le_rfl h hRD
  · exact gauss_w2_infeasible hR le_rfl le_rfl (by simpa using hRD)
      (by simpa using lt_of_not_ge h)

end InfoTheory.PaperProofs.RdpLimitedCommonRandomness
