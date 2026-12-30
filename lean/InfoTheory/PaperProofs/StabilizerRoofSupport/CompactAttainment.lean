import InfoTheory.PaperProofs.StabilizerRoofSupport.FlaggedState
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Compact Attainment and Theorem 2: Exact Rate and Strict Subadditivity Gap

Formalizes:
- **Compact attainment** (`roofC_attained`): for every `α > 1` and density matrix `ρ`, the
  infimum defining `C(ρ)` is attained by a finite pure-state ensemble;
- **Support containment & marginal identity** for tensor powers `ρ_r^{⊗ j}`;
- **Integer-order strict word-span inequality**: for integer `α ≥ 2`, `m ≥ 1`, arbitrary `r ≥ 0`,
  `h(z) ≤ W(z)` on unit word-span vectors, strictly unless `z` is supported on a single word;
- **Theorem 2** (`thm:rate`): for `η < 1` (Lemma 1) or integer `α ≥ 2` with arbitrary `m ≥ 1, r ≥ 0`,
  every `0 < q < 1`, and every `j ≥ 1`:
  - `G(ρ_r^{⊗ j}) = (1 - q + q s)^j`,
  - `G_p(ρ_r^{⊗ j}) = (1 - q + q s^p)^j`,
  - `L^∞(ρ_r) = -log₂(1 - q + q s^p) / (α - 1)`,
  - `C^∞(ρ_r) = -K log₂(1 - q + q s) < C(ρ_r^{⊗ j}) / j`,
  - `L^∞(ρ_r) < C^∞(ρ_r)`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.StabilizerRoof

/-! ### Compact attainment of `roofC` -/

/-- Unbundled stabilizer entropy of a vector `ψ`. -/
noncomputable def stabEntropyVec (α : ℝ) {n : ℕ} (ψ : QubitVec n) : ℝ :=
  -stabK α * Real.logb 2 (pauliNorm α ψ)

lemma continuous_finset_sum_aux {X Y : Type*} [TopologicalSpace X] [AddCommMonoid Y]
    [TopologicalSpace Y] [ContinuousAdd Y] {ι : Type*} (s : Finset ι) (f : ι → X → Y)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuous_pauliPowerSum (α : ℝ) (hα : 0 < α) (n : ℕ) :
    Continuous (fun ψ : QubitVec n => pauliPowerSum α ψ) := by
  unfold pauliPowerSum
  refine continuous_const.mul (continuous_finset_sum_aux _ _ fun P _ => ?_)
  have hbil : Continuous (fun ψ : QubitVec n => pauliBilinear P ψ ψ) := by
    unfold pauliBilinear
    refine continuous_finset_sum_aux _ _ fun x _ => continuous_finset_sum_aux _ _ fun y _ => ?_
    exact ((continuous_apply x).star.mul continuous_const).mul (continuous_apply y)
  exact hbil.norm.rpow_const (fun _ => Or.inr (by linarith))

lemma continuous_pauliNorm (α : ℝ) (hα : 0 < α) (n : ℕ) :
    Continuous (fun ψ : QubitVec n => pauliNorm α ψ) := by
  unfold pauliNorm
  exact (continuous_pauliPowerSum α hα n).rpow_const (fun _ => Or.inr (by positivity))

lemma continuous_proj (n : ℕ) : Continuous (fun ψ : QubitVec n => proj ψ) := by
  change Continuous (fun ψ : QubitVec n => fun x y : QubitIdx n => ψ x * star (ψ y))
  rw [continuous_pi_iff]; intro x
  rw [continuous_pi_iff]; intro y
  exact (continuous_apply x).mul (continuous_apply y).star

lemma isCompact_unitVec (n : ℕ) : IsCompact {ψ : QubitVec n | qNormSq ψ = 1} := by
  have hcont : Continuous (fun ψ : QubitVec n => qNormSq ψ) := by
    unfold qNormSq
    exact continuous_finset_sum_aux _ _ fun x _ => Complex.continuous_normSq.comp (continuous_apply x)
  have hclosed : IsClosed {ψ : QubitVec n | qNormSq ψ = 1} :=
    isClosed_eq hcont continuous_const
  have hbdd : Bornology.IsBounded {ψ : QubitVec n | qNormSq ψ = 1} := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : QubitVec n)]
    refine ⟨1, fun ψ hψ => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro x
    have hx : Complex.normSq (ψ x) ≤ 1 := by
      have hle : Complex.normSq (ψ x) ≤ ∑ y : QubitIdx n, Complex.normSq (ψ y) :=
        Finset.single_le_sum (f := fun y => Complex.normSq (ψ y))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ x)
      exact hle.trans (le_of_eq hψ)
    rw [Complex.norm_def]
    exact Real.sqrt_le_one.mpr hx
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Compactness of the convex hull of a compact nonempty subset of a finite-dimensional real
vector space (via Carathéodory's theorem). -/
lemma isCompact_convexHull_of_isCompact {E : Type} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) (hne : s.Nonempty) :
    IsCompact (convexHull ℝ s) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let d : ℕ := Module.finrank ℝ E + 1
  let f : (Fin d → ℝ) × (Fin d → E) → E := fun p => ∑ i : Fin d, p.1 i • p.2 i
  have hf_cont : Continuous f :=
    continuous_finset_sum_aux Finset.univ
      (fun (i : Fin d) (p : (Fin d → ℝ) × (Fin d → E)) => p.1 i • p.2 i) fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have hdom : IsCompact (stdSimplex ℝ (Fin d) ×ˢ Set.pi Set.univ (fun _ : Fin d => s)) :=
    (isCompact_stdSimplex ℝ (Fin d)).prod (isCompact_univ_pi fun _ => hs)
  have himg : convexHull ℝ s = f '' (stdSimplex ℝ (Fin d) ×ˢ Set.pi Set.univ (fun _ : Fin d => s)) := by
    apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨ι, hfin, z, w, hz, hind, hw_pos, hw_sum, hxz⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      have hcard : Fintype.card ι ≤ d := by
        have hlt := AffineIndependent.card_le_finrank_succ hind
        exact hlt.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
      let w' : Fin d → ℝ := fun i =>
        if h : (i : ℕ) < Fintype.card ι then w (e.symm ⟨i, h⟩) else 0
      let z' : Fin d → E := fun i =>
        if h : (i : ℕ) < Fintype.card ι then z (e.symm ⟨i, h⟩) else x₀
      have hsum_eq : ∀ {M : Type} [AddCommMonoid M] (g : ι → M),
          ∑ i : Fin d, (if h : (i : ℕ) < Fintype.card ι then g (e.symm ⟨i, h⟩) else 0) =
          ∑ k : ι, g k := by
        intro M _ g
        rw [← Fintype.sum_equiv e.symm (fun j : Fin (Fintype.card ι) => g (e.symm j)) g
          (fun _ => rfl)]
        rw [Fin.sum_univ_eq_sum_range (fun n => if h : n < Fintype.card ι then g (e.symm ⟨n, h⟩) else 0)]
        have hrhs : ∑ j : Fin (Fintype.card ι), g (e.symm j) =
            ∑ n ∈ Finset.range (Fintype.card ι),
              if h : n < Fintype.card ι then g (e.symm ⟨n, h⟩) else 0 := by
          rw [Finset.sum_fin_eq_sum_range]
        rw [hrhs]
        symm
        refine Finset.sum_subset (Finset.range_mono hcard) fun n hn hn' => ?_
        simp only [Finset.mem_range] at hn hn'
        exact dif_neg hn'
      refine ⟨(w', z'), ⟨⟨fun i => ?_, ?_⟩, fun i _ => ?_⟩, ?_⟩
      · dsimp [w']; split_ifs with h
        · exact (hw_pos _).le
        · exact le_rfl
      · dsimp [w']; rw [hsum_eq w]; exact hw_sum
      · dsimp [z']; split_ifs with h
        · exact hz ⟨_, rfl⟩
        · exact hx₀
      · dsimp [f, w', z']
        have hterm : ∀ i : Fin d,
            (if h : (i : ℕ) < Fintype.card ι then w (e.symm ⟨i, h⟩) else 0) •
            (if h : (i : ℕ) < Fintype.card ι then z (e.symm ⟨i, h⟩) else x₀) =
            if h : (i : ℕ) < Fintype.card ι then w (e.symm ⟨i, h⟩) • z (e.symm ⟨i, h⟩) else 0 := by
          intro i; split_ifs <;> simp
        simp_rw [hterm]
        rw [hsum_eq (fun k => w k • z k)]
        exact hxz
    · rintro _ ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw0 i) hw1
        (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i)))
  rw [himg]
  exact hdom.image hf_cont

set_option maxHeartbeats 600000 in
/-- **Compact attainment of `roofC`**: for every `α > 1` and density matrix `ρ`, there exists a
finite pure-state ensemble attaining `roofC α ρ`. -/
theorem roofC_attained {α : ℝ} (hα : 1 < α) {n : ℕ} (ρ : DensityMatrix n) :
    ∃ E : PureEnsemble ρ,
      ∑ i : Fin E.card, E.prob i * stabEntropy α (E.state i).vec = roofC α ρ := by
  let S : Set (QubitVec n) := {ψ | qNormSq ψ = 1}
  let Φ : QubitVec n → QubitMat n × ℝ := fun ψ => (proj ψ, stabEntropyVec α ψ)
  have hΦ_cont : ContinuousOn Φ S := by
    refine ContinuousOn.prodMk (continuous_proj n).continuousOn ?_
    refine continuousOn_const.mul ?_
    refine ContinuousOn.div ?_ continuousOn_const (fun _ _ => ne_of_gt (Real.log_pos (by norm_num)))
    refine (continuous_pauliNorm α (by linarith) n).continuousOn.log ?_
    intro ψ hψ
    exact (pauliNorm_pos (α := α) ⟨ψ, hψ⟩).ne'
  have hK_comp : IsCompact (Φ '' S) := (isCompact_unitVec n).image_of_continuousOn hΦ_cont
  have hK_ne : (Φ '' S).Nonempty := ⟨Φ (pureZero n).vec, (pureZero n).vec, (pureZero n).normSq_eq_one, rfl⟩
  have hCH_comp : IsCompact (convexHull ℝ (Φ '' S)) :=
    isCompact_convexHull_of_isCompact hK_comp hK_ne
  -- Show that `roofCSet α ρ = {y : ℝ | (ρ.mat, y) ∈ convexHull ℝ (Φ '' S)}`
  have hset_eq : roofCSet α ρ = {y : ℝ | (ρ.mat, y) ∈ convexHull ℝ (Φ '' S)} := by
    ext y
    constructor
    · rintro ⟨E, rfl⟩
      rw [Set.mem_setOf_eq]
      have hmem : ∀ i : Fin E.card, Φ (E.state i).vec ∈ Φ '' S := fun i =>
        ⟨(E.state i).vec, (E.state i).normSq_eq_one, rfl⟩
      have hconv := (convex_convexHull ℝ (Φ '' S)).sum_mem
        (fun i _ => E.prob_nonneg i) E.sum_prob (fun i _ => subset_convexHull ℝ _ (hmem i))
      have heq : ∑ i : Fin E.card, E.prob i • Φ (E.state i).vec =
          (ρ.mat, ∑ i : Fin E.card, E.prob i * stabEntropy α (E.state i).vec) := by
        apply Prod.ext
        · simp only [Prod.fst_sum, Prod.smul_fst, Φ]
          rw [← E.decomp]
          ext a b
          simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
        · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, Φ, stabEntropyVec, stabEntropy]
      rwa [heq] at hconv
    · intro hy
      rw [Set.mem_setOf_eq, mem_convexHull_iff_exists_fintype] at hy
      rcases hy with ⟨ι, _, w, z, hw0, hw1, hz, hsum⟩
      let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      have hchoose : ∀ i : Fin (Fintype.card ι),
          ∃ ψ : QubitVec n, qNormSq ψ = 1 ∧ Φ ψ = z (e i) := by
        intro i
        rcases hz (e i) with ⟨ψ, hψS, hΦψ⟩
        exact ⟨ψ, hψS, hΦψ⟩
      choose ψ hψ_norm hψ_eq using hchoose
      let E : PureEnsemble ρ :=
        { card := Fintype.card ι
          prob := fun i => w (e i)
          state := fun i => ⟨ψ i, hψ_norm i⟩
          prob_nonneg := fun i => hw0 (e i)
          sum_prob := by
            rw [Fintype.sum_equiv e _ w (fun _ => rfl)]
            exact hw1
          decomp := by
            have h1 := congrArg Prod.fst hsum
            simp only [Prod.fst_sum, Prod.smul_fst] at h1
            rw [← h1, ← Fintype.sum_equiv e _ (fun x => w x • (z x).1) (fun _ => rfl)]
            ext a b
            simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
            refine Finset.sum_congr rfl fun i _ => ?_
            have := congrArg Prod.fst (hψ_eq i)
            dsimp [Φ] at this
            rw [this] }
      refine ⟨E, ?_⟩
      have h2 := congrArg Prod.snd hsum
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] at h2
      rw [← h2, ← Fintype.sum_equiv e _ (fun x => w x * (z x).2) (fun _ => rfl)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := congrArg Prod.snd (hψ_eq i)
      dsimp [Φ, stabEntropyVec] at this
      simp only [E, stabEntropy]
      rw [this]
  -- `roofCSet α ρ` is closed and bounded, hence compact, so `sInf` is attained
  have hclosed : IsClosed (roofCSet α ρ) := by
    rw [hset_eq]
    exact hCH_comp.isClosed.preimage (continuous_const.prodMk continuous_id)
  have hne : (roofCSet α ρ).Nonempty := roofCSet_nonempty α ρ
  have hbdd : BddBelow (roofCSet α ρ) := roofCSet_bddBelow hα ρ
  have hmem : roofC α ρ ∈ roofCSet α ρ := hclosed.csInf_mem hne hbdd
  rcases hmem with ⟨E, hE⟩
  exact ⟨E, hE.symm⟩

/-! ### Tensor power decomposition and support containment for `ρ_r^{⊗ j}` -/

/-- Probability of word `b : Fin j → Bool` in `ρ_r^{⊗ j}`: `∏_i (if b_i then q else 1 - q)`. -/
def wordProb (q : ℝ) {j : ℕ} (b : Fin j → Bool) : ℝ :=
  ∏ i : Fin j, if b i then q else 1 - q

lemma wordProb_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {j : ℕ} (b : Fin j → Bool) :
    0 ≤ wordProb q b :=
  Finset.prod_nonneg fun i _ => by cases b i <;> simp <;> linarith

lemma wordProb_pos {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {j : ℕ} (b : Fin j → Bool) :
    0 < wordProb q b :=
  Finset.prod_pos fun i _ => by cases b i <;> simp <;> linarith

lemma wordProb_snoc (q : ℝ) {j : ℕ} (b : Fin j → Bool) (last : Bool) :
    wordProb q (Fin.snoc (α := fun _ => Bool) b last) =
      wordProb q b * (if last then q else 1 - q) := by
  unfold wordProb
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma sum_wordProb_mul_pow (q x : ℝ) :
    ∀ j : ℕ, ∑ b : Fin j → Bool, wordProb q b * x ^ (wordWeight b) = (1 - q + q * x) ^ j
  | 0 => by
    rw [Fintype.sum_unique]
    simp [wordProb, wordWeight]
  | j + 1 => by
    rw [Fintype.sum_equiv (splitWordEquiv j) _
      (fun p : (Fin j → Bool) × Bool =>
        wordProb q (Fin.snoc (α := fun _ => Bool) p.1 p.2) *
          x ^ (wordWeight (Fin.snoc (α := fun _ => Bool) p.1 p.2)))
      (fun b => by
        have hb : Fin.snoc (α := fun _ => Bool) (fun i => b i.castSucc) (b (Fin.last j)) = b :=
          (splitWordEquiv j).left_inv b
        dsimp only [splitWordEquiv]
        congr 1
        · exact congrArg (wordProb q) hb.symm
        · congr 1; exact congrArg wordWeight hb.symm)]
    rw [Fintype.sum_prod_type_right, Fintype.sum_bool]
    dsimp only
    simp_rw [wordProb_snoc, wordWeight_snoc]
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero, pow_succ]
    have h1 : ∑ b : Fin j → Bool, wordProb q b * (1 - q) * x ^ wordWeight b =
        (1 - q) * ∑ b : Fin j → Bool, wordProb q b * x ^ wordWeight b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    have h2 : ∑ b : Fin j → Bool, wordProb q b * q * (x ^ wordWeight b * x) =
        (q * x) * ∑ b : Fin j → Bool, wordProb q b * x ^ wordWeight b := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
    rw [h1, h2, sum_wordProb_mul_pow q x j]
    ring

lemma sum_wordProb (q : ℝ) (j : ℕ) : ∑ b : Fin j → Bool, wordProb q b = 1 := by
  simpa using sum_wordProb_mul_pow q 1 j

lemma dmPow_rhoFlag_mat {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m r : ℕ) :
    ∀ j : ℕ, (dmPow (rhoFlag q hq0 hq1 m r) j).mat =
      ∑ b : Fin j → Bool, (wordProb q b : ℂ) • proj (wordVec m r j b)
  | 0 => by
    rw [Fintype.sum_unique]
    ext x y
    simp only [dmPow, dmZero, wordProb, proj, wordVec, Finset.univ_eq_empty, Finset.prod_empty,
      Complex.ofReal_one, one_smul, Matrix.of_apply, Matrix.one_apply, star_one, mul_one]
    have hxy : x = y := funext fun i => Fin.elim0 i
    simp [hxy]
  | j + 1 => by
    change matTensor (dmPow (rhoFlag q hq0 hq1 m r) j).mat (rhoFlag q hq0 hq1 m r).mat = _
    rw [dmPow_rhoFlag_mat hq0 hq1 m r j]
    rw [Fintype.sum_equiv (splitWordEquiv j) _
      (fun p : (Fin j → Bool) × Bool =>
        (wordProb q (Fin.snoc (α := fun _ => Bool) p.1 p.2) : ℂ) •
          proj (vecTensor (wordVec m r j p.1) (if p.2 then blockV m r else blockU m r)))
      (fun b => by
        have hb : Fin.snoc (α := fun _ => Bool) (fun i => b i.castSucc) (b (Fin.last j)) = b :=
          (splitWordEquiv j).left_inv b
        dsimp only [splitWordEquiv, wordVec]
        congr 1; exact congrArg (fun c => (wordProb q c : ℂ)) hb.symm)]
    rw [Fintype.sum_prod_type_right]
    ext x y
    have hbool : ∀ f : Bool → ℂ, ∑ a : Bool, f a = f false + f true := fun f => by
      rw [Fintype.sum_bool, add_comm]
    simp only [Matrix.sum_apply, hbool, matTensor, rhoFlag, Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte, proj_vecTensor,
      wordProb_snoc, Complex.ofReal_mul, Finset.sum_mul]
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun b _ => by ring
    · refine Finset.sum_congr rfl fun b _ => by ring

/-- Every pure state with positive weight in any ensemble of `ρ_r^{⊗ j}` lies in the word span. -/
lemma ensemble_in_wordSpan {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m r j : ℕ)
    (E : PureEnsemble (dmPow (rhoFlag q hq0 hq1 m r) j)) (i : Fin E.card) (hi : 0 < E.prob i) :
    (E.state i).vec = wordCombo m r j (fun b => qInner (wordVec m r j b) (E.state i).vec) := by
  let ψ := (E.state i).vec
  let c : (Fin j → Bool) → ℂ := fun b => qInner (wordVec m r j b) ψ
  let φ : QubitVec (blockSize m r * j) := ψ - wordCombo m r j c
  -- φ is orthogonal to every wordVec b
  have horth : ∀ b : Fin j → Bool, qInner (wordVec m r j b) φ = 0 := by
    intro b
    have hsub : qInner (wordVec m r j b) (ψ - wordCombo m r j c) =
        qInner (wordVec m r j b) ψ - qInner (wordVec m r j b) (wordCombo m r j c) := by
      simp only [qInner, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hsub]
    have hwc : qInner (wordVec m r j b) (wordCombo m r j c) = c b := by
      unfold wordCombo
      rw [qInner_sum_right]
      simp only [qInner_smul_right, wordVec_orthonormal, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hwc]; exact sub_self _
  -- Compute ⟨φ | ρ^{⊗ j} | φ⟩ = 0 using dmPow_rhoFlag_mat
  have hquad : ∀ (v : QubitVec (blockSize m r * j)) (u : QubitVec (blockSize m r * j)),
      (star v ⬝ᵥ (proj u).mulVec v) = (Complex.normSq (qInner u v) : ℂ) := by
    intro v u
    simp only [dotProduct, Matrix.mulVec, proj, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    have h1 : ∑ x, ∑ y, star (v x) * (u x * star (u y) * v y) =
        (∑ x, star (v x) * u x) * (∑ y, star (u y) * v y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1]
    have hconj : (∑ x, star (v x) * u x) = star (qInner u v) := by
      rw [qInner_conj_symm]; rfl
    rw [hconj]; exact complex_star_mul (qInner u v)
  have hzero : star φ ⬝ᵥ (dmPow (rhoFlag q hq0 hq1 m r) j).mat.mulVec φ = 0 := by
    rw [dmPow_rhoFlag_mat]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, hquad, horth, map_zero, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]
  -- On the other hand, using E.decomp, it equals ∑ k, p_k |⟨ψ_k | φ⟩|^2 ≥ p_i |⟨ψ | φ⟩|^2
  have hE : star φ ⬝ᵥ (dmPow (rhoFlag q hq0 hq1 m r) j).mat.mulVec φ =
      ((∑ l : Fin E.card, E.prob l * Complex.normSq (qInner (E.state l).vec φ) : ℝ) : ℂ) := by
    rw [← E.decomp]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, hquad]
    push_cast; rfl
  have hsum_zero : ∑ l : Fin E.card, E.prob l * Complex.normSq (qInner (E.state l).vec φ) = 0 :=
    Complex.ofReal_injective (hE.symm.trans hzero)
  have hterm_zero : E.prob i * Complex.normSq (qInner ψ φ) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun l _ =>
      mul_nonneg (E.prob_nonneg l) (Complex.normSq_nonneg _))).mp hsum_zero i (Finset.mem_univ i)
  have hinner_zero : qInner ψ φ = 0 :=
    Complex.normSq_eq_zero.mp ((mul_eq_zero.mp hterm_zero).resolve_left hi.ne')
  have hwc_orth : qInner (wordCombo m r j c) φ = 0 := by
    unfold wordCombo
    rw [qInner_sum_left]
    simp only [qInner_smul_left, horth, mul_zero, Finset.sum_const_zero]
  have hphi_self : qInner φ φ = 0 := by
    have hsub : qInner (ψ - wordCombo m r j c) φ = qInner ψ φ - qInner (wordCombo m r j c) φ := by
      simp only [qInner, Pi.sub_apply, star_sub, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hinner_zero, hwc_orth, sub_zero]
  have hphi_zero : φ = 0 := (qNormSq_eq_zero_iff φ).mp (Complex.ofReal_injective (by
    rw [← qInner_self, hphi_self, Complex.ofReal_zero]))
  exact sub_eq_zero.mp hphi_zero

/-- Marginal word-weight identity: for any ensemble `E` of `ρ_r^{⊗ j}` and any word `b`,
`∑ i, E.prob i * |⟨b | ψ_i⟩|^2 = wordProb q b`. -/
lemma ensemble_word_marginal {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m r j : ℕ)
    (E : PureEnsemble (dmPow (rhoFlag q hq0 hq1 m r) j)) (b : Fin j → Bool) :
    ∑ i : Fin E.card, E.prob i * Complex.normSq (qInner (wordVec m r j b) (E.state i).vec) =
      wordProb q b := by
  have hquad : ∀ (v u : QubitVec (blockSize m r * j)),
      (star v ⬝ᵥ (proj u).mulVec v) = (Complex.normSq (qInner v u) : ℂ) := by
    intro v u
    simp only [dotProduct, Matrix.mulVec, proj, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
    have h1 : ∑ x, ∑ y, star (v x) * (u x * star (u y) * v y) =
        (∑ x, star (v x) * u x) * (∑ y, star (u y) * v y) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [h1]
    have hconj : (∑ y, star (u y) * v y) = star (qInner v u) := by
      rw [qInner_conj_symm]; rfl
    rw [hconj]; exact complex_mul_star (qInner v u)
  have hlhs : star (wordVec m r j b) ⬝ᵥ (dmPow (rhoFlag q hq0 hq1 m r) j).mat.mulVec
      (wordVec m r j b) =
      ((∑ i : Fin E.card, E.prob i *
        Complex.normSq (qInner (wordVec m r j b) (E.state i).vec) : ℝ) : ℂ) := by
    rw [← E.decomp]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, hquad]
    push_cast; rfl
  have hrhs : star (wordVec m r j b) ⬝ᵥ (dmPow (rhoFlag q hq0 hq1 m r) j).mat.mulVec
      (wordVec m r j b) = (wordProb q b : ℂ) := by
    rw [dmPow_rhoFlag_mat]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul,
      smul_eq_mul, hquad, wordVec_orthonormal]
    have hite : ∀ c : Fin j → Bool,
        (wordProb q c : ℂ) * (Complex.normSq (if b = c then (1 : ℂ) else 0) : ℂ) =
        if b = c then (wordProb q c : ℂ) else 0 := by
      intro c; split_ifs <;> simp
    simp only [hite, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Complex.ofReal_injective (hlhs.symm.trans hrhs)

/-- The canonical word ensemble of `ρ_r^{⊗ j}` with probabilities `wordProb q b` and states
`wordVec m r j b`. -/
noncomputable def wordEnsemble {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (m r j : ℕ) :
    PureEnsemble (dmPow (rhoFlag q hq0 hq1 m r) j) :=
  let e : Fin (Fintype.card (Fin j → Bool)) ≃ (Fin j → Bool) := (Fintype.equivFin _).symm
  { card := Fintype.card (Fin j → Bool)
    prob := fun i => wordProb q (e i)
    state := fun i => ⟨wordVec m r j (e i), by
      have h := wordVec_orthonormal m r j (e i) (e i)
      simp only [↓reduceIte, qInner_self] at h
      exact Complex.ofReal_injective (by simpa using h)⟩
    prob_nonneg := fun i => wordProb_nonneg hq0 hq1 (e i)
    sum_prob := by
      rw [Fintype.sum_equiv e _ (wordProb q) (fun _ => rfl)]
      exact sum_wordProb q j
    decomp := by
      rw [dmPow_rhoFlag_mat, Fintype.sum_equiv e _
        (fun b => (wordProb q b : ℂ) • proj (wordVec m r j b)) (fun _ => rfl)] }

lemma pauliNorm_wordVec {α : ℝ} (hα : 1 < α) (m r : ℕ) :
    ∀ (j : ℕ) (b : Fin j → Bool),
      pauliNorm α (wordVec m r j b) = (sParam α m) ^ (wordWeight b)
  | 0, b => by
    have hcard : wordWeight b = 0 := by simp [wordWeight]
    rw [hcard, pow_zero]
    unfold pauliNorm pauliPowerSum
    simp [wordVec, pauliBilinear, pauliMat, Fintype.sum_unique]
  | j + 1, b => by
    have hwt : wordWeight b = wordWeight (fun i : Fin j => b i.castSucc) +
        if b (Fin.last j) then 1 else 0 := by
      have hb : Fin.snoc (α := fun _ => Bool) (fun i : Fin j => b i.castSucc) (b (Fin.last j)) = b :=
        (splitWordEquiv j).left_inv b
      conv_lhs => rw [← hb]
      exact wordWeight_snoc _ _
    simp only [wordVec, pauliNorm_vecTensor, pauliNorm_wordVec hα m r j, hwt]
    cases b (Fin.last j)
    · simp [pauliNorm_blockU hα]
    · simp [pauliNorm_blockV hα, pow_succ]

/-! ### Integer-order strict word-span inequality (`α : ℕ, α ≥ 2`, arbitrary `m ≥ 1, r ≥ 0`) -/

/-- Qubit permutation moving coordinate `N₀` (the flag of the last block) to position `0`,
followed by the `N₀` prefix qubits and the `m + r` data+tag qubits. -/
def moveFlagToFrontEquiv (N₀ k : ℕ) : Fin (1 + (N₀ + k)) ≃ Fin (N₀ + (1 + k)) where
  toFun i :=
    if h0 : (i : ℕ) = 0 then ⟨N₀, by omega⟩
    else if h1 : (i : ℕ) ≤ N₀ then ⟨i - 1, by omega⟩
    else ⟨i, by omega⟩
  invFun j :=
    if h1 : (j : ℕ) < N₀ then ⟨j + 1, by omega⟩
    else if h2 : (j : ℕ) = N₀ then ⟨0, by omega⟩
    else ⟨j, by omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h0 : (i : ℕ) = 0
    · simp [h0]
    · by_cases h1 : (i : ℕ) ≤ N₀
      · have hlt : (i : ℕ) - 1 < N₀ := by omega
        simp [h0, h1, hlt]; omega
      · have hge : ¬ ((i : ℕ) < N₀) := by omega
        have hne : (i : ℕ) ≠ N₀ := by omega
        simp [h0, h1, hge, hne]
  right_inv j := by
    ext
    dsimp only
    by_cases h1 : (j : ℕ) < N₀
    · have hne : (j : ℕ) + 1 ≠ 0 := by omega
      have hle : (j : ℕ) + 1 ≤ N₀ := by omega
      simp [h1, hne, hle]
    · by_cases h2 : (j : ℕ) = N₀
      · simp [h1, h2]
      · have hne : (j : ℕ) ≠ 0 := by omega
        have hgt : ¬ ((j : ℕ) ≤ N₀) := by omega
        simp [h1, h2, hne, hgt]

lemma permVec_moveFlag {N₀ k : ℕ} (ψ : QubitVec N₀) (f : QubitVec 1) (dt : QubitVec k) :
    permVec (moveFlagToFrontEquiv N₀ k) (vecTensor ψ (vecTensor f dt)) =
      vecTensor f (vecTensor ψ dt) := by
  ext x
  simp only [permVec, vecTensor, splitIdx]
  have h1 : (fun i : Fin N₀ => x ((moveFlagToFrontEquiv N₀ k).symm (Fin.castAdd (1 + k) i))) =
      fun i : Fin N₀ => x (Fin.natAdd 1 (Fin.castAdd k i)) := by
    funext i
    congr 1; ext
    simp [moveFlagToFrontEquiv, i.isLt]
    omega
  have h2 : (fun i : Fin 1 => x ((moveFlagToFrontEquiv N₀ k).symm
      (Fin.natAdd N₀ (Fin.castAdd k i)))) =
      fun i : Fin 1 => x (Fin.castAdd (N₀ + k) i) := by
    funext i
    fin_cases i
    congr 1; ext
    simp [moveFlagToFrontEquiv]
  have h3 : (fun i : Fin k => x ((moveFlagToFrontEquiv N₀ k).symm
      (Fin.natAdd N₀ (Fin.natAdd 1 i)))) =
      fun i : Fin k => x (Fin.natAdd 1 (Fin.natAdd N₀ i)) := by
    funext i
    congr 1; ext
    simp only [moveFlagToFrontEquiv, Equiv.coe_fn_symm_mk, Fin.val_natAdd]
    have hlt : ¬ (N₀ + (1 + (i : ℕ)) < N₀) := by omega
    have hne : N₀ + (1 + (i : ℕ)) ≠ N₀ := by omega
    simp [hlt, hne]; omega
  -- Rewrite the LHS using the 3 coordinate identifications
  change ψ (fun i => x ((moveFlagToFrontEquiv N₀ k).symm (Fin.castAdd (1 + k) i))) *
      (f (fun i => x ((moveFlagToFrontEquiv N₀ k).symm (Fin.natAdd N₀ (Fin.castAdd k i)))) *
       dt (fun i => x ((moveFlagToFrontEquiv N₀ k).symm (Fin.natAdd N₀ (Fin.natAdd 1 i))))) =
      f (fun i => x (Fin.castAdd (N₀ + k) i)) *
      (ψ (fun i => x (Fin.natAdd 1 (Fin.castAdd k i))) *
       dt (fun i => x (Fin.natAdd 1 (Fin.natAdd N₀ i))))
  rw [h1, h2, h3]
  ring

set_option maxHeartbeats 800000 in
/-- For integer `α ≥ 2`, `m ≥ 1`, arbitrary `r ≥ 0`, every unit vector `wordCombo m r j z`
satisfies `h(z) ≤ W(z)`, strictly unless `z` is supported on a single word. -/
theorem integer_wordSpan_pauliNorm_le {α : ℕ} (hα : 2 ≤ α) {m r : ℕ} (hm : 1 ≤ m) :
    ∀ (j : ℕ) (z : (Fin j → Bool) → ℂ),
      qNormSq (wordCombo m r j z) = 1 →
      pauliNorm (α : ℝ) (wordCombo m r j z) ≤ wordWeightNorm (α : ℝ) m z ∧
      (¬ SupportedOnSingleWord z →
        pauliNorm (α : ℝ) (wordCombo m r j z) < wordWeightNorm (α : ℝ) m z) := by
  have hα_gt : (1 : ℝ) < (α : ℝ) := by exact_mod_cast (by omega : 1 < α)
  have hs_pos : 0 < sParam (α : ℝ) m := sParam_pos m
  intro j
  induction j with
  | zero =>
    intro z hz
    have hz_eq : ∀ b : Fin 0 → Bool, b = Fin.elim0 := fun b => funext fun i => Fin.elim0 i
    have hns_z : Complex.normSq (z Fin.elim0) = 1 := by
      rw [qNormSq_wordCombo, Fintype.sum_unique] at hz
      simpa [hz_eq _] using hz
    have hW1 : wordWeightNorm (α : ℝ) m z = 1 := by
      simp only [wordWeightNorm, wordWeight]
      rw [Fintype.sum_unique]
      simp only [Finset.filter_eq_empty_iff.mpr (fun i _ => Fin.elim0 i), Finset.card_empty,
        pow_zero, one_mul]
      rw [congrArg (fun b => Complex.normSq (z b)) (hz_eq _), hns_z]
    have hN1 : pauliNorm (α : ℝ) (wordCombo m r 0 z) = 1 := by
      have hwc : wordCombo m r 0 z = fun _ => z Fin.elim0 := by
        ext x; simp only [wordCombo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, wordVec, mul_one]
        rw [Fintype.sum_unique]; exact congrArg z (hz_eq _)
      unfold pauliNorm pauliPowerSum
      rw [hwc]
      have h0 : ∑ P : PauliString 0,
          ‖pauliBilinear P (fun _ => z Fin.elim0) (fun _ => z Fin.elim0)‖ ^ (2 * (α : ℝ)) = 1 := by
        rw [Fintype.sum_unique]
        have hb : pauliBilinear (default : PauliString 0)
            (fun _ => z Fin.elim0) (fun _ => z Fin.elim0) = star (z Fin.elim0) * z Fin.elim0 := by
          simp [pauliBilinear, pauliMat]
        rw [hb, complex_star_mul, Complex.norm_real,
          Real.norm_of_nonneg (Complex.normSq_nonneg _), hns_z, Real.one_rpow]
      change ((2 : ℝ)⁻¹ ^ 0 * ∑ P : PauliString 0,
        ‖pauliBilinear P (fun _ => z Fin.elim0) (fun _ => z Fin.elim0)‖ ^ (2 * (α : ℝ))) ^ _ = 1
      rw [h0, pow_zero, one_mul, Real.one_rpow]
    constructor
    · rw [hN1, hW1]
    · intro hns; exfalso; exact hns ⟨Fin.elim0, fun b hb => absurd (hz_eq b) hb⟩
  | succ j ih =>
    intro z hz
    let z0 : (Fin j → Bool) → ℂ := fun b => z (Fin.snoc (α := fun _ => Bool) b false)
    let z1 : (Fin j → Bool) → ℂ := fun b => z (Fin.snoc (α := fun _ => Bool) b true)
    let ψ0 := wordCombo m r j z0
    let ψ1 := wordCombo m r j z1
    set t : ℝ := qNormSq ψ0
    have ht_add : t + qNormSq ψ1 = 1 := by
      have hsplit := qNormSq_wordCombo m r (j + 1) z
      rw [hz] at hsplit
      rw [Fintype.sum_equiv (splitWordEquiv j) _
        (fun p : (Fin j → Bool) × Bool => Complex.normSq (z (Fin.snoc (α := fun _ => Bool) p.1 p.2)))
        (fun b => by
          have hb := (splitWordEquiv j).left_inv b
          dsimp only [splitWordEquiv]
          exact congrArg (fun c => Complex.normSq (z c)) hb.symm)] at hsplit
      rw [Fintype.sum_prod_type_right, Fintype.sum_bool] at hsplit
      dsimp only at hsplit
      have h0 := qNormSq_wordCombo m r j z0
      have h1 := qNormSq_wordCombo m r j z1
      linarith
    have ht0 : 0 ≤ t := qNormSq_nonneg ψ0
    have ht1 : t ≤ 1 := by linarith [qNormSq_nonneg ψ1]
    have hq1 : qNormSq ψ1 = 1 - t := by linarith
    -- Permute the flag qubit of the last block to the front
    let N₀ := blockSize m r * j
    let σ := moveFlagToFrontEquiv N₀ (m + r)
    have hperm_norm : pauliNorm (α : ℝ) (wordCombo m r (j + 1) z) =
        pauliNorm (α : ℝ) (permVec σ (wordCombo m r (j + 1) z)) :=
      (pauliNorm_perm (α : ℝ) σ _).symm
    have hperm_vec : permVec σ (wordCombo m r (j + 1) z) =
        vecTensor ket0 (vecTensor ψ0 (dataTagU m r)) +
        vecTensor ket1 (vecTensor ψ1 (dataTagV m r)) := by
      rw [wordCombo_succ]
      have hadd : ∀ u v : QubitVec (N₀ + blockSize m r),
          permVec σ (u + v) = permVec σ u + permVec σ v := fun u v => by ext x; rfl
      rw [hadd, blockU, blockV, permVec_moveFlag, permVec_moveFlag]
    -- Case split: t = 0, t = 1, or 0 < t < 1
    by_cases ht_eq0 : t = 0
    · have hψ0 : ψ0 = 0 := (qNormSq_eq_zero_iff ψ0).mp ht_eq0
      have hz0 : z0 = 0 := by
        have hsum : ∑ b : Fin j → Bool, Complex.normSq (z0 b) = 0 := by
          rw [← qNormSq_wordCombo m r j z0]; exact ht_eq0
        funext b
        exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Complex.normSq_nonneg _)).mp hsum b (Finset.mem_univ b))
      have hψ1_norm : qNormSq ψ1 = 1 := by linarith
      have hih := ih z1 hψ1_norm
      have hpn : pauliNorm (α : ℝ) (wordCombo m r (j + 1) z) =
          pauliNorm (α : ℝ) ψ1 * sParam (α : ℝ) m := by
        rw [wordCombo_succ]
        have hzero_t : vecTensor ψ0 (blockU m r) = 0 := by
          ext x; simp [vecTensor, hψ0]
        rw [hzero_t, zero_add, pauliNorm_vecTensor, pauliNorm_blockV hα_gt]
      have hW : wordWeightNorm (α : ℝ) m z = sParam (α : ℝ) m * wordWeightNorm (α : ℝ) m z1 := by
        rw [wordWeightNorm_succ, show wordWeightNorm (α : ℝ) m z0 = 0 from
          (wordWeightNorm_eq_zero_iff (α : ℝ) m z0).mpr hz0, zero_add]
      constructor
      · rw [hpn, hW, mul_comm]; exact mul_le_mul_of_nonneg_left hih.1 hs_pos.le
      · intro hns
        have hns1 : ¬ SupportedOnSingleWord z1 := by
          intro ⟨b₀, hb₀⟩; apply hns
          refine ⟨Fin.snoc (α := fun _ => Bool) b₀ true, fun c hc => ?_⟩
          by_cases hclast : c (Fin.last j) = true
          · have hpref : (fun i : Fin j => c i.castSucc) ≠ b₀ := by
              intro heq; apply hc; funext i
              refine Fin.lastCases (by simp [hclast]) (fun k => by simp [congrFun heq k]) i
            have hc_eq : Fin.snoc (α := fun _ => Bool) (fun i : Fin j => c i.castSucc) true = c := by
              funext i; refine Fin.lastCases (by simp [hclast]) (fun k => by simp) i
            have := hb₀ _ hpref; dsimp [z1] at this; rwa [hc_eq] at this
          · have hcf : c (Fin.last j) = false := Bool.eq_false_iff.mpr hclast
            have hc_eq : Fin.snoc (α := fun _ => Bool) (fun i : Fin j => c i.castSucc) false = c := by
              funext i; refine Fin.lastCases (by simp [hcf]) (fun k => by simp) i
            have := congrFun hz0 (fun i : Fin j => c i.castSucc); dsimp [z0] at this; rwa [hc_eq] at this
        rw [hpn, hW, mul_comm]; exact mul_lt_mul_of_pos_left (hih.2 hns1) hs_pos
    · by_cases ht_eq1 : t = 1
      · have hψ1 : ψ1 = 0 := (qNormSq_eq_zero_iff ψ1).mp (by linarith)
        have hz1 : z1 = 0 := by
          have hsum : ∑ b : Fin j → Bool, Complex.normSq (z1 b) = 0 := by
            rw [← qNormSq_wordCombo m r j z1]; linarith
          funext b
          exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
            Complex.normSq_nonneg _)).mp hsum b (Finset.mem_univ b))
        have hih := ih z0 ht_eq1
        have hpn : pauliNorm (α : ℝ) (wordCombo m r (j + 1) z) = pauliNorm (α : ℝ) ψ0 := by
          rw [wordCombo_succ]
          have hzero_t : vecTensor ψ1 (blockV m r) = 0 := by
            ext x; simp [vecTensor, hψ1]
          rw [hzero_t, add_zero, pauliNorm_vecTensor, pauliNorm_blockU hα_gt, mul_one]
        have hW : wordWeightNorm (α : ℝ) m z = wordWeightNorm (α : ℝ) m z0 := by
          rw [wordWeightNorm_succ, show wordWeightNorm (α : ℝ) m z1 = 0 from
            (wordWeightNorm_eq_zero_iff (α : ℝ) m z1).mpr hz1, mul_zero, add_zero]
        constructor
        · rw [hpn, hW]; exact hih.1
        · intro hns
          have hns0 : ¬ SupportedOnSingleWord z0 := by
            intro ⟨b₀, hb₀⟩; apply hns
            refine ⟨Fin.snoc (α := fun _ => Bool) b₀ false, fun c hc => ?_⟩
            by_cases hclast : c (Fin.last j) = false
            · have hpref : (fun i : Fin j => c i.castSucc) ≠ b₀ := by
                intro heq; apply hc; funext i
                refine Fin.lastCases (by simp [hclast]) (fun k => by simp [congrFun heq k]) i
              have hc_eq : Fin.snoc (α := fun _ => Bool) (fun i : Fin j => c i.castSucc) false = c := by
                funext i; refine Fin.lastCases (by simp [hclast]) (fun k => by simp) i
              have := hb₀ _ hpref; dsimp [z0] at this; rwa [hc_eq] at this
            · have hct : c (Fin.last j) = true := by cases h : c (Fin.last j) <;> simp_all
              have hc_eq : Fin.snoc (α := fun _ => Bool) (fun i : Fin j => c i.castSucc) true = c := by
                funext i; refine Fin.lastCases (by simp [hct]) (fun k => by simp) i
              have := congrFun hz1 (fun i : Fin j => c i.castSucc); dsimp [z1] at this; rwa [hc_eq] at this
          rw [hpn, hW]; exact hih.2 hns0
      · -- 0 < t < 1: STRICT inequality via measurement_pauliNorm_lt!
        have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_eq0)
        have h1t_pos : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne ht1 ht_eq1)
        let c0 : ℂ := ((Real.sqrt t)⁻¹ : ℝ)
        let c1 : ℂ := ((Real.sqrt (1 - t))⁻¹ : ℝ)
        let uVec : QubitVec (N₀ + (m + r)) := vecTensor (c0 • ψ0) (dataTagU m r)
        let vVec : QubitVec (N₀ + (m + r)) := vecTensor (c1 • ψ1) (dataTagV m r)
        have hqNormSq_smul : ∀ (a : ℝ) (v : QubitVec N₀), qNormSq ((a : ℂ) • v) = a ^ 2 * qNormSq v := by
          intro a v
          simp only [qNormSq, Pi.smul_apply, smul_eq_mul, map_mul, Complex.normSq_ofReal, ← sq,
            ← Finset.mul_sum]
        have hu_norm : qNormSq uVec = 1 := by
          rw [qNormSq_vecTensor, dataTagU_normSq, mul_one, hqNormSq_smul, inv_pow,
            Real.sq_sqrt ht_pos.le, inv_mul_cancel₀ ht_pos.ne']
        have hv_norm : qNormSq vVec = 1 := by
          rw [qNormSq_vecTensor, dataTagV_normSq, mul_one, hqNormSq_smul, inv_pow,
            Real.sq_sqrt h1t_pos.le, hq1, inv_mul_cancel₀ h1t_pos.ne']
        let u : PureState (N₀ + (m + r)) := ⟨uVec, hu_norm⟩
        let v : PureState (N₀ + (m + r)) := ⟨vVec, hv_norm⟩
        have hcomb : permVec σ (wordCombo m r (j + 1) z) =
            fun x => (Real.sqrt t : ℂ) * vecTensor ket0 u.vec x +
              (Real.sqrt (1 - t) : ℂ) * vecTensor ket1 v.vec x := by
          rw [hperm_vec]
          ext x
          simp only [Pi.add_apply, u, uVec, v, vVec, vecTensor, Pi.smul_apply, smul_eq_mul,
            c0, c1, Complex.ofReal_inv]
          have hmul0 : (Real.sqrt t : ℂ) * ((Real.sqrt t)⁻¹ : ℂ) = 1 := by
            norm_cast; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr ht_pos).ne'
          have hmul1 : (Real.sqrt (1 - t) : ℂ) * ((Real.sqrt (1 - t))⁻¹ : ℂ) = 1 := by
            norm_cast; exact mul_inv_cancel₀ (Real.sqrt_pos.mpr h1t_pos).ne'
          have hEq0 : ket0 (splitIdx x).1 * (ψ0 (splitIdx (splitIdx x).2).1 * dataTagU m r (splitIdx (splitIdx x).2).2) =
              (Real.sqrt t : ℂ) * (ket0 (splitIdx x).1 *
                (((Real.sqrt t)⁻¹ : ℂ) * ψ0 (splitIdx (splitIdx x).2).1 * dataTagU m r (splitIdx (splitIdx x).2).2)) := by
            calc ket0 (splitIdx x).1 * (ψ0 (splitIdx (splitIdx x).2).1 * dataTagU m r (splitIdx (splitIdx x).2).2)
                = ((Real.sqrt t : ℂ) * ((Real.sqrt t)⁻¹ : ℂ)) *
                    (ket0 (splitIdx x).1 * (ψ0 (splitIdx (splitIdx x).2).1 * dataTagU m r (splitIdx (splitIdx x).2).2)) := by
                  rw [hmul0, one_mul]
              _ = _ := by ring
          have hEq1 : ket1 (splitIdx x).1 * (ψ1 (splitIdx (splitIdx x).2).1 * dataTagV m r (splitIdx (splitIdx x).2).2) =
              (Real.sqrt (1 - t) : ℂ) * (ket1 (splitIdx x).1 *
                (((Real.sqrt (1 - t))⁻¹ : ℂ) * ψ1 (splitIdx (splitIdx x).2).1 * dataTagV m r (splitIdx (splitIdx x).2).2)) := by
            calc ket1 (splitIdx x).1 * (ψ1 (splitIdx (splitIdx x).2).1 * dataTagV m r (splitIdx (splitIdx x).2).2)
                = ((Real.sqrt (1 - t) : ℂ) * ((Real.sqrt (1 - t))⁻¹ : ℂ)) *
                    (ket1 (splitIdx x).1 * (ψ1 (splitIdx (splitIdx x).2).1 * dataTagV m r (splitIdx (splitIdx x).2).2)) := by
                  rw [hmul1, one_mul]
              _ = _ := by ring
          rw [hEq0, hEq1]
        -- Witness Q = I^{⊗ N₀} ⊗ (Z ⊗ I^{⊗ (m-1+r)})
        let Q_dt : PauliString (m + r) := fun k => if (k : ℕ) = 0 then .Z else .I
        let Q_full : PauliString (N₀ + (m + r)) := joinIdx (pauliId N₀) Q_dt
        have hQu : 0 < ‖pauliBilinear Q_full u.vec u.vec‖ := by
          have hQu1 : ‖pauliBilinear Q_full u.vec u.vec‖ = 1 := by
            dsimp [u, uVec, Q_full]
            rw [pauliBilinear_vecTensor_joinIdx, pauliBilinear_id, qInner_self, hqNormSq_smul,
              inv_pow, Real.sq_sqrt ht_pos.le, inv_mul_cancel₀ ht_pos.ne']
            simp only [Complex.ofReal_one, one_mul, dataTagU, pauliBilinear_vecTensor,
              pauliBilinear_vecPow, norm_mul, norm_prod]
            have h1 : ∀ i : Fin m, ‖pauliBilinear (fun _ => (splitIdx Q_dt).1 i) ket0 ket0‖ = 1 := by
              intro i
              by_cases hi : (i : ℕ) = 0
              · have : (splitIdx Q_dt).1 i = .Z := by simp [splitIdx, Q_dt, hi]
                rw [this, pauliBilinear_ket0_ket0]; simp
              · have : (splitIdx Q_dt).1 i = .I := by simp [splitIdx, Q_dt, hi]
                rw [this, pauliBilinear_ket0_ket0]; simp
            have h2 : ∀ i : Fin r, ‖pauliBilinear (fun _ => (splitIdx Q_dt).2 i) ket0 ket0‖ = 1 := by
              intro i
              have : (splitIdx Q_dt).2 i = .I := by
                simp only [splitIdx, Q_dt, Fin.val_natAdd]
                rw [ite_eq_right_iff.mpr (fun h => by omega)]
              rw [this, pauliBilinear_ket0_ket0]; simp
            simp [h1, h2]
          rw [hQu1]; norm_num
        have hQv : ‖pauliBilinear Q_full v.vec v.vec‖ = 0 := by
          dsimp [v, vVec, Q_full]
          rw [pauliBilinear_vecTensor_joinIdx, dataTagV, pauliBilinear_vecTensor,
            pauliBilinear_vecPow]
          have hzero : ∏ i : Fin m, pauliBilinear (fun _ => (splitIdx Q_dt).1 i) ketT ketT = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin m)) ?_
            have : (splitIdx Q_dt).1 ⟨0, by omega⟩ = .Z := by simp [splitIdx, Q_dt]
            rw [this, pauliBilinear_ketT_ketT]
          rw [hzero, zero_mul, mul_zero, norm_zero]
        have hstrict := measurement_pauliNorm_lt hα ht_pos (by linarith) u v Q_full hQu hQv
        dsimp only at hstrict
        rw [← hcomb, ← hperm_norm] at hstrict
        -- Relate pauliNorm u and pauliNorm v to IH on normalized z0, z1
        have pauliNorm_dataTagU_aux : pauliNorm (α : ℝ) (dataTagU m r) = 1 := by
          unfold pauliNorm; rw [pauliPowerSum_dataTagU hα_gt, Real.one_rpow]
        have hu_pn : pauliNorm (α : ℝ) u.vec = pauliNorm (α : ℝ) (wordCombo m r j (c0 • z0)) := by
          dsimp [u, uVec]
          rw [← wordCombo_smul, pauliNorm_vecTensor, pauliNorm_dataTagU_aux, mul_one]
        have pauliNorm_dataTagV_aux : pauliNorm (α : ℝ) (dataTagV m r) = sParam (α : ℝ) m := by
          unfold pauliNorm sParam; rw [pauliPowerSum_dataTagV hα_gt, one_div]
        have hv_pn : pauliNorm (α : ℝ) v.vec =
            pauliNorm (α : ℝ) (wordCombo m r j (c1 • z1)) * sParam (α : ℝ) m := by
          dsimp [v, vVec]
          rw [← wordCombo_smul, pauliNorm_vecTensor, pauliNorm_dataTagV_aux]
        have hz0_norm : qNormSq (wordCombo m r j (c0 • z0)) = 1 := by
          rw [wordCombo_smul, hqNormSq_smul, inv_pow, Real.sq_sqrt ht_pos.le,
            inv_mul_cancel₀ ht_pos.ne']
        have hz1_norm : qNormSq (wordCombo m r j (c1 • z1)) = 1 := by
          rw [wordCombo_smul, hqNormSq_smul, inv_pow, Real.sq_sqrt h1t_pos.le, hq1,
            inv_mul_cancel₀ h1t_pos.ne']
        have hih0 := (ih (c0 • z0) hz0_norm).1
        have hih1 := (ih (c1 • z1) hz1_norm).1
        have hW0 : t * wordWeightNorm (α : ℝ) m (c0 • z0) = wordWeightNorm (α : ℝ) m z0 := by
          rw [wordWeightNorm_smul, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt ht_pos.le,
            ← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul]
        have hW1 : (1 - t) * (wordWeightNorm (α : ℝ) m (c1 • z1) * sParam (α : ℝ) m) =
            sParam (α : ℝ) m * wordWeightNorm (α : ℝ) m z1 := by
          rw [wordWeightNorm_smul, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt h1t_pos.le]
          have : (1 - t) * (1 - t)⁻¹ = 1 := mul_inv_cancel₀ h1t_pos.ne'
          calc (1 - t) * ((1 - t)⁻¹ * wordWeightNorm (α : ℝ) m z1 * sParam (α : ℝ) m)
              = ((1 - t) * (1 - t)⁻¹) * (sParam (α : ℝ) m * wordWeightNorm (α : ℝ) m z1) := by ring
            _ = _ := by rw [this, one_mul]
        have hlt_all : pauliNorm (α : ℝ) (wordCombo m r (j + 1) z) < wordWeightNorm (α : ℝ) m z := by
          calc pauliNorm (α : ℝ) (wordCombo m r (j + 1) z)
              < t * pauliNorm (α : ℝ) u.vec + (1 - t) * pauliNorm (α : ℝ) v.vec := hstrict
            _ ≤ t * wordWeightNorm (α : ℝ) m (c0 • z0) +
                (1 - t) * (wordWeightNorm (α : ℝ) m (c1 • z1) * sParam (α : ℝ) m) := by
                rw [hu_pn, hv_pn]
                exact add_le_add (mul_le_mul_of_nonneg_left hih0 ht_pos.le)
                  (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hih1 hs_pos.le) h1t_pos.le)
            _ = wordWeightNorm (α : ℝ) m z := by rw [hW0, hW1, ← wordWeightNorm_succ]
        exact ⟨hlt_all.le, fun _ => hlt_all⟩

/-! ### Theorem 2 (`thm:rate`): Exact rates and strict subadditivity gap -/

/-- Unified word-span hypothesis covering both regimes of Theorem 2:
either `η(α, m, r) < 1` (Lemma 1), or `α` is an integer `≥ 2` (with arbitrary `m ≥ 1, r ≥ 0`). -/
def Theorem2Regime (α : ℝ) (m r : ℕ) : Prop :=
  etaParam α m r < 1 ∨ ∃ k : ℕ, 2 ≤ k ∧ α = (k : ℝ)

lemma wordSpan_pauliNorm_bound {α : ℝ} (hα : 1 < α) {m r : ℕ} (hm : 1 ≤ m)
    (hreg : Theorem2Regime α m r) (j : ℕ) (z : (Fin j → Bool) → ℂ)
    (hz : qNormSq (wordCombo m r j z) = 1) :
    pauliNorm α (wordCombo m r j z) ≤ wordWeightNorm α m z ∧
    (¬ SupportedOnSingleWord z → pauliNorm α (wordCombo m r j z) < wordWeightNorm α m z) := by
  rcases hreg with heta | ⟨k, hk, rfl⟩
  · have hp_pos : (0 : ℝ) < 2 * α := by linarith
    have hz_ne : z ≠ 0 := by
      intro h; subst h; simp [wordCombo, qNormSq] at hz
    have hW_pos : 0 < wordWeightNorm α m z := wordWeightNorm_pos_of_ne_zero α m hz_ne
    constructor
    · have h1 := lemma1_weighted_pauli hα heta j z z
      have hpow : (pauliNorm α (wordCombo m r j z)) ^ (2 * α) ≤ (wordWeightNorm α m z) ^ (2 * α) := by
        rw [pauliNorm_rpow_p (by linarith)]
        calc pauliPowerSum α (wordCombo m r j z)
            ≤ (wordWeightNorm α m z * wordWeightNorm α m z) ^ α := h1
          _ = ((wordWeightNorm α m z) ^ (2 : ℕ)) ^ α := by rw [sq]
          _ = (wordWeightNorm α m z) ^ (2 * α) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hW_pos.le]; norm_cast
      exact le_of_rpow_le_aux hp_pos (pauliNorm_nonneg α _) hW_pos.le hpow
    · intro hns
      have h1 := lemma1_weighted_pauli_strict hα heta j hz_ne hns
      have hpow : (pauliNorm α (wordCombo m r j z)) ^ (2 * α) < (wordWeightNorm α m z) ^ (2 * α) := by
        rwa [pauliNorm_rpow_p (by linarith)]
      have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (pauliNorm_nonneg α _) _) hpow
        (by positivity : 0 < 1 / (2 * α))
      rwa [← Real.rpow_mul (pauliNorm_nonneg α _), ← Real.rpow_mul hW_pos.le,
        mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at hlt
  · exact integer_wordSpan_pauliNorm_le hk hm j z hz

lemma pauliNorm_smul_unit (α : ℝ) {n : ℕ} {c : ℂ} (hc : Complex.normSq c = 1) (ψ : QubitVec n) :
    pauliNorm α (c • ψ) = pauliNorm α ψ := by
  have hps : pauliPowerSum α (c • ψ) = pauliPowerSum α ψ := by
    unfold pauliPowerSum
    refine congrArg ((2 : ℝ)⁻¹ ^ n * ·) (Finset.sum_congr rfl fun P _ => ?_)
    rw [pauliBilinear_smul_left, pauliBilinear_smul_right, norm_mul, norm_mul,
      Complex.star_def, Complex.norm_conj, ← mul_assoc, ← sq, Complex.sq_norm, hc, one_mul]
  unfold pauliNorm; rw [hps]

set_option maxHeartbeats 800000 in
/-- **Theorem 2** (`thm:rate`):
Under `η < 1` (Lemma 1) or integer `α ≥ 2` with arbitrary `m ≥ 1, r ≥ 0`, for every `0 < q < 1`
and every `j ≥ 1`:
1. `G(ρ_r^{⊗ j}) = (1 - q + q s)^j`,
2. `G_p(ρ_r^{⊗ j}) = (1 - q + q s^p)^j`,
3. `L^∞(ρ_r) = -log₂(1 - q + q s^p) / (α - 1)`,
4. `C^∞(ρ_r) = -K log₂(1 - q + q s)`,
5. `C^∞(ρ_r) < C(ρ_r^{⊗ j}) / j`,
6. `L^∞(ρ_r) < C^∞(ρ_r)`. -/
theorem theorem2_rates_and_gap {α : ℝ} (hα : 1 < α) {m r : ℕ} (hm : 1 ≤ m)
    (hreg : Theorem2Regime α m r) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    let ρ := rhoFlag q hq0.le hq1.le m r
    let s := sParam α m
    (∀ j : ℕ, 1 ≤ j → roofG α (dmPow ρ j) = (1 - q + q * s) ^ j) ∧
    (∀ j : ℕ, 1 ≤ j → roofGp α (dmPow ρ j) = (1 - q + q * s ^ (2 * α)) ^ j) ∧
    regL α ρ = -Real.logb 2 (1 - q + q * s ^ (2 * α)) / (α - 1) ∧
    regC α ρ = -stabK α * Real.logb 2 (1 - q + q * s) ∧
    (∀ j : ℕ, 1 ≤ j → regC α ρ < roofC α (dmPow ρ j) / (j : ℝ)) ∧
    regL α ρ < regC α ρ := by
  intro ρ s
  have hp_gt2 : 2 < 2 * α := by linarith
  have hs_pos : 0 < s := sParam_pos m
  have hs_lt1 : s < 1 := sParam_lt_one hα hm
  have hbase_pos : 0 < 1 - q + q * s := by nlinarith
  have hbase_p_pos : 0 < 1 - q + q * s ^ (2 * α) := by
    have : 0 < s ^ (2 * α) := Real.rpow_pos_of_pos hs_pos _
    nlinarith
  -- Part 1: G(ρ^{⊗ j}) = (1 - q + q s)^j
  have hG : ∀ j : ℕ, 1 ≤ j → roofG α (dmPow ρ j) = (1 - q + q * s) ^ j := by
    intro j _
    apply le_antisymm
    · refine csSup_le (roofGSet_nonempty α _) ?_
      rintro _ ⟨E, rfl⟩
      have hterm : ∀ i : Fin E.card,
          E.prob i * pauliNorm α (E.state i).vec ≤
          E.prob i * wordWeightNorm α m (fun b => qInner (wordVec m r j b) (E.state i).vec) := by
        intro i
        by_cases hi : E.prob i = 0
        · simp [hi]
        · have hipos : 0 < E.prob i := lt_of_le_of_ne (E.prob_nonneg i) (Ne.symm hi)
          have hspan := ensemble_in_wordSpan hq0.le hq1.le m r j E i hipos
          have hnorm1 : qNormSq (wordCombo m r j (fun b => qInner (wordVec m r j b) (E.state i).vec)) = 1 := by
            rw [← hspan]; exact (E.state i).normSq_eq_one
          have hbd := (wordSpan_pauliNorm_bound hα hm hreg j _ hnorm1).1
          rw [← hspan] at hbd
          exact mul_le_mul_of_nonneg_left hbd hipos.le
      calc ∑ i : Fin E.card, E.prob i * pauliNorm α (E.state i).vec
          ≤ ∑ i : Fin E.card, E.prob i *
              wordWeightNorm α m (fun b => qInner (wordVec m r j b) (E.state i).vec) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ∑ b : Fin j → Bool, s ^ (wordWeight b) *
              (∑ i : Fin E.card, E.prob i *
                Complex.normSq (qInner (wordVec m r j b) (E.state i).vec)) := by
            simp only [wordWeightNorm, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun i _ => by dsimp [s]; ring
        _ = ∑ b : Fin j → Bool, wordProb q b * s ^ (wordWeight b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [ensemble_word_marginal hq0.le hq1.le m r j E b]; ring
        _ = (1 - q + q * s) ^ j := sum_wordProb_mul_pow q s j
    · refine le_csSup (roofGSet_bddAbove hα _) ⟨wordEnsemble hq0.le hq1.le m r j, ?_⟩
      let e : Fin (Fintype.card (Fin j → Bool)) ≃ (Fin j → Bool) := (Fintype.equivFin _).symm
      symm
      change ∑ i : Fin (Fintype.card (Fin j → Bool)),
        wordProb q (e i) * pauliNorm α (wordVec m r j (e i)) = _
      rw [Fintype.sum_equiv e _ (fun b => wordProb q b * pauliNorm α (wordVec m r j b)) (fun _ => rfl)]
      simp_rw [pauliNorm_wordVec hα m r j]
      exact sum_wordProb_mul_pow q s j
  -- Part 2: G_p(ρ^{⊗ j}) = (1 - q + q s^p)^j
  have hGp : ∀ j : ℕ, 1 ≤ j → roofGp α (dmPow ρ j) = (1 - q + q * s ^ (2 * α)) ^ j := by
    intro j _
    apply le_antisymm
    · refine csSup_le (roofGpSet_nonempty α _) ?_
      rintro _ ⟨E, rfl⟩
      have hterm : ∀ i : Fin E.card,
          E.prob i * pauliPowerSum α (E.state i).vec ≤
          E.prob i * ∑ b : Fin j → Bool,
            (s ^ (2 * α)) ^ (wordWeight b) *
              Complex.normSq (qInner (wordVec m r j b) (E.state i).vec) := by
        intro i
        by_cases hi : E.prob i = 0
        · simp [hi]
        · have hipos : 0 < E.prob i := lt_of_le_of_ne (E.prob_nonneg i) (Ne.symm hi)
          have hspan := ensemble_in_wordSpan hq0.le hq1.le m r j E i hipos
          let z : (Fin j → Bool) → ℂ := fun b => qInner (wordVec m r j b) (E.state i).vec
          have hnorm1 : qNormSq (wordCombo m r j z) = 1 := by
            rw [← hspan]; exact (E.state i).normSq_eq_one
          have hbd := (wordSpan_pauliNorm_bound hα hm hreg j z hnorm1).1
          rw [← hspan] at hbd
          have hpow_le : pauliPowerSum α (E.state i).vec ≤ (wordWeightNorm α m z) ^ (2 * α) := by
            rw [← pauliNorm_rpow_p (by linarith)]
            exact Real.rpow_le_rpow (pauliNorm_nonneg α _) hbd (by linarith)
          -- Convexity of t ↦ t^{2α}: W(z)^{2α} ≤ ∑ b, |z_b|^2 * (s^{|b|})^{2α}
          have hsum_z : ∑ b : Fin j → Bool, Complex.normSq (z b) = 1 := by
            rw [← qNormSq_wordCombo m r j z]; exact hnorm1
          have hconv := (convexOn_rpow (by linarith : (1 : ℝ) ≤ 2 * α)).map_sum_le
            (t := Finset.univ) (w := fun b => Complex.normSq (z b))
            (p := fun b => s ^ (wordWeight b))
            (fun _ _ => Complex.normSq_nonneg _) hsum_z
            (fun _ _ => pow_nonneg hs_pos.le _)
          have hW_conv : (wordWeightNorm α m z) ^ (2 * α) ≤
              ∑ b : Fin j → Bool, (s ^ (2 * α)) ^ (wordWeight b) * Complex.normSq (z b) := by
            have hlhs : ∑ b : Fin j → Bool, Complex.normSq (z b) • s ^ (wordWeight b) =
                wordWeightNorm α m z := by
              unfold wordWeightNorm
              refine Finset.sum_congr rfl fun b _ => by simp only [smul_eq_mul, s]; ring
            have hrhs : ∑ b : Fin j → Bool, Complex.normSq (z b) • (s ^ (wordWeight b)) ^ (2 * α) =
                ∑ b : Fin j → Bool, (s ^ (2 * α)) ^ (wordWeight b) * Complex.normSq (z b) := by
              refine Finset.sum_congr rfl fun b _ => ?_
              simp only [smul_eq_mul]
              rw [← Real.rpow_natCast s, ← Real.rpow_mul hs_pos.le, mul_comm (wordWeight b : ℝ),
                Real.rpow_mul hs_pos.le, Real.rpow_natCast, mul_comm]
            rw [hlhs, hrhs] at hconv
            exact hconv
          exact mul_le_mul_of_nonneg_left (hpow_le.trans hW_conv) hipos.le
      calc ∑ i : Fin E.card, E.prob i * pauliPowerSum α (E.state i).vec
          ≤ ∑ i : Fin E.card, E.prob i * ∑ b : Fin j → Bool,
              (s ^ (2 * α)) ^ (wordWeight b) *
                Complex.normSq (qInner (wordVec m r j b) (E.state i).vec) :=
            Finset.sum_le_sum fun i _ => hterm i
        _ = ∑ b : Fin j → Bool, (s ^ (2 * α)) ^ (wordWeight b) *
              (∑ i : Fin E.card, E.prob i *
                Complex.normSq (qInner (wordVec m r j b) (E.state i).vec)) := by
            simp only [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ b : Fin j → Bool, wordProb q b * (s ^ (2 * α)) ^ (wordWeight b) := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [ensemble_word_marginal hq0.le hq1.le m r j E b]; ring
        _ = (1 - q + q * s ^ (2 * α)) ^ j := sum_wordProb_mul_pow q (s ^ (2 * α)) j
    · refine le_csSup (roofGpSet_bddAbove hα _) ⟨wordEnsemble hq0.le hq1.le m r j, ?_⟩
      let e : Fin (Fintype.card (Fin j → Bool)) ≃ (Fin j → Bool) := (Fintype.equivFin _).symm
      symm
      change ∑ i : Fin (Fintype.card (Fin j → Bool)),
        wordProb q (e i) * pauliPowerSum α (wordVec m r j (e i)) = _
      rw [Fintype.sum_equiv e _ (fun b => wordProb q b * pauliPowerSum α (wordVec m r j b)) (fun _ => rfl)]
      have hps : ∀ b : Fin j → Bool,
          pauliPowerSum α (wordVec m r j b) = (s ^ (2 * α)) ^ (wordWeight b) := by
        intro b
        rw [← pauliNorm_rpow_p (by linarith), pauliNorm_wordVec hα m r j b,
          ← Real.rpow_natCast s, ← Real.rpow_mul hs_pos.le, mul_comm (wordWeight b : ℝ),
          Real.rpow_mul hs_pos.le, Real.rpow_natCast]
      simp_rw [hps]
      exact sum_wordProb_mul_pow q (s ^ (2 * α)) j
  -- Part 3: L^∞(ρ) = -log₂(1 - q + q s^p) / (α - 1)
  have hregL : regL α ρ = -Real.logb 2 (1 - q + q * s ^ (2 * α)) / (α - 1) := by
    have hlim := tendsto_regL hα ρ
    have hconst : ∀ᶠ j : ℕ in atTop,
        roofL α (dmPow ρ j) / (j : ℝ) = -Real.logb 2 (1 - q + q * s ^ (2 * α)) / (α - 1) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with j hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
      unfold roofL
      rw [hGp j hj, Real.logb_pow]
      field_simp
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm))
  -- Part 4: C^∞(ρ) = B^∞(ρ) = -K log₂(1 - q + q s)
  have hregB : regB α ρ = -stabK α * Real.logb 2 (1 - q + q * s) := by
    have hlim := tendsto_regB hα ρ
    have hconst : ∀ᶠ j : ℕ in atTop,
        roofB α (dmPow ρ j) / (j : ℝ) = -stabK α * Real.logb 2 (1 - q + q * s) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with j hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
      unfold roofB
      rw [hG j hj, Real.logb_pow]
      field_simp
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (hconst.mono fun _ h => h.symm))
  have hregC : regC α ρ = -stabK α * Real.logb 2 (1 - q + q * s) := by
    rw [regC_eq_regB hα ρ, hregB]
  -- Part 5: C^∞(ρ) < C(ρ^{⊗ j}) / j for every j ≥ 1
  have hstrict_C : ∀ j : ℕ, 1 ≤ j → regC α ρ < roofC α (dmPow ρ j) / (j : ℝ) := by
    intro j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    have hK_pos : 0 < stabK α := stabK_pos hα
    obtain ⟨E, hE_att⟩ := roofC_attained hα (dmPow ρ j)
    rw [hregC, ← hE_att, lt_div_iff₀ hj_pos]
    -- Need: j * (-K log₂(1 - q + q s)) < ∑ i, E.prob i * (-K log₂(h(ψ_i)))
    -- Equivalently: ∑ i, E.prob i * log₂(h(ψ_i)) < log₂((1 - q + q s)^j)
    have hlog_lt : ∑ i : Fin E.card, E.prob i * Real.logb 2 (pauliNorm α (E.state i).vec) <
        Real.logb 2 ((1 - q + q * s) ^ j) := by
      -- First compare ∑ p_i log₂(h_i) ≤ log₂(∑ p_i h_i) ≤ log₂((1 - q + q s)^j)
      have havg_le : ∑ i : Fin E.card, E.prob i * pauliNorm α (E.state i).vec ≤
          (1 - q + q * s) ^ j := by
        rw [← hG j hj]
        exact le_csSup (roofGSet_bddAbove hα _) ⟨E, rfl⟩
      have havg_pos : 0 < ∑ i : Fin E.card, E.prob i * pauliNorm α (E.state i).vec := by
        have hpos_i : ∃ i : Fin E.card, 0 < E.prob i := by
          by_contra hall
          push Not at hall
          have h0 : ∑ i : Fin E.card, E.prob i = 0 :=
            Finset.sum_eq_zero fun i _ => le_antisymm (hall i) (E.prob_nonneg i)
          linarith [E.sum_prob]
        rcases hpos_i with ⟨i₀, hi₀⟩
        exact lt_of_lt_of_le (mul_pos hi₀ (pauliNorm_pos (α := α) (E.state i₀)))
          (Finset.single_le_sum (f := fun i => E.prob i * pauliNorm α (E.state i).vec)
            (fun i _ => mul_nonneg (E.prob_nonneg i) (pauliNorm_nonneg α _)) (Finset.mem_univ i₀))
      -- Case 1: some component with positive weight is NOT a single word -> havg < (1-q+qs)^j
      by_cases hnotword : ∃ i : Fin E.card, 0 < E.prob i ∧
          ¬ SupportedOnSingleWord (fun b => qInner (wordVec m r j b) (E.state i).vec)
      · rcases hnotword with ⟨i₀, hi₀, hns₀⟩
        have hterm_le : ∀ i : Fin E.card,
            E.prob i * pauliNorm α (E.state i).vec ≤
            E.prob i * wordWeightNorm α m (fun b => qInner (wordVec m r j b) (E.state i).vec) := by
          intro i
          by_cases hi : E.prob i = 0
          · simp [hi]
          · have hipos : 0 < E.prob i := lt_of_le_of_ne (E.prob_nonneg i) (Ne.symm hi)
            have hspan := ensemble_in_wordSpan hq0.le hq1.le m r j E i hipos
            have hnorm1 : qNormSq (wordCombo m r j (fun b => qInner (wordVec m r j b) (E.state i).vec)) = 1 := by
              rw [← hspan]; exact (E.state i).normSq_eq_one
            have hbd := (wordSpan_pauliNorm_bound hα hm hreg j _ hnorm1).1
            rw [← hspan] at hbd
            exact mul_le_mul_of_nonneg_left hbd hipos.le
        have hterm_lt : E.prob i₀ * pauliNorm α (E.state i₀).vec <
            E.prob i₀ * wordWeightNorm α m (fun b => qInner (wordVec m r j b) (E.state i₀).vec) := by
          have hspan := ensemble_in_wordSpan hq0.le hq1.le m r j E i₀ hi₀
          have hnorm1 : qNormSq (wordCombo m r j (fun b => qInner (wordVec m r j b) (E.state i₀).vec)) = 1 := by
            rw [← hspan]; exact (E.state i₀).normSq_eq_one
          have hbd := (wordSpan_pauliNorm_bound hα hm hreg j _ hnorm1).2 hns₀
          rw [← hspan] at hbd
          exact mul_lt_mul_of_pos_left hbd hi₀
        have havg_lt : ∑ i : Fin E.card, E.prob i * pauliNorm α (E.state i).vec <
            (1 - q + q * s) ^ j := by
          calc ∑ i : Fin E.card, E.prob i * pauliNorm α (E.state i).vec
              < ∑ i : Fin E.card, E.prob i *
                  wordWeightNorm α m (fun b => qInner (wordVec m r j b) (E.state i).vec) :=
                Finset.sum_lt_sum (fun i _ => hterm_le i) ⟨i₀, Finset.mem_univ i₀, hterm_lt⟩
            _ = (1 - q + q * s) ^ j := by
                simp only [wordWeightNorm, Finset.mul_sum]
                rw [Finset.sum_comm]
                calc ∑ b : Fin j → Bool, ∑ i : Fin E.card,
                      E.prob i * (s ^ wordWeight b *
                        Complex.normSq (qInner (wordVec m r j b) (E.state i).vec))
                    = ∑ b : Fin j → Bool, s ^ wordWeight b *
                        (∑ i : Fin E.card, E.prob i *
                          Complex.normSq (qInner (wordVec m r j b) (E.state i).vec)) := by
                      refine Finset.sum_congr rfl fun b _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
                  _ = ∑ b : Fin j → Bool, wordProb q b * s ^ wordWeight b := by
                      refine Finset.sum_congr rfl fun b _ => ?_
                      rw [ensemble_word_marginal hq0.le hq1.le m r j E b]; ring
                  _ = (1 - q + q * s) ^ j := sum_wordProb_mul_pow q s j
        have hjensen : ∑ i : Fin E.card, E.prob i * Real.logb 2 (pauliNorm α (E.state i).vec) ≤
            Real.logb 2 (∑ i : Fin E.card, E.prob i * pauliNorm α (E.state i).vec) := by
          have hln : ∑ i : Fin E.card, E.prob i * Real.log (pauliNorm α (E.state i).vec) ≤
              Real.log (∑ i : Fin E.card, E.prob i * pauliNorm α (E.state i).vec) := by
            set μ : ℝ := ∑ i : Fin E.card, E.prob i * pauliNorm α (E.state i).vec
            have hsum_le : ∑ i : Fin E.card, E.prob i * Real.log (pauliNorm α (E.state i).vec / μ) ≤
                ∑ i : Fin E.card, E.prob i * (pauliNorm α (E.state i).vec / μ - 1) :=
              Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                (Real.log_le_sub_one_of_pos (div_pos (pauliNorm_pos (α := α) (E.state i)) havg_pos))
                (E.prob_nonneg i)
            have hrhs0 : ∑ i : Fin E.card, E.prob i * (pauliNorm α (E.state i).vec / μ - 1) = 0 := by
              simp_rw [mul_sub, mul_one, ← mul_div_assoc]
              rw [Finset.sum_sub_distrib, ← Finset.sum_div, E.sum_prob, div_self havg_pos.ne', sub_self]
            have hlhs : ∑ i : Fin E.card, E.prob i * Real.log (pauliNorm α (E.state i).vec / μ) =
                (∑ i : Fin E.card, E.prob i * Real.log (pauliNorm α (E.state i).vec)) - Real.log μ := by
              have hlog_div : ∀ i : Fin E.card,
                  E.prob i * Real.log (pauliNorm α (E.state i).vec / μ) =
                  E.prob i * Real.log (pauliNorm α (E.state i).vec) - E.prob i * Real.log μ := by
                intro i
                rw [Real.log_div (pauliNorm_pos (α := α) (E.state i)).ne' havg_pos.ne', mul_sub]
              simp_rw [hlog_div]
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul, E.sum_prob, one_mul]
            linarith
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          unfold Real.logb
          simp_rw [← mul_div_assoc]
          rw [← Finset.sum_div]
          exact div_le_div_of_nonneg_right hln hlog2.le
        exact lt_of_le_of_lt hjensen (Real.logb_lt_logb (by norm_num) havg_pos havg_lt)
      · -- Case 2: every component with positive weight is supported on a single word!
        -- Then h takes both 1 and s^j < 1 on the support of E, so Jensen is STRICT!
        push Not at hnotword
        have hword_val : ∀ i : Fin E.card, 0 < E.prob i →
            ∃ b₀ : Fin j → Bool,
              (∀ b : Fin j → Bool, b ≠ b₀ → qInner (wordVec m r j b) (E.state i).vec = 0) ∧
              Complex.normSq (qInner (wordVec m r j b₀) (E.state i).vec) = 1 ∧
              pauliNorm α (E.state i).vec = s ^ (wordWeight b₀) := by
          intro i hi
          rcases hnotword i hi with ⟨b₀, hb₀⟩
          have hb₀' : ∀ b : Fin j → Bool, b ≠ b₀ →
              qInner (wordVec m r j b) (E.state i).vec = 0 := hb₀
          have hspan := ensemble_in_wordSpan hq0.le hq1.le m r j E i hi
          have hnorm1 : ∑ b : Fin j → Bool,
              Complex.normSq (qInner (wordVec m r j b) (E.state i).vec) = 1 := by
            rw [← qNormSq_wordCombo m r j, ← hspan]; exact (E.state i).normSq_eq_one
          have hsum_single : Complex.normSq (qInner (wordVec m r j b₀) (E.state i).vec) = 1 := by
            rw [← hnorm1, Finset.sum_eq_single b₀ (fun b _ hne => by rw [hb₀' b hne, map_zero])
              (fun h => absurd (Finset.mem_univ b₀) h)]
          have hvec_eq : (E.state i).vec =
              qInner (wordVec m r j b₀) (E.state i).vec • wordVec m r j b₀ := by
            conv_lhs => rw [hspan]
            unfold wordCombo
            exact Finset.sum_eq_single b₀ (fun b _ hne => by dsimp only; rw [hb₀' b hne, zero_smul])
              (fun h => absurd (Finset.mem_univ b₀) h)
          have hpn : pauliNorm α (E.state i).vec = s ^ (wordWeight b₀) := by
            rw [hvec_eq, pauliNorm_smul_unit α hsum_single, pauliNorm_wordVec hα m r j b₀]
          exact ⟨b₀, hb₀, hsum_single, hpn⟩
        -- Find i0 with weight 0 (h = 1) and i1 with weight j (h = s^j < 1)
        have hex_word : ∀ b : Fin j → Bool, ∃ i : Fin E.card, 0 < E.prob i ∧
            pauliNorm α (E.state i).vec = s ^ (wordWeight b) := by
          intro b
          have hmarg := ensemble_word_marginal hq0.le hq1.le m r j E b
          have hpos_m : 0 < wordProb q b := wordProb_pos hq0 hq1 b
          have hex : ∃ i : Fin E.card, 0 < E.prob i *
              Complex.normSq (qInner (wordVec m r j b) (E.state i).vec) := by
            by_contra hall
            push Not at hall
            have h0 : ∑ i : Fin E.card, E.prob i *
                Complex.normSq (qInner (wordVec m r j b) (E.state i).vec) = 0 :=
              Finset.sum_eq_zero fun i _ => le_antisymm (hall i)
                (mul_nonneg (E.prob_nonneg i) (Complex.normSq_nonneg _))
            linarith
          rcases hex with ⟨i, hi_prod⟩
          have hi_pos : 0 < E.prob i := by
            by_contra hle
            have h0 : E.prob i = 0 := le_antisymm (not_lt.mp hle) (E.prob_nonneg i)
            rw [h0, zero_mul] at hi_prod; exact lt_irrefl 0 hi_prod
          have hns_pos : 0 < Complex.normSq (qInner (wordVec m r j b) (E.state i).vec) := by
            by_contra hle
            have h0 : Complex.normSq (qInner (wordVec m r j b) (E.state i).vec) = 0 :=
              le_antisymm (not_lt.mp hle) (Complex.normSq_nonneg _)
            rw [h0, mul_zero] at hi_prod; exact lt_irrefl 0 hi_prod
          rcases hword_val i hi_pos with ⟨b₀, hb₀, _, hpn⟩
          have hbb0 : b = b₀ := by
            by_contra hne
            have := hb₀ b hne
            rw [this, map_zero] at hns_pos; exact lt_irrefl 0 hns_pos
          exact ⟨i, hi_pos, by rwa [hbb0]⟩
        obtain ⟨i₀, hi₀, hpn₀⟩ := hex_word (fun _ => false)
        obtain ⟨i₁, hi₁, hpn₁⟩ := hex_word (fun _ => true)
        have hw0 : wordWeight (fun _ : Fin j => false) = 0 := by simp [wordWeight]
        have hw1 : wordWeight (fun _ : Fin j => true) = j := by simp [wordWeight]
        rw [hw0, pow_zero] at hpn₀
        rw [hw1] at hpn₁
        have hne_val : pauliNorm α (E.state i₀).vec ≠ pauliNorm α (E.state i₁).vec := by
          rw [hpn₀, hpn₁]
          exact ne_of_gt (pow_lt_one₀ hs_pos.le hs_lt1 (by omega))
        have hjensen_strict :
            ∑ i : Fin E.card, E.prob i * Real.log (pauliNorm α (E.state i).vec) <
            Real.log (∑ i : Fin E.card, E.prob i * pauliNorm α (E.state i).vec) := by
          set μ : ℝ := ∑ i : Fin E.card, E.prob i * pauliNorm α (E.state i).vec
          have hμ_pos : 0 < μ := havg_pos
          have hterm_le : ∀ i : Fin E.card,
              E.prob i * Real.log (pauliNorm α (E.state i).vec / μ) ≤
              E.prob i * (pauliNorm α (E.state i).vec / μ - 1) := fun i =>
            mul_le_mul_of_nonneg_left
              (Real.log_le_sub_one_of_pos (div_pos (pauliNorm_pos (α := α) (E.state i)) hμ_pos))
              (E.prob_nonneg i)
          have hex_ne : ∃ i : Fin E.card, 0 < E.prob i ∧ pauliNorm α (E.state i).vec ≠ μ := by
            by_cases h0 : pauliNorm α (E.state i₀).vec = μ
            · exact ⟨i₁, hi₁, fun h1 => hne_val (h0.trans h1.symm)⟩
            · exact ⟨i₀, hi₀, h0⟩
          rcases hex_ne with ⟨i_s, hi_s, hne_s⟩
          have hdiv_ne : pauliNorm α (E.state i_s).vec / μ ≠ 1 := by
            intro h; exact hne_s ((div_eq_one_iff_eq hμ_pos.ne').mp h)
          have hterm_lt : E.prob i_s * Real.log (pauliNorm α (E.state i_s).vec / μ) <
              E.prob i_s * (pauliNorm α (E.state i_s).vec / μ - 1) :=
            mul_lt_mul_of_pos_left
              (Real.log_lt_sub_one_of_pos (div_pos (pauliNorm_pos (α := α) (E.state i_s)) hμ_pos) hdiv_ne)
              hi_s
          have hsum_lt : ∑ i : Fin E.card, E.prob i * Real.log (pauliNorm α (E.state i).vec / μ) <
              ∑ i : Fin E.card, E.prob i * (pauliNorm α (E.state i).vec / μ - 1) :=
            Finset.sum_lt_sum (fun i _ => hterm_le i) ⟨i_s, Finset.mem_univ i_s, hterm_lt⟩
          have hrhs0 : ∑ i : Fin E.card, E.prob i * (pauliNorm α (E.state i).vec / μ - 1) = 0 := by
            simp_rw [mul_sub, mul_one, ← mul_div_assoc]
            rw [Finset.sum_sub_distrib, ← Finset.sum_div, E.sum_prob, div_self hμ_pos.ne', sub_self]
          have hlhs : ∑ i : Fin E.card, E.prob i * Real.log (pauliNorm α (E.state i).vec / μ) =
              (∑ i : Fin E.card, E.prob i * Real.log (pauliNorm α (E.state i).vec)) - Real.log μ := by
            have hlog_div : ∀ i : Fin E.card,
                E.prob i * Real.log (pauliNorm α (E.state i).vec / μ) =
                E.prob i * Real.log (pauliNorm α (E.state i).vec) - E.prob i * Real.log μ := by
              intro i
              rw [Real.log_div (pauliNorm_pos (α := α) (E.state i)).ne' hμ_pos.ne', mul_sub]
            simp_rw [hlog_div]
            rw [Finset.sum_sub_distrib, ← Finset.sum_mul, E.sum_prob, one_mul]
          linarith
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hlt1 : ∑ i : Fin E.card, E.prob i * Real.logb 2 (pauliNorm α (E.state i).vec) <
            Real.logb 2 (∑ i : Fin E.card, E.prob i * pauliNorm α (E.state i).vec) := by
          unfold Real.logb
          simp_rw [← mul_div_assoc]
          rw [← Finset.sum_div]
          exact div_lt_div_of_pos_right hjensen_strict hlog2
        exact lt_of_lt_of_le hlt1 (Real.logb_le_logb_of_le (by norm_num) havg_pos havg_le)
    rw [Real.logb_pow] at hlog_lt
    have hmul : -stabK α * ((j : ℝ) * Real.logb 2 (1 - q + q * s)) <
        -stabK α * (∑ i : Fin E.card, E.prob i * Real.logb 2 (pauliNorm α (E.state i).vec)) :=
      mul_lt_mul_of_neg_left hlog_lt (neg_lt_zero.mpr hK_pos)
    have hrhs : -stabK α * (∑ i : Fin E.card, E.prob i * Real.logb 2 (pauliNorm α (E.state i).vec)) =
        ∑ i : Fin E.card, E.prob i * stabEntropy α (E.state i).vec := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by unfold stabEntropy; ring
    linarith
  -- Part 6: L^∞(ρ) < C^∞(ρ)
  have hL_lt_C : regL α ρ < regC α ρ := by
    rw [hregL, hregC]
    have hpow_lt : (1 - q + q * s) ^ (2 * α) < 1 - q + q * s ^ (2 * α) := by
      have hsc := (strictConvexOn_rpow (by linarith : (1 : ℝ) < 2 * α)).2
        (show (1 : ℝ) ∈ Set.Ici 0 by norm_num) (show s ∈ Set.Ici 0 from hs_pos.le)
        (ne_of_gt hs_lt1) (show 0 < 1 - q by linarith) hq0 (by ring : (1 - q) + q = 1)
      simpa only [smul_eq_mul, mul_one, Real.one_rpow] using hsc
    have hlog_lt : Real.logb 2 ((1 - q + q * s) ^ (2 * α)) <
        Real.logb 2 (1 - q + q * s ^ (2 * α)) :=
      Real.logb_lt_logb (by norm_num) (Real.rpow_pos_of_pos hbase_pos _) hpow_lt
    rw [Real.logb_rpow_eq_mul_logb_of_pos hbase_pos] at hlog_lt
    have hα1 : 0 < α - 1 := by linarith
    unfold stabK
    have hdiv := div_lt_div_of_pos_right hlog_lt hα1
    have hneg := neg_lt_neg hdiv
    ring_nf at hneg ⊢
    linarith
  exact ⟨hG, hGp, hregL, hregC, hstrict_C, hL_lt_C⟩

end InfoTheory.PaperProofs.StabilizerRoof
