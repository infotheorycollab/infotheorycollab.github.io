import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart1
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.TwoErasurePart2c

/-!
# Theorem 5 (Part 2a): Nested Concave Envelopes, Attainment, Optimality Comparisons, and `Rm` Builders

Shared machinery for **Theorem 5(a)–(b)** (`thm:degraded`):
1. `nestedEnv`: the two-level nested upper concave envelope `conc[f₁ + conc[f₂]](p)`.
2. `concaveEnvelope_linear_attained` and `nestedEnv_linear_attained`: compactness +
   Carathéodory attainment on `Fin (|X| + 1)` and `Fin (|X| + 1) × Fin (|X| + 1)`
   with the three first-order optimality inequalities (`(U*, V*)` vs `(const, V*)`,
   `(U*, U*)`, and `(V*, V*)`).
3. `single_chain_R1_point` and `nested_chain_R2_point`: turning an optimal single or
   nested Markov chain `(U*, V*)` + feasible binning costs into an explicit point in
   `RmBounded P 1 (|X| + 1)` or `RmBounded P 2 ((|X| + 1)^2)`.
4. `degraded_implies_lessNoisy`: stochastic degradedness `W_C = compChannel W_B D` implies
   `LessNoisy W_B W_C`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

private lemma continuous_sum_finset {ι T : Type} [Fintype ι] [TopologicalSpace T]
    (s : Finset ι) (f : ι → T → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [this]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma caratheodory_reduce_finN {X U : Type} [Fintype X] [Fintype U]
    (μ : ProbDist U) (q : U → ProbDist X) (f : ProbDist X → ℝ) (p : ProbDist X)
    (havg : ∀ x : X, p.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) :
    let N := Fintype.card X + 1
    ∃ (μ' : ProbDist (Fin N)) (q' : Fin N → ProbDist X),
      (∀ x : X, ∑ i : Fin N, μ'.pmf i * (q' i).pmf x = p.pmf x) ∧
      ∑ u : U, μ.pmf u * f (q u) = ∑ i : Fin N, μ'.pmf i * f (q' i) := by
  classical
  intro N
  obtain ⟨k, hk, w', post', hw0, hw1, havg', hval'⟩ :=
    caratheodory_simplex_reduce f p μ.pmf μ.nonneg μ.sum_one q (fun x => (havg x).symm)
  let μ' : ProbDist (Fin N) :=
    { pmf := fun i => if h : i.1 < k then w' ⟨i.1, h⟩ else 0
      nonneg := fun i => by split_ifs with h; exact hw0 ⟨i.1, h⟩; exact le_rfl
      sum_one := by
        have hsum : ∑ i : Fin N, (if h : i.1 < k then w' ⟨i.1, h⟩ else 0) = ∑ j : Fin k, w' j := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
          · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hk h)]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Fin.castLE, j.isLt]
          · intro i _ hi
            have hnot : ¬ i.1 < k := fun hlt =>
              hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            rw [dif_neg hnot]
        rw [hsum, hw1] }
  let q' : Fin N → ProbDist X := fun i => if h : i.1 < k then post' ⟨i.1, h⟩ else p
  refine ⟨μ', q', fun x => ?_, ?_⟩
  · have hsum : ∑ i : Fin N, μ'.pmf i * (q' i).pmf x = ∑ j : Fin k, w' j * (post' j).pmf x := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
      · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hk h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [μ', q']; simp [Fin.castLE, j.isLt]
      · intro i _ hi
        have hnot : ¬ i.1 < k := fun hlt =>
          hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        dsimp only [μ']; rw [dif_neg hnot, zero_mul]
    rw [hsum, havg' x]
  · have hsum : ∑ i : Fin N, μ'.pmf i * f (q' i) = ∑ j : Fin k, w' j * f (post' j) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
      · rw [Finset.sum_image (fun a _ b _ h => Fin.castLE_injective hk h)]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [μ', q']; simp [Fin.castLE, j.isLt]
      · intro i _ hi
        have hnot : ¬ i.1 < k := fun hlt =>
          hi (Finset.mem_image.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        dsimp only [μ']; rw [dif_neg hnot, zero_mul]
    rw [hsum, hval']

/-! ### 1. Degradedness Implies Less-Noisy -/

/-- A stochastically degraded channel `W_C = compChannel W_B D` satisfies `LessNoisy W_B W_C`. -/
theorem degraded_implies_lessNoisy {X B C : Type} [Fintype X] [Fintype B] [Fintype C]
    (WB : Channel X B) (D : Channel B C) :
    LessNoisy WB (compChannel WB D) := by
  classical
  intro PX U _ Q
  -- Build Markov chain U - X - B - C with joint pmf PX(x) * Q(u|x) * WB(b|x) * D(c|b)
  let J : ProbDist (U × X × B × C) :=
    { pmf := fun t => PX.pmf t.2.1 * (Q t.2.1).pmf t.1 * (WB t.2.1).pmf t.2.2.1 * (D t.2.2.1).pmf t.2.2.2
      nonneg := fun t => mul_nonneg (mul_nonneg (mul_nonneg (PX.nonneg _) ((Q _).nonneg _)) ((WB _).nonneg _)) ((D _).nonneg _)
      sum_one := by
        calc ∑ t : U × X × B × C, PX.pmf t.2.1 * (Q t.2.1).pmf t.1 * (WB t.2.1).pmf t.2.2.1 * (D t.2.2.1).pmf t.2.2.2
            = ∑ x : X, ∑ b : B, ∑ c : C, ∑ u : U, PX.pmf x * (Q x).pmf u * (WB x).pmf b * (D b).pmf c := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [Fintype.sum_prod_type]
          _ = ∑ x : X, PX.pmf x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              trans ∑ b : B, PX.pmf x * (WB x).pmf b
              · refine Finset.sum_congr rfl fun b _ => ?_
                trans ∑ c : C, (PX.pmf x * (WB x).pmf b) * (D b).pmf c
                · refine Finset.sum_congr rfl fun c _ => ?_
                  trans (PX.pmf x * (WB x).pmf b * (D b).pmf c) * ∑ u : U, (Q x).pmf u
                  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
                  · rw [(Q x).sum_one, mul_one]
                · rw [← Finset.mul_sum, (D b).sum_one, mul_one]
              · rw [← Finset.mul_sum, (WB x).sum_one, mul_one]
          _ = 1 := PX.sum_one }
  -- Show U - B - C is Markov in J!
  have hUBC_markov : condMutualInfo (J.map (fun t => (t.1, t.2.2.2, t.2.2.1))) = 0 := by
    refine condMutualInfo_eq_zero_of_factor _
      (fun u b => ∑ x : X, PX.pmf x * (Q x).pmf u * (WB x).pmf b)
      (fun b c => (D b).pmf c)
      (fun u b => Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (PX.nonneg x) ((Q x).nonneg u)) ((WB x).nonneg b))
      (fun b c => (D b).nonneg c)
      (fun u c b => by
        dsimp only [ProbDist.map, J]
        rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single c]
            · simp
            · intro c' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h)
  -- By DPI: I(U; C) ≤ I(U; B)
  have hUC_le_UB : mutualInfo (J.map (fun t => (t.1, t.2.2.2))) ≤ mutualInfo (J.map (fun t => (t.1, t.2.2.1))) := by
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hUBC_markov
    rw [mutualInfo_eq_shannon_sub_cond', mutualInfo_eq_shannon_sub_cond']
    have hfst : (J.map (fun t => (t.1, t.2.2.2))).fst = (J.map (fun t => (t.1, t.2.2.1))).fst := by
      rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
    have hle := InfoTheory.Bridge.condEntropy_le_map_right (J.map (fun t => (t.1, (t.2.2.2, t.2.2.1)))) Prod.fst
    rw [InfoTheory.Bridge.map_comp_eq] at hle
    change condEntropy (J.map (fun t => (t.1, t.2.2.1))) -
      condEntropy (J.map (fun t => (t.1, (t.2.2.2, t.2.2.1)))) = 0 at hUBC_markov
    change condEntropy (J.map (fun t => (t.1, (t.2.2.2, t.2.2.1)))) ≤
      condEntropy (J.map (fun t => (t.1, t.2.2.2))) at hle
    rw [hfst]; linarith
  -- Match J.map (U, B) with coupleAux (jointOfChannel PX WB) Q and J.map (U, C) with coupleAux (jointOfChannel PX (compChannel WB D)) Q
  have hUB : J.map (fun t => (t.1, t.2.2.1)) = (coupleAux (jointOfChannel PX WB) Q).map (fun t => (t.1, t.2.2)) := by
    apply ProbDist.ext_pmf; funext ⟨u, b⟩
    dsimp only [ProbDist.map, J, coupleAux, jointOfChannel]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · rw [Fintype.sum_prod_type]; symm; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single b]
        · symm; rw [Finset.sum_eq_single b]
          · simp only [↓reduceIte, ← Finset.mul_sum, (D b).sum_one, mul_one]; ring
          · intro b' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hUC : J.map (fun t => (t.1, t.2.2.2)) = (coupleAux (jointOfChannel PX (compChannel WB D)) Q).map (fun t => (t.1, t.2.2)) := by
    apply ProbDist.ext_pmf; funext ⟨u, c⟩
    dsimp only [ProbDist.map, J, coupleAux, jointOfChannel, compChannel, pushforward, ProbDist.snd]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · rw [Fintype.sum_prod_type]; symm; rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single c]
        · symm; rw [Finset.sum_eq_single c]
          · simp only [↓reduceIte, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
          · intro c' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro c' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hUB, ← hUC]; exact hUC_le_UB

/-! ### 2. Linear Entropy Objectives & Nested Concave Envelope -/

/-- A linear combination of entropies `q ↦ a₀ H(q) + ∑ j, a_j H(q W_j)` on `ProbDist X`. -/
noncomputable def linearEntropyObj {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (a : Fin (m + 1) → ℝ) (q : ProbDist X) : ℝ :=
  a 0 * shannonEntropy q + ∑ j : Fin m, a j.succ * shannonEntropy (pushforward q (sourceChannel P j))

/-- The two-level nested upper concave envelope `conc[f₁ + conc[f₂]](p)`. -/
noncomputable def nestedEnv {X : Type} [Fintype X] (f₁ f₂ : ProbDist X → ℝ) (p : ProbDist X) : ℝ :=
  concaveEnvelope (fun q => f₁ q + concaveEnvelope f₂ q) p

lemma linearEntropyObj_bddAbove {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (a : Fin (m + 1) → ℝ) :
    ∃ M : ℝ, ∀ q : ProbDist X, linearEntropyObj P a q ≤ M := by
  refine ⟨|a 0| * log2 (Fintype.card X : ℝ) + ∑ j : Fin m, |a j.succ| * log2 (Fintype.card (Y j) : ℝ), fun q => ?_⟩
  unfold linearEntropyObj
  haveI : Nonempty X := probDist_nonempty q
  have h0 : a 0 * shannonEntropy q ≤ |a 0| * log2 (Fintype.card X : ℝ) := by
    calc a 0 * shannonEntropy q ≤ |a 0| * shannonEntropy q :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (shannonEntropy_nonneg q)
      _ ≤ |a 0| * log2 (Fintype.card X : ℝ) :=
          mul_le_mul_of_nonneg_left (shannonEntropy_le_log2_card q) (abs_nonneg _)
  have hj : ∀ j : Fin m, a j.succ * shannonEntropy (pushforward q (sourceChannel P j)) ≤
      |a j.succ| * log2 (Fintype.card (Y j) : ℝ) := fun j => by
    haveI : Nonempty (Y j) := probDist_nonempty (pushforward q (sourceChannel P j))
    calc a j.succ * shannonEntropy (pushforward q (sourceChannel P j))
        ≤ |a j.succ| * shannonEntropy (pushforward q (sourceChannel P j)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (shannonEntropy_nonneg _)
      _ ≤ |a j.succ| * log2 (Fintype.card (Y j) : ℝ) :=
          mul_le_mul_of_nonneg_left (shannonEntropy_le_log2_card _) (abs_nonneg _)
  exact add_le_add h0 (Finset.sum_le_sum fun j _ => hj j)

lemma concaveEnvelope_bddAbove_of_bdd {X : Type} [Fintype X] (f : ProbDist X → ℝ)
    {M : ℝ} (hM : ∀ q, f q ≤ M) (p : ProbDist X) :
    BddAbove { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ x : X, p.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) ∧
      val = ∑ u : U, μ.pmf u * f (q u) } := by
  refine ⟨M, ?_⟩
  rintro _ ⟨U, _, μ, q, _, rfl⟩
  calc ∑ u : U, μ.pmf u * f (q u)
      ≤ ∑ u : U, μ.pmf u * M := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hM (q u)) (μ.nonneg u)
    _ = M := by rw [← Finset.sum_mul, μ.sum_one, one_mul]

/-- Any bounded `f : ProbDist X → ℝ` has `concaveEnvelope f p ≤ M` when `∀ q, f q ≤ M`,
    and `concaveEnvelope f` is concave on convex combinations. -/
lemma sum_le_concaveEnvelope {X : Type} [Fintype X] (f : ProbDist X → ℝ)
    {M : ℝ} (hM : ∀ q, f q ≤ M)
    {U : Type} [Fintype U] (μ : ProbDist U) (q : U → ProbDist X) (p : ProbDist X)
    (havg : ∀ x : X, p.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) :
    ∑ u : U, μ.pmf u * f (q u) ≤ concaveEnvelope f p :=
  le_csSup (concaveEnvelope_bddAbove_of_bdd f hM p) ⟨U, inferInstance, μ, q, havg, rfl⟩

/-- `concaveEnvelope` is concave: `∑ u, μ u * conc[f](q u) ≤ conc[f](∑ u, μ u • q u)`. -/
lemma concaveEnvelope_concave {X : Type} [Fintype X] (f : ProbDist X → ℝ)
    {M : ℝ} (hM : ∀ q, f q ≤ M)
    {U : Type} [Fintype U] (μ : ProbDist U) (q : U → ProbDist X) (p : ProbDist X)
    (havg : ∀ x : X, p.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) :
    ∑ u : U, μ.pmf u * concaveEnvelope f (q u) ≤ concaveEnvelope f p := by
  -- For any ε > 0, pick a decomposition of each q u within ε of concaveEnvelope f (q u)
  apply le_of_forall_pos_le_add
  intro ε hε
  have happrox : ∀ u : U, ∃ (V : Type) (_ : Fintype V) (ν : ProbDist V) (r : V → ProbDist X),
      (∀ x : X, (q u).pmf x = ∑ v : V, ν.pmf v * (r v).pmf x) ∧
      concaveEnvelope f (q u) - ε ≤ ∑ v : V, ν.pmf v * f (r v) := fun u => by
    have hne : { val : ℝ | ∃ (V : Type) (_ : Fintype V) (ν : ProbDist V) (r : V → ProbDist X),
        (∀ x : X, (q u).pmf x = ∑ v : V, ν.pmf v * (r v).pmf x) ∧ val = ∑ v : V, ν.pmf v * f (r v) }.Nonempty :=
      ⟨f (q u), Unit, inferInstance, pointMass (), fun _ => q u, fun x => by simp [pointMass], by simp [pointMass]⟩
    have hlt : concaveEnvelope f (q u) - ε < concaveEnvelope f (q u) := by linarith
    obtain ⟨val, ⟨V, hFV, ν, r, hr, rfl⟩, hgt⟩ := exists_lt_of_lt_csSup hne hlt
    exact ⟨V, hFV, ν, r, hr, hgt.le⟩
  choose V hFV ν r hr_avg hr_ge using happrox
  letI : ∀ u, Fintype (V u) := hFV
  -- Combine into a single mixture over Σ u : U, V u!
  let μ' : ProbDist (Σ u : U, V u) :=
    { pmf := fun uv => μ.pmf uv.1 * (ν uv.1).pmf uv.2
      nonneg := fun uv => mul_nonneg (μ.nonneg _) ((ν _).nonneg _)
      sum_one := by
        rw [Fintype.sum_sigma]
        simp_rw [← Finset.mul_sum, (ν _).sum_one, mul_one]; exact μ.sum_one }
  have havg' : ∀ x : X, p.pmf x = ∑ uv : Σ u : U, V u, μ'.pmf uv * (r uv.1 uv.2).pmf x := fun x => by
    rw [havg x, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hr_avg u x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => by dsimp [μ']; ring
  have hle := sum_le_concaveEnvelope f hM μ' (fun uv => r uv.1 uv.2) p havg'
  have hsum_ge : ∑ u : U, μ.pmf u * (concaveEnvelope f (q u) - ε) ≤
      ∑ uv : Σ u : U, V u, μ'.pmf uv * f (r uv.1 uv.2) := by
    rw [Fintype.sum_sigma]; refine Finset.sum_le_sum fun u _ => ?_
    trans μ.pmf u * ∑ v : V u, (ν u).pmf v * f (r u v)
    · exact mul_le_mul_of_nonneg_left (hr_ge u) (μ.nonneg u)
    · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v _ => le_of_eq (by dsimp only [μ']; ring)
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_one, one_mul] at hsum_ge
  linarith

/-- Continuity of `p ↦ shannonEntropy p` and `p ↦ shannonEntropy (pushforward p W)` as
    functions on `X → ℝ` restricted to the simplex. -/
private lemma continuous_linearEntropyObj_on_simplex {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (a : Fin (m + 1) → ℝ) :
    let F : (X → ℝ) → ℝ := fun q =>
      a 0 * (∑ x : X, negPLogP (q x)) +
      ∑ j : Fin m, a j.succ * (∑ y : Y j, negPLogP (∑ x : X, q x * (sourceChannel P j x).pmf y))
    Continuous F ∧ ∀ q : ProbDist X, F q.pmf = linearEntropyObj P a q := by
  intro F
  refine ⟨?_, fun q => rfl⟩
  dsimp only [F]
  refine (continuous_const.mul (continuous_sum_finset _ _ fun x _ => continuous_negPLogP.comp (continuous_apply x))).add
    (continuous_sum_finset _ _ fun j _ => continuous_const.mul
      (continuous_sum_finset _ _ fun y _ => continuous_negPLogP.comp
        (continuous_sum_finset _ _ fun x _ => (continuous_apply x).mul continuous_const)))

/-- **Carathéodory Attainment for `concaveEnvelope (linearEntropyObj P a) p`**:
    For any `p : ProbDist X` and linear entropy objective `f = linearEntropyObj P a`,
    `concaveEnvelope f p` is attained by a mixture `(μ, q)` on `Fin (|X| + 1)`. -/
theorem concaveEnvelope_linear_attained {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (a : Fin (m + 1) → ℝ) (p : ProbDist X) :
    let N := Fintype.card X + 1
    ∃ (μ : ProbDist (Fin N)) (q : Fin N → ProbDist X),
      (∀ x : X, p.pmf x = ∑ u : Fin N, μ.pmf u * (q u).pmf x) ∧
      ∑ u : Fin N, μ.pmf u * linearEntropyObj P a (q u) = concaveEnvelope (linearEntropyObj P a) p := by
  classical
  intro N
  have hN_pos : 0 < N := Nat.succ_pos _
  obtain ⟨hF_cont, hF_eq⟩ := continuous_linearEntropyObj_on_simplex P a
  let F : (X → ℝ) → ℝ := fun q =>
    a 0 * (∑ x : X, negPLogP (q x)) +
    ∑ j : Fin m, a j.succ * (∑ y : Y j, negPLogP (∑ x : X, q x * (sourceChannel P j x).pmf y))
  -- Compact set of (μ : Fin N → ℝ, q : Fin N → X → ℝ) representing mixtures of p
  let Kset : Set ((Fin N → ℝ) × (Fin N → X → ℝ)) :=
    { pq | (∀ u, 0 ≤ pq.1 u) ∧ (∑ u, pq.1 u = 1) ∧
           (∀ u x, 0 ≤ pq.2 u x) ∧ (∀ u, ∑ x, pq.2 u x = 1) ∧
           (∀ x, ∑ u, pq.1 u * pq.2 u x = p.pmf x) }
  have hK_sub : Kset ⊆ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) ×ˢ
      Set.Icc (fun _ _ => (0 : ℝ)) (fun _ _ => 1) := fun pq hpq =>
    ⟨⟨hpq.1, fun u => by have := Finset.single_le_sum (fun u' _ => hpq.1 u') (Finset.mem_univ u); linarith [hpq.2.1]⟩,
     ⟨hpq.2.2.1, fun u x => by have := Finset.single_le_sum (fun x' _ => hpq.2.2.1 u x') (Finset.mem_univ x); linarith [hpq.2.2.2.1 u]⟩⟩
  have hK_closed : IsClosed Kset := by
    have hKeq : Kset =
        (⋂ u : Fin N, { pq : (Fin N → ℝ) × (Fin N → X → ℝ) | 0 ≤ pq.1 u }) ∩
        { pq : (Fin N → ℝ) × (Fin N → X → ℝ) | ∑ u, pq.1 u = 1 } ∩
        (⋂ u : Fin N, ⋂ x : X, { pq : (Fin N → ℝ) × (Fin N → X → ℝ) | 0 ≤ pq.2 u x }) ∩
        (⋂ u : Fin N, { pq : (Fin N → ℝ) × (Fin N → X → ℝ) | ∑ x, pq.2 u x = 1 }) ∩
        (⋂ x : X, { pq : (Fin N → ℝ) × (Fin N → X → ℝ) | ∑ u, pq.1 u * pq.2 u x = p.pmf x }) := by
      ext pq; simp [Kset, and_assoc]
    rw [hKeq]
    refine ((((isClosed_iInter fun u => isClosed_le continuous_const ((continuous_apply u).comp continuous_fst)).inter
      (isClosed_eq (continuous_sum_finset _ _ fun u _ => (continuous_apply u).comp continuous_fst) continuous_const)).inter
      (isClosed_iInter fun u => isClosed_iInter fun x =>
        isClosed_le continuous_const ((continuous_apply x).comp ((continuous_apply u).comp continuous_snd)))).inter
      (isClosed_iInter fun u => isClosed_eq
        (continuous_sum_finset Finset.univ
          (fun x (pq : (Fin N → ℝ) × (Fin N → X → ℝ)) => pq.2 u x) fun x _ =>
          (continuous_apply x).comp ((continuous_apply u).comp continuous_snd))
        continuous_const)).inter
      (isClosed_iInter fun x => isClosed_eq
        (continuous_sum_finset Finset.univ
          (fun u (pq : (Fin N → ℝ) × (Fin N → X → ℝ)) => pq.1 u * pq.2 u x) fun u _ =>
          ((continuous_apply u).comp continuous_fst).mul
            ((continuous_apply x).comp ((continuous_apply u).comp continuous_snd)))
        continuous_const)
  have hK_cmp : IsCompact Kset := (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  have hK_ne : Kset.Nonempty :=
    ⟨(fun u => if u = ⟨0, hN_pos⟩ then 1 else 0, fun _ => p.pmf),
      ⟨fun u => by dsimp only; split_ifs; exact zero_le_one; exact le_rfl,
       by rw [Finset.sum_ite_eq']; simp,
       fun _ x => p.nonneg x, fun _ => p.sum_one,
       fun x => by simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]⟩⟩
  let obj : ((Fin N → ℝ) × (Fin N → X → ℝ)) → ℝ := fun pq => ∑ u : Fin N, pq.1 u * F (pq.2 u)
  have hobj_cont : Continuous obj :=
    continuous_sum_finset _ _ fun u _ => ((continuous_apply u).comp continuous_fst).mul
      (hF_cont.comp ((continuous_apply u).comp continuous_snd))
  obtain ⟨pqstar, hpqstar, hpqstar_max⟩ := hK_cmp.exists_isMaxOn hK_ne hobj_cont.continuousOn
  let μstar : ProbDist (Fin N) := { pmf := pqstar.1, nonneg := hpqstar.1, sum_one := hpqstar.2.1 }
  let qstar : Fin N → ProbDist X := fun u => { pmf := pqstar.2 u, nonneg := hpqstar.2.2.1 u, sum_one := hpqstar.2.2.2.1 u }
  have havg_star : ∀ x : X, p.pmf x = ∑ u : Fin N, μstar.pmf u * (qstar u).pmf x := fun x => (hpqstar.2.2.2.2 x).symm
  refine ⟨μstar, qstar, havg_star, ?_⟩
  obtain ⟨M, hM⟩ := linearEntropyObj_bddAbove P a
  apply le_antisymm (sum_le_concaveEnvelope _ hM μstar qstar p havg_star)
  unfold concaveEnvelope
  refine csSup_le ⟨linearEntropyObj P a p, Unit, inferInstance, pointMass (), fun _ => p,
      fun x => by simp [pointMass], by simp [pointMass]⟩ ?_
  rintro _ ⟨U, hFU, μ, q, havg, rfl⟩
  obtain ⟨μ', q', havg', hval'⟩ := caratheodory_reduce_finN μ q (linearEntropyObj P a) p havg
  let pq' : (Fin N → ℝ) × (Fin N → X → ℝ) := (μ'.pmf, fun u => (q' u).pmf)
  have hpq' : pq' ∈ Kset :=
    ⟨μ'.nonneg, μ'.sum_one, fun u => (q' u).nonneg, fun u => (q' u).sum_one, havg'⟩
  have hle := hpqstar_max hpq'
  have h1 : obj pq' = ∑ u : Fin N, μ'.pmf u * linearEntropyObj P a (q' u) :=
    Finset.sum_congr rfl fun u _ => congrArg _ (hF_eq (q' u))
  have h2 : obj pqstar = ∑ u : Fin N, μstar.pmf u * linearEntropyObj P a (qstar u) :=
    Finset.sum_congr rfl fun u _ => congrArg _ (hF_eq (qstar u))
  have hle' : obj pq' ≤ obj pqstar := hle
  linarith

/-- **Nested Concave Envelope Attainment with Optimality Comparisons (`eq:nested-env`)**:
    For any two linear entropy objectives `f₁ = linearEntropyObj P a₁` and `f₂ = linearEntropyObj P a₂`,
    `nestedEnv f₁ f₂ p` is attained by a two-level mixture `(μ, q, ν, r)` on `Fin (|X| + 1)` and
    `Fin (|X| + 1) × Fin (|X| + 1)` satisfying the three first-order optimality inequalities:
    1. `(const, V*)`: `f₁ p ≤ ∑ u, μ u * f₁ (q u)`
    2. `(U*, U*)`: `∑ u, μ u * f₂ (q u) ≤ ∑ u, μ u * ∑ v, ν u v * f₂ (r u v)`
    3. `(V*, V*)`: `∑ u, μ u * ∑ v, ν u v * f₁ (r u v) ≤ ∑ u, μ u * f₁ (q u)`. -/
theorem nestedEnv_linear_attained {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) (a₁ a₂ : Fin (m + 1) → ℝ) (p : ProbDist X) :
    let N := Fintype.card X + 1
    let f₁ := linearEntropyObj P a₁
    let f₂ := linearEntropyObj P a₂
    ∃ (μ : ProbDist (Fin N)) (q : Fin N → ProbDist X)
      (ν : Fin N → ProbDist (Fin N)) (r : Fin N → Fin N → ProbDist X),
      (∀ x : X, p.pmf x = ∑ u : Fin N, μ.pmf u * (q u).pmf x) ∧
      (∀ (u : Fin N) (x : X), (q u).pmf x = ∑ v : Fin N, (ν u).pmf v * (r u v).pmf x) ∧
      (∑ u : Fin N, μ.pmf u * (f₁ (q u) + ∑ v : Fin N, (ν u).pmf v * f₂ (r u v))) = nestedEnv f₁ f₂ p ∧
      f₁ p ≤ ∑ u : Fin N, μ.pmf u * f₁ (q u) ∧
      (∑ u : Fin N, μ.pmf u * f₂ (q u)) ≤ ∑ u : Fin N, μ.pmf u * ∑ v : Fin N, (ν u).pmf v * f₂ (r u v) ∧
      (∑ u : Fin N, μ.pmf u * ∑ v : Fin N, (ν u).pmf v * f₁ (r u v)) ≤ ∑ u : Fin N, μ.pmf u * f₁ (q u) := by
  classical
  intro N f₁ f₂
  have hN_pos : 0 < N := Nat.succ_pos _
  obtain ⟨hF1_cont, hF1_eq⟩ := continuous_linearEntropyObj_on_simplex P a₁
  obtain ⟨hF2_cont, hF2_eq⟩ := continuous_linearEntropyObj_on_simplex P a₂
  let F₁ : (X → ℝ) → ℝ := fun px =>
    a₁ 0 * (∑ x : X, negPLogP (px x)) +
    ∑ j : Fin m, a₁ j.succ * (∑ y : Y j, negPLogP (∑ x : X, px x * (sourceChannel P j x).pmf y))
  let F₂ : (X → ℝ) → ℝ := fun px =>
    a₂ 0 * (∑ x : X, negPLogP (px x)) +
    ∑ j : Fin m, a₂ j.succ * (∑ y : Y j, negPLogP (∑ x : X, px x * (sourceChannel P j x).pmf y))
  let Param := ((Fin N → ℝ) × (Fin N → X → ℝ)) × ((Fin N → Fin N → ℝ) × (Fin N → Fin N → X → ℝ))
  let K2 : Set Param :=
    { z | (∀ u, 0 ≤ z.1.1 u) ∧ (∑ u, z.1.1 u = 1) ∧
          (∀ u x, 0 ≤ z.1.2 u x) ∧ (∀ u, ∑ x, z.1.2 u x = 1) ∧
          (∀ x, ∑ u, z.1.1 u * z.1.2 u x = p.pmf x) ∧
          (∀ u v, 0 ≤ z.2.1 u v) ∧ (∀ u, ∑ v, z.2.1 u v = 1) ∧
          (∀ u v x, 0 ≤ z.2.2 u v x) ∧ (∀ u v, ∑ x, z.2.2 u v x = 1) ∧
          (∀ u x, ∑ v, z.2.1 u v * z.2.2 u v x = z.1.2 u x) }
  have hK2_sub : K2 ⊆ (Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) ×ˢ Set.Icc (fun _ _ => (0 : ℝ)) (fun _ _ => 1)) ×ˢ
      (Set.Icc (fun _ _ => (0 : ℝ)) (fun _ _ => 1) ×ˢ Set.Icc (fun _ _ _ => (0 : ℝ)) (fun _ _ _ => 1)) := by
    intro z hz
    refine ⟨⟨⟨hz.1, fun u => by have := Finset.single_le_sum (fun u' _ => hz.1 u') (Finset.mem_univ u); linarith [hz.2.1]⟩,
             ⟨hz.2.2.1, fun u x => by have := Finset.single_le_sum (fun x' _ => hz.2.2.1 u x') (Finset.mem_univ x); linarith [hz.2.2.2.1 u]⟩⟩,
            ⟨⟨hz.2.2.2.2.2.1, fun u v => by have := Finset.single_le_sum (fun v' _ => hz.2.2.2.2.2.1 u v') (Finset.mem_univ v); linarith [hz.2.2.2.2.2.2.1 u]⟩,
             ⟨hz.2.2.2.2.2.2.2.1, fun u v x => by have := Finset.single_le_sum (fun x' _ => hz.2.2.2.2.2.2.2.1 u v x') (Finset.mem_univ x); linarith [hz.2.2.2.2.2.2.2.2.1 u v]⟩⟩⟩
  have hK2_closed : IsClosed K2 := by
    have hK2eq : K2 =
        (⋂ u : Fin N, { z : Param | 0 ≤ z.1.1 u }) ∩
        { z : Param | ∑ u, z.1.1 u = 1 } ∩
        (⋂ u : Fin N, ⋂ x : X, { z : Param | 0 ≤ z.1.2 u x }) ∩
        (⋂ u : Fin N, { z : Param | ∑ x, z.1.2 u x = 1 }) ∩
        (⋂ x : X, { z : Param | ∑ u, z.1.1 u * z.1.2 u x = p.pmf x }) ∩
        (⋂ u : Fin N, ⋂ v : Fin N, { z : Param | 0 ≤ z.2.1 u v }) ∩
        (⋂ u : Fin N, { z : Param | ∑ v, z.2.1 u v = 1 }) ∩
        (⋂ u : Fin N, ⋂ v : Fin N, ⋂ x : X, { z : Param | 0 ≤ z.2.2 u v x }) ∩
        (⋂ u : Fin N, ⋂ v : Fin N, { z : Param | ∑ x, z.2.2 u v x = 1 }) ∩
        (⋂ u : Fin N, ⋂ x : X, { z : Param | ∑ v, z.2.1 u v * z.2.2 u v x = z.1.2 u x }) := by
      ext z; simp [K2, and_assoc]
    rw [hK2eq]
    have c1 : Continuous (fun z : Param => z.1.1) := continuous_fst.comp continuous_fst
    have c2 : Continuous (fun z : Param => z.1.2) := continuous_snd.comp continuous_fst
    have c3 : Continuous (fun z : Param => z.2.1) := continuous_fst.comp continuous_snd
    have c4 : Continuous (fun z : Param => z.2.2) := continuous_snd.comp continuous_snd
    refine (((((((((isClosed_iInter fun u => isClosed_le continuous_const ((continuous_apply u).comp c1)).inter
      (isClosed_eq (continuous_sum_finset _ _ fun u _ => (continuous_apply u).comp c1) continuous_const)).inter
      (isClosed_iInter fun u => isClosed_iInter fun x => isClosed_le continuous_const ((continuous_apply x).comp ((continuous_apply u).comp c2)))).inter
      (isClosed_iInter fun u => isClosed_eq (continuous_sum_finset _ _ fun x _ => (continuous_apply x).comp ((continuous_apply u).comp c2)) continuous_const)).inter
      (isClosed_iInter fun x => isClosed_eq (continuous_sum_finset _ _ fun u _ => ((continuous_apply u).comp c1).mul ((continuous_apply x).comp ((continuous_apply u).comp c2))) continuous_const)).inter
      (isClosed_iInter fun u => isClosed_iInter fun v => isClosed_le continuous_const ((continuous_apply v).comp ((continuous_apply u).comp c3)))).inter
      (isClosed_iInter fun u => isClosed_eq (continuous_sum_finset _ _ fun v _ => (continuous_apply v).comp ((continuous_apply u).comp c3)) continuous_const)).inter
      (isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun x => isClosed_le continuous_const ((continuous_apply x).comp ((continuous_apply v).comp ((continuous_apply u).comp c4))))).inter
      (isClosed_iInter fun u => isClosed_iInter fun v => isClosed_eq (continuous_sum_finset _ _ fun x _ => (continuous_apply x).comp ((continuous_apply v).comp ((continuous_apply u).comp c4))) continuous_const)).inter
      (isClosed_iInter fun u => isClosed_iInter fun x => isClosed_eq
        (continuous_sum_finset _ _ fun v _ => ((continuous_apply v).comp ((continuous_apply u).comp c3)).mul ((continuous_apply x).comp ((continuous_apply v).comp ((continuous_apply u).comp c4))))
        ((continuous_apply x).comp ((continuous_apply u).comp c2)))
  have hK2_cmp : IsCompact K2 := ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hK2_closed hK2_sub
  have hK2_ne : K2.Nonempty :=
    ⟨((fun u => if u = ⟨0, hN_pos⟩ then 1 else 0, fun _ => p.pmf),
      (fun _ v => if v = ⟨0, hN_pos⟩ then 1 else 0, fun _ _ => p.pmf)),
      ⟨fun u => by dsimp only; split_ifs; exact zero_le_one; exact le_rfl,
       by rw [Finset.sum_ite_eq']; simp,
       fun _ x => p.nonneg x, fun _ => p.sum_one,
       fun x => by simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte],
       fun _ v => by dsimp only; split_ifs; exact zero_le_one; exact le_rfl,
       fun _ => by rw [Finset.sum_ite_eq']; simp,
       fun _ _ x => p.nonneg x, fun _ _ => p.sum_one,
       fun _ x => by simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]⟩⟩
  let obj : Param → ℝ := fun z =>
    ∑ u : Fin N, z.1.1 u * (F₁ (z.1.2 u) + ∑ v : Fin N, z.2.1 u v * F₂ (z.2.2 u v))
  have hobj_cont : Continuous obj := by
    have c1 : Continuous (fun z : Param => z.1.1) := continuous_fst.comp continuous_fst
    have c2 : Continuous (fun z : Param => z.1.2) := continuous_snd.comp continuous_fst
    have c3 : Continuous (fun z : Param => z.2.1) := continuous_fst.comp continuous_snd
    have c4 : Continuous (fun z : Param => z.2.2) := continuous_snd.comp continuous_snd
    exact continuous_sum_finset _ _ fun u _ =>
      ((continuous_apply u).comp c1).mul
        ((hF1_cont.comp ((continuous_apply u).comp c2)).add
          (continuous_sum_finset _ _ fun v _ =>
            ((continuous_apply v).comp ((continuous_apply u).comp c3)).mul
              (hF2_cont.comp ((continuous_apply v).comp ((continuous_apply u).comp c4)))))
  obtain ⟨zstar, hzstar, hzstar_max⟩ := hK2_cmp.exists_isMaxOn hK2_ne hobj_cont.continuousOn
  let μstar : ProbDist (Fin N) := { pmf := zstar.1.1, nonneg := hzstar.1, sum_one := hzstar.2.1 }
  let qstar : Fin N → ProbDist X := fun u => { pmf := zstar.1.2 u, nonneg := hzstar.2.2.1 u, sum_one := hzstar.2.2.2.1 u }
  let νstar : Fin N → ProbDist (Fin N) := fun u => { pmf := zstar.2.1 u, nonneg := hzstar.2.2.2.2.2.1 u, sum_one := hzstar.2.2.2.2.2.2.1 u }
  let rstar : Fin N → Fin N → ProbDist X := fun u v =>
    { pmf := zstar.2.2 u v, nonneg := hzstar.2.2.2.2.2.2.2.1 u v, sum_one := hzstar.2.2.2.2.2.2.2.2.1 u v }
  have havg1 : ∀ x : X, p.pmf x = ∑ u : Fin N, μstar.pmf u * (qstar u).pmf x := fun x => (hzstar.2.2.2.2.1 x).symm
  have havg2 : ∀ (u : Fin N) (x : X), (qstar u).pmf x = ∑ v : Fin N, (νstar u).pmf v * (rstar u v).pmf x :=
    fun u x => (hzstar.2.2.2.2.2.2.2.2.2 u x).symm
  have hobj_star : obj zstar = ∑ u : Fin N, μstar.pmf u * (f₁ (qstar u) + ∑ v : Fin N, (νstar u).pmf v * f₂ (rstar u v)) := by
    refine Finset.sum_congr rfl fun u _ => congrArg _ (congrArg₂ (· + ·) (hF1_eq (qstar u))
      (Finset.sum_congr rfl fun v _ => congrArg _ (hF2_eq (rstar u v))))
  -- Show obj zstar = nestedEnv f₁ f₂ p!
  obtain ⟨M1, hM1⟩ := linearEntropyObj_bddAbove P a₁
  obtain ⟨M2, hM2⟩ := linearEntropyObj_bddAbove P a₂
  have hM12 : ∀ q : ProbDist X, f₁ q + concaveEnvelope f₂ q ≤ M1 + M2 := fun q => by
    have h2 : concaveEnvelope f₂ q ≤ M2 := by
      unfold concaveEnvelope
      refine csSup_le ⟨f₂ q, Unit, inferInstance, pointMass (), fun _ => q, fun x => by simp [pointMass], by simp [pointMass]⟩ ?_
      rintro _ ⟨U, _, μ, qu, _, rfl⟩
      calc ∑ u, μ.pmf u * f₂ (qu u) ≤ ∑ u, μ.pmf u * M2 := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hM2 _) (μ.nonneg u)
        _ = M2 := by rw [← Finset.sum_mul, μ.sum_one, one_mul]
    linarith [hM1 q, h2]
  have hval_eq : (∑ u : Fin N, μstar.pmf u * (f₁ (qstar u) + ∑ v : Fin N, (νstar u).pmf v * f₂ (rstar u v))) = nestedEnv f₁ f₂ p := by
    apply le_antisymm
    · calc ∑ u : Fin N, μstar.pmf u * (f₁ (qstar u) + ∑ v : Fin N, (νstar u).pmf v * f₂ (rstar u v))
          ≤ ∑ u : Fin N, μstar.pmf u * (f₁ (qstar u) + concaveEnvelope f₂ (qstar u)) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
              (add_le_add_right (sum_le_concaveEnvelope f₂ hM2 (νstar u) (rstar u) (qstar u) (havg2 u)) _) (μstar.nonneg u)
        _ ≤ nestedEnv f₁ f₂ p := sum_le_concaveEnvelope (fun q => f₁ q + concaveEnvelope f₂ q) hM12 μstar qstar p havg1
    · dsimp only [nestedEnv]
      refine csSup_le ⟨f₁ p + concaveEnvelope f₂ p, Unit, inferInstance, pointMass (), fun _ => p,
          fun x => by simp [pointMass], by simp [pointMass]⟩ ?_
      rintro _ ⟨U, hFU, μ, q, havg, rfl⟩
      obtain ⟨μ', q', havg', hval'⟩ := caratheodory_reduce_finN μ q (fun r => f₁ r + concaveEnvelope f₂ r) p havg
      have hatt := fun u : Fin N => concaveEnvelope_linear_attained P a₂ (q' u)
      choose ν' r' havg2' hval2' using hatt
      let z' : Param := ((μ'.pmf, fun u => (q' u).pmf), (fun u => (ν' u).pmf, fun u v => (r' u v).pmf))
      have hz' : z' ∈ K2 :=
        ⟨μ'.nonneg, μ'.sum_one, fun u => (q' u).nonneg, fun u => (q' u).sum_one,
         havg',
         fun u => (ν' u).nonneg, fun u => (ν' u).sum_one,
         fun u v => (r' u v).nonneg, fun u v => (r' u v).sum_one,
         fun u x => (havg2' u x).symm⟩
      have hle : obj z' ≤ obj zstar := hzstar_max hz'
      have hobj' : obj z' = ∑ u : Fin N, μ'.pmf u * (f₁ (q' u) + concaveEnvelope f₂ (q' u)) :=
        Finset.sum_congr rfl fun u _ => congrArg _ (by
          change F₁ (q' u).pmf + ∑ v : Fin N, (ν' u).pmf v * F₂ (r' u v).pmf = f₁ (q' u) + concaveEnvelope f₂ (q' u)
          have h1 : F₁ (q' u).pmf = f₁ (q' u) := hF1_eq (q' u)
          have h2 : ∑ v : Fin N, (ν' u).pmf v * F₂ (r' u v).pmf = concaveEnvelope f₂ (q' u) := by
            rw [← hval2' u]; exact Finset.sum_congr rfl fun v _ => congrArg _ (hF2_eq (r' u v))
          rw [h1, h2])
      rw [hval', ← hobj', ← hobj_star]; exact hle
  -- Optimality comparison 1: (const, V*)
  have hcomp1 : f₁ p ≤ ∑ u : Fin N, μstar.pmf u * f₁ (qstar u) := by
    let μflat : ProbDist (Fin N × Fin N) :=
      { pmf := fun uv => μstar.pmf uv.1 * (νstar uv.1).pmf uv.2
        nonneg := fun uv => mul_nonneg (μstar.nonneg _) ((νstar _).nonneg _)
        sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, (νstar _).sum_one, mul_one]; exact μstar.sum_one }
    have havg_flat_p : ∀ x : X, p.pmf x = ∑ uv : Fin N × Fin N, μflat.pmf uv * (rstar uv.1 uv.2).pmf x := fun x => by
      rw [havg1 x, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [havg2 u x, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by dsimp [μflat]; ring
    obtain ⟨νc, rc, havgc_p, hvalc⟩ := caratheodory_reduce_finN μflat (fun uv => rstar uv.1 uv.2) f₂ p havg_flat_p
    let z1 : Param :=
      ((fun u => if u = ⟨0, hN_pos⟩ then 1 else 0, fun _ => p.pmf),
       (fun _ => νc.pmf, fun _ v => (rc v).pmf))
    have hz1 : z1 ∈ K2 :=
      ⟨fun u => by dsimp only [z1]; split_ifs; exact zero_le_one; exact le_rfl,
       by dsimp only [z1]; rw [Finset.sum_ite_eq']; simp,
       fun _ => p.nonneg, fun _ => p.sum_one,
       fun x => by dsimp only [z1]; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte],
       fun _ => νc.nonneg, fun _ => νc.sum_one,
       fun _ v => (rc v).nonneg, fun _ v => (rc v).sum_one, fun _ x => havgc_p x⟩
    have hle : obj z1 ≤ obj zstar := hzstar_max hz1
    have hobj1 : obj z1 = f₁ p + ∑ u : Fin N, μstar.pmf u * ∑ v : Fin N, (νstar u).pmf v * f₂ (rstar u v) := by
      dsimp only [obj, z1]; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hFp : F₁ p.pmf = f₁ p := hF1_eq p
      rw [hFp]; congr 1
      have h1 : ∑ v : Fin N, νc.pmf v * F₂ (rc v).pmf = ∑ uv : Fin N × Fin N, μflat.pmf uv * f₂ (rstar uv.1 uv.2) := by
        calc ∑ v : Fin N, νc.pmf v * F₂ (rc v).pmf
            = ∑ v : Fin N, νc.pmf v * f₂ (rc v) := Finset.sum_congr rfl fun v _ => congrArg _ (hF2_eq (rc v))
          _ = ∑ uv : Fin N × Fin N, μflat.pmf uv * f₂ (rstar uv.1 uv.2) := hvalc.symm
      rw [h1, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by dsimp [μflat]; ring
    rw [hobj1, hobj_star] at hle
    simp_rw [mul_add, Finset.sum_add_distrib] at hle; linarith
  -- Optimality comparison 2: (U*, U*)
  have hcomp2 : (∑ u : Fin N, μstar.pmf u * f₂ (qstar u)) ≤
      ∑ u : Fin N, μstar.pmf u * ∑ v : Fin N, (νstar u).pmf v * f₂ (rstar u v) := by
    let z2 : Param :=
      ((μstar.pmf, fun u => (qstar u).pmf),
       (fun _ v => if v = ⟨0, hN_pos⟩ then 1 else 0, fun u _ => (qstar u).pmf))
    have hz2 : z2 ∈ K2 :=
      ⟨μstar.nonneg, μstar.sum_one, fun u => (qstar u).nonneg, fun u => (qstar u).sum_one,
       fun x => (havg1 x).symm,
       fun _ v => by dsimp only [z2]; split_ifs; exact zero_le_one; exact le_rfl,
       fun _ => by dsimp only [z2]; rw [Finset.sum_ite_eq']; simp,
       fun u _ => (qstar u).nonneg, fun u _ => (qstar u).sum_one,
       fun u x => by dsimp only [z2]; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]⟩
    have hle : obj z2 ≤ obj zstar := hzstar_max hz2
    have hobj2 : obj z2 = ∑ u : Fin N, μstar.pmf u * (f₁ (qstar u) + f₂ (qstar u)) := by
      refine Finset.sum_congr rfl fun u _ => congrArg _ (by
        dsimp only [z2]; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact congrArg₂ (· + ·) (hF1_eq (qstar u)) (hF2_eq (qstar u)))
    rw [hobj2, hobj_star] at hle
    simp_rw [mul_add, Finset.sum_add_distrib] at hle; linarith
  -- Optimality comparison 3: (V*, V*)
  have hcomp3 : (∑ u : Fin N, μstar.pmf u * ∑ v : Fin N, (νstar u).pmf v * f₁ (rstar u v)) ≤
      ∑ u : Fin N, μstar.pmf u * f₁ (qstar u) := by
    let μflat : ProbDist (Fin N × Fin N) :=
      { pmf := fun uv => μstar.pmf uv.1 * (νstar uv.1).pmf uv.2
        nonneg := fun uv => mul_nonneg (μstar.nonneg _) ((νstar _).nonneg _)
        sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, (νstar _).sum_one, mul_one]; exact μstar.sum_one }
    have havg_flat_p : ∀ x : X, p.pmf x = ∑ uv : Fin N × Fin N, μflat.pmf uv * (rstar uv.1 uv.2).pmf x := fun x => by
      rw [havg1 x, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [havg2 u x, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by dsimp [μflat]; ring
    obtain ⟨μc, rc, havgc_p, hvalc⟩ := caratheodory_reduce_finN μflat (fun uv => rstar uv.1 uv.2) (fun q => f₁ q + f₂ q) p havg_flat_p
    let z3 : Param :=
      ((μc.pmf, fun u => (rc u).pmf),
       (fun _ v => if v = ⟨0, hN_pos⟩ then 1 else 0, fun u _ => (rc u).pmf))
    have hz3 : z3 ∈ K2 :=
      ⟨μc.nonneg, μc.sum_one, fun u => (rc u).nonneg, fun u => (rc u).sum_one, havgc_p,
       fun _ v => by dsimp only [z3]; split_ifs; exact zero_le_one; exact le_rfl,
       fun _ => by dsimp only [z3]; rw [Finset.sum_ite_eq']; simp,
       fun u _ => (rc u).nonneg, fun u _ => (rc u).sum_one,
       fun u x => by dsimp only [z3]; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]⟩
    have hle : obj z3 ≤ obj zstar := hzstar_max hz3
    have hobj3 : obj z3 = ∑ u : Fin N, μstar.pmf u * ∑ v : Fin N, (νstar u).pmf v * (f₁ (rstar u v) + f₂ (rstar u v)) := by
      have h1 : obj z3 = ∑ u : Fin N, μc.pmf u * (f₁ (rc u) + f₂ (rc u)) := by
        refine Finset.sum_congr rfl fun u _ => congrArg _ (by
          dsimp only [z3]; simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          exact congrArg₂ (· + ·) (hF1_eq (rc u)) (hF2_eq (rc u)))
      rw [h1, ← hvalc, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by dsimp [μflat]; ring
    rw [hobj3, hobj_star] at hle
    simp_rw [mul_add, Finset.sum_add_distrib] at hle
    simp_rw [mul_add, Finset.sum_add_distrib] at hle
    linarith
  exact ⟨μstar, qstar, νstar, rstar, havg1, havg2, hval_eq, hcomp1, hcomp2, hcomp3⟩

/-! ### 3. Turning Single / Nested Posterior Mixtures into `Rm P 1` and `Rm P 2` Chains -/

/-- Given a 1-level mixture `(μ, q)` of `P.fst` on `U` (`|U| = N`), build a `NestedChain P 1`
    with `C.U 0 = U` whose stage 1 has `H(X | U_1) = ∑ u, μ u * H(q u)` and
    `H(Y_j | U_1) = ∑ u, μ u * H(q u W_j)`. -/
lemma mixture_to_NestedChain1 {m : ℕ} {X U : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype U] [Nonempty U] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    (μ : ProbDist U) (q : U → ProbDist X)
    (havg : ∀ x : X, P.fst.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) :
    ∃ C : NestedChain P 1,
      Fintype.card (C.U 0) = Fintype.card U ∧
      condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) = ∑ u : U, μ.pmf u * shannonEntropy (q u) ∧
      (∀ j : Fin m, condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) =
        ∑ u : U, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P j))) := by
  classical
  obtain ⟨Q, hH_X, hH_Y⟩ := exists_source_channel_of_convex_decomp P μ.pmf μ.nonneg μ.sum_one q (fun x => (havg x).symm)
  let Q1 : Channel X (Fin 1 → U) := fun x => (Q x).map (fun u _ => u)
  let joint1 := coupleAux P Q1
  let C : NestedChain P 1 :=
    { U := fun _ => U, instFin := fun _ => inferInstance, joint := joint1
      margXY := coupleAux_marg P Q1
      markovY := by
        have hmap : joint1.map (fun t => (t.1, t.2.1, t.2.2)) = joint1 := by
          apply ProbDist.ext_pmf; funext t; dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single t]
          · simp
          · intro a _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmap]; exact coupleAux_isMarkovChain P Q1
      markovStep := fun s => by
        unfold IsMarkovChain
        haveI : Subsingleton (∀ k : {k : Fin 1 // k.1 < s.1}, U) :=
          ⟨fun f g => funext fun ⟨k, hk⟩ => False.elim (by have := k.2; have := s.2; omega)⟩
        rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        have hz : ∀ {β : Type} [Fintype β] (D : ProbDist ((∀ k : {k : Fin 1 // k.1 < s.1}, U) × β)), condEntropy D = 0 := fun D => by
          apply le_antisymm _ (condEntropy_nonneg D)
          calc condEntropy D ≤ shannonEntropy D.fst := condEntropy_le_shannonEntropy D
            _ ≤ log2 (Fintype.card (∀ k : {k : Fin 1 // k.1 < s.1}, U) : ℝ) := shannonEntropy_le_log2_card _
            _ ≤ log2 1 := by
              have hc : Fintype.card (∀ k : {k : Fin 1 // k.1 < s.1}, U) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
              have hpos : 0 < (Fintype.card (∀ k : {k : Fin 1 // k.1 < s.1}, U) : ℝ) :=
                Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun _ => Classical.arbitrary U⟩)
              unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log hpos (by exact_mod_cast hc)) (Real.log_pos (by norm_num)).le
            _ = 0 := by simp [log2]
        rw [hz, hz, sub_self] }
  have hst1 : ∀ {Ω : Type} [Fintype Ω] (g : X × (∀ j : Fin m, Y j) → Ω),
      condEntropy (C.joint.map (fun t => (g t.2, C.stageVal 1 t))) =
      condEntropy ((coupleAux P Q).map (fun t => (g t.2, t.1))) := fun g => by
    let eU : C.stageType 1 ≃ U := Equiv.cast (by unfold NestedChain.stageType C; simp)
    have hv_all : ∀ (f : Fin 1 → U) (xy : X × (∀ j : Fin m, Y j)), eU (C.stageVal 1 (f, xy)) = f 0 := fun f xy => by
      apply eq_of_heq
      dsimp only [eU, Equiv.cast_apply]
      refine (cast_heq _ _).trans ?_
      unfold NestedChain.stageVal
      rw [dif_neg (by decide)]
      dsimp only [eq_mpr_eq_cast, id_eq]
      refine (cast_heq _ _).trans ?_
      split_ifs with h1
      · exact cast_heq _ _
      · exfalso; exact h1 (by decide)
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (g t.2, C.stageVal 1 t))) (Equiv.refl _) eU
    rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
    congr 1; apply ProbDist.ext_pmf; funext ⟨ω, u0⟩
    change (joint1.map (fun t => (g t.2, eU (C.stageVal 1 t)))).pmf (ω, u0) =
      ((coupleAux P Q).map (fun t => (g t.2, t.1))).pmf (ω, u0)
    dsimp only [ProbDist.map, joint1, coupleAux, Q1]
    let e1 : (Fin 1 → U) ≃ U :=
      { toFun := fun f => f 0, invFun := fun u _ => u
        left_inv := fun f => funext fun i => by fin_cases i; rfl, right_inv := fun _ => rfl }
    rw [Fintype.sum_prod_type, Fintype.sum_equiv e1 _ (fun u => ∑ xy : X × (∀ j : Fin m, Y j),
      if (g xy, u) = (ω, u0) then P.pmf xy * (Q xy.1).pmf u else 0) (fun f => by
        refine Finset.sum_congr rfl fun xy _ => ?_
        have hq : (∑ u' : U, if (fun _ : Fin 1 => u') = f then (Q xy.1).pmf u' else 0) = (Q xy.1).pmf (f 0) := by
          rw [Finset.sum_eq_single (f 0)]
          · have hf : (fun _ : Fin 1 => f 0) = f := funext fun i => by fin_cases i; rfl
            simp [hf]
          · intro u' _ hne; simp [show (fun _ : Fin 1 => u') ≠ f from fun h => hne (congrFun h 0)]
          · intro h; exact absurd (Finset.mem_univ _) h
        dsimp only [e1, Equiv.coe_fn_mk]
        simp only [hv_all f xy]
        by_cases h : (g xy, f 0) = (ω, u0)
        · simp only [h, ↓reduceIte]
          congr 1
          convert hq
        · simp only [h, ↓reduceIte])]
    symm; rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun xy _ => ?_
    by_cases h : (g xy, u) = (ω, u0)
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
  exact ⟨C, rfl, (hst1 Prod.fst).trans hH_X, fun j => (hst1 (fun p => p.2 j)).trans (hH_Y j)⟩

set_option maxHeartbeats 400000 in
/-- Given a 2-level mixture `(μ, q, ν, r)` of `P.fst` on `U` and `U × V`, build a `NestedChain P 2`
    with `C.U 0 = U`, `C.U 1 = U × V`, whose stage 1 has posteriors `q u` and stage 2 has posteriors `r u v`. -/
lemma mixture_to_NestedChain2 {m : ℕ} {X U V : Type} {Y : Fin m → Type}
    [Fintype X] [Fintype U] [Nonempty U] [Fintype V] [Nonempty V] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    (μ : ProbDist U) (q : U → ProbDist X)
    (ν : U → ProbDist V) (r : U → V → ProbDist X)
    (havg1 : ∀ x : X, P.fst.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x)
    (havg2 : ∀ (u : U) (x : X), (q u).pmf x = ∑ v : V, (ν u).pmf v * (r u v).pmf x) :
    ∃ C : NestedChain P 2,
      Fintype.card (C.U 0) = Fintype.card U ∧
      Fintype.card (C.U 1) = Fintype.card U * Fintype.card V ∧
      condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) = ∑ u : U, μ.pmf u * shannonEntropy (q u) ∧
      condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) =
        ∑ u : U, μ.pmf u * ∑ v : V, (ν u).pmf v * shannonEntropy (r u v) ∧
      (∀ j : Fin m, condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t))) =
        ∑ u : U, μ.pmf u * shannonEntropy (pushforward (q u) (sourceChannel P j))) ∧
      (∀ j : Fin m, condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t))) =
        ∑ u : U, μ.pmf u * ∑ v : V, (ν u).pmf v * shannonEntropy (pushforward (r u v) (sourceChannel P j))) := by
  classical
  let μflat : ProbDist (U × V) :=
    { pmf := fun uv => μ.pmf uv.1 * (ν uv.1).pmf uv.2
      nonneg := fun uv => mul_nonneg (μ.nonneg _) ((ν _).nonneg _)
      sum_one := by rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, (ν _).sum_one, mul_one]; exact μ.sum_one }
  have havg_flat : ∀ x : X, ∑ uv : U × V, μflat.pmf uv * (r uv.1 uv.2).pmf x = P.fst.pmf x := fun x => by
    rw [havg1 x, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [havg2 u x, Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by dsimp [μflat]; ring
  let u0 : U := Classical.arbitrary U
  let v0 : V := Classical.arbitrary V
  let Qflat : Channel X (U × V) := fun x =>
    if h : 0 < P.fst.pmf x then
      { pmf := fun uv => μflat.pmf uv * (r uv.1 uv.2).pmf x / P.fst.pmf x
        nonneg := fun uv => div_nonneg (mul_nonneg (μflat.nonneg uv) ((r uv.1 uv.2).nonneg x)) h.le
        sum_one := by rw [← Finset.sum_div, havg_flat x, div_self h.ne'] }
    else
      { pmf := fun uv => if uv = (u0, v0) then 1 else 0
        nonneg := fun uv => by split_ifs; exact zero_le_one; exact le_rfl
        sum_one := by
          rw [Finset.sum_eq_single (u0, v0)]
          · simp
          · intro a _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h }
  have hQflat_joint : ∀ (x : X) (uv : U × V), P.fst.pmf x * (Qflat x).pmf uv = μflat.pmf uv * (r uv.1 uv.2).pmf x := fun x uv => by
    dsimp only [Qflat]
    by_cases h : 0 < P.fst.pmf x
    · rw [dif_pos h]; dsimp only; field_simp [h.ne']
    · rw [dif_neg h]
      have hx0 : P.fst.pmf x = 0 := le_antisymm (not_lt.mp h) (P.fst.nonneg x)
      have hle : μflat.pmf uv * (r uv.1 uv.2).pmf x ≤ P.fst.pmf x := by
        rw [← havg_flat x]
        exact Finset.single_le_sum (fun uv' _ => mul_nonneg (μflat.nonneg uv') ((r uv'.1 uv'.2).nonneg x)) (Finset.mem_univ uv)
      have h0 : μflat.pmf uv * (r uv.1 uv.2).pmf x = 0 :=
        le_antisymm (by linarith) (mul_nonneg (μflat.nonneg uv) ((r uv.1 uv.2).nonneg x))
      dsimp only; rw [hx0, zero_mul, h0]
  -- Build Uty : Fin 2 → Type with Uty 0 = U, Uty 1 = U × V, and lift (u, v) ↦ (u, (u, v))!
  let Uty : Fin 2 → Type := fun s => if s.1 = 0 then U else U × V
  haveI : ∀ s, Fintype (Uty s) := fun s => by dsimp only [Uty]; split_ifs <;> infer_instance
  let liftUV : (U × V) → (∀ s : Fin 2, Uty s) := fun uv s =>
    if h : s.1 = 0 then (by dsimp only [Uty]; rw [if_pos h]; exact uv.1)
    else (by dsimp only [Uty]; rw [if_neg h]; exact uv)
  let Qchain : Channel X (∀ s : Fin 2, Uty s) := fun x => (Qflat x).map liftUV
  let joint2 := coupleAux P Qchain
  -- Note: U_0 = Prod.fst (U_1) is deterministic given U_1, so U_0 - U_1 - X is trivially Markov!
  let C : NestedChain P 2 :=
    { U := Uty, instFin := inferInstance, joint := joint2
      margXY := coupleAux_marg P Qchain
      markovY := by
        have hmap : joint2.map (fun t => (t.1, t.2.1, t.2.2)) = joint2 := by
          apply ProbDist.ext_pmf; funext t; dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single t]
          · simp
          · intro a _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hmap]; exact coupleAux_isMarkovChain P Qchain
      markovStep := fun s => by
        unfold IsMarkovChain
        fin_cases s
        · haveI : Subsingleton (∀ k : {k : Fin 2 // k.1 < 0}, Uty k.1) :=
            ⟨fun f g => funext fun ⟨k, hk⟩ => False.elim (by omega)⟩
          haveI : Nonempty (∀ k : {k : Fin 2 // k.1 < 0}, Uty k.1) :=
            ⟨fun ⟨_, hk⟩ => False.elim (by omega)⟩
          rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          have hz : ∀ {β : Type} [Fintype β] (D : ProbDist ((∀ k : {k : Fin 2 // k.1 < 0}, Uty k.1) × β)), condEntropy D = 0 := fun D => by
            apply le_antisymm _ (condEntropy_nonneg D)
            calc condEntropy D ≤ shannonEntropy D.fst := condEntropy_le_shannonEntropy D
              _ ≤ log2 (Fintype.card (∀ k : {k : Fin 2 // k.1 < 0}, Uty k.1) : ℝ) := shannonEntropy_le_log2_card _
              _ ≤ log2 1 := by
                have hc : Fintype.card (∀ k : {k : Fin 2 // k.1 < 0}, Uty k.1) ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr inferInstance
                have hpos : 0 < (Fintype.card (∀ k : {k : Fin 2 // k.1 < 0}, Uty k.1) : ℝ) :=
                  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨fun ⟨_, hk⟩ => False.elim (by omega)⟩)
                unfold log2; exact div_le_div_of_nonneg_right (Real.log_le_log hpos (by exact_mod_cast hc)) (Real.log_pos (by norm_num)).le
              _ = 0 := by simp [log2]
          rw [hz, hz, sub_self]
        · -- s = 1: U_0 is a deterministic function of U_1 = (u, v), so H(U_0 | U_1) = 0!
          rw [InfoTheory.Bridge.map_comp_eq, condMutualInfo_eq_condEntropy_sub',
            InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
          have h0 : condEntropy (joint2.map (fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1))) = 0 := by
            let e0 : (∀ k : {k : Fin 2 // k.1 < 1}, Uty k.1) ≃ U :=
              { toFun := fun f => f ⟨0, by decide⟩
                invFun := fun u ⟨k, hk⟩ => (show U = Uty k by have : k = 0 := Fin.ext (by omega); subst this; rfl) ▸ u
                left_inv := fun f => funext fun ⟨k, hk⟩ => by have : k = 0 := Fin.ext (by omega); subst this; rfl
                right_inv := fun _ => rfl }
            let e1 : Uty 1 ≃ (U × V) := Equiv.cast (by dsimp only [Uty]; simp)
            have h := condEntropy_map_prodCongr (joint2.map (fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1))) e0 e1
            rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
            have hdet : joint2.map ((fun p => (e0 p.1, e1 p.2)) ∘ fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1)) =
                ((coupleAux P Qflat).map Prod.fst).map (fun uv => (uv.1, uv)) := by
              apply ProbDist.ext_pmf; funext ⟨u0, uv0⟩
              dsimp only [ProbDist.map, joint2, coupleAux, Qchain, Function.comp_apply]
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              trans ∑ xy : X × (∀ j : Fin m, Y j), ∑ uv : U × V, if (uv.1, uv) = (u0, uv0) then P.pmf xy * (Qflat xy.1).pmf uv else 0
              · refine Finset.sum_congr rfl fun xy _ => ?_
                trans ∑ w : ∀ s : Fin 2, Uty s, ∑ uv : U × V,
                    if liftUV uv = w then (if (e0 (fun k : {k : Fin 2 // k.1 < 1} => w k.1), e1 (w 1)) = (u0, uv0) then P.pmf xy * (Qflat xy.1).pmf uv else 0) else 0
                · refine Finset.sum_congr rfl fun w _ => ?_
                  by_cases h1 : (e0 (fun k : {k : Fin 2 // k.1 < 1} => w k.1), e1 (w 1)) = (u0, uv0)
                  · simp only [h1, ↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun uv _ => by split_ifs <;> simp
                  · simp only [h1, ↓reduceIte]; exact (Finset.sum_eq_zero fun uv _ => by split_ifs <;> rfl).symm
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun uv _ => ?_
                  rw [Finset.sum_eq_single (liftUV uv)]
                  · simp only [↓reduceIte]
                    have he0 : e0 (fun k : {k : Fin 2 // k.1 < 1} => liftUV uv k.1) = uv.1 := by dsimp only [e0, liftUV]; simp
                    have he1 : e1 (liftUV uv 1) = uv := by dsimp only [e1, liftUV]; simp
                    rw [he0, he1]
                  · intro w _ hne; exact if_neg (Ne.symm hne)
                  · intro h; exact absurd (Finset.mem_univ _) h
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun uv _ => ?_
                by_cases huv : (uv.1, uv) = (u0, uv0)
                · simp only [huv, ↓reduceIte]
                  symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single uv]
                  · refine Finset.sum_congr rfl fun _ _ => by simp
                  · intro uv' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · simp only [huv, ↓reduceIte, Finset.sum_const_zero]
            rw [hdet]; unfold condEntropy
            have hs := InfoTheory.Bridge.shannonEntropy_map_injective ((coupleAux P Qflat).map Prod.fst)
              (f := fun uv : U × V => (uv.1, uv)) (fun _ _ h => (Prod.mk.inj h).2)
            have hsd : (((coupleAux P Qflat).map Prod.fst).map (fun uv : U × V => (uv.1, uv))).snd =
                (coupleAux P Qflat).map Prod.fst := by
              rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; exact map_id_eq _
            rw [hs, hsd, sub_self]
          have h1 : condEntropy (joint2.map (fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1)))) = 0 := by
            apply le_antisymm _ (condEntropy_nonneg _)
            have hle := InfoTheory.Bridge.condEntropy_le_map_right
              (joint2.map (fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1)))) Prod.snd
            rw [InfoTheory.Bridge.map_comp_eq] at hle
            have hle' : condEntropy (joint2.map (fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1)))) ≤
                condEntropy (joint2.map (fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1))) := hle
            linarith
          have h1eq : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
          change condEntropy (joint2.map (fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), t.1 1))) -
            condEntropy (joint2.map (fun t => ((fun k : {k : Fin 2 // k.1 < 1} => t.1 k.1), (((fun k : {k : Fin 2 // 1 < k.1} => t.1 k.1), t.2.1), t.1 1)))) = 0
          rw [h0, h1, sub_self] }
  -- Stage 2 matches Qflat, and Stage 1 matches Q1(x) = (Qflat x).map Prod.fst which has posteriors (μ, q)!
  have hst2 : ∀ {Ω : Type} [Fintype Ω] (g : X × (∀ j : Fin m, Y j) → Ω),
      condEntropy (C.joint.map (fun t => (g t.2, C.stageVal 2 t))) =
      condEntropy ((coupleAux P Qflat).map (fun t => (g t.2, t.1))) := fun g => by
    let e2 : C.stageType 2 ≃ (U × V) := Equiv.cast (by unfold NestedChain.stageType C Uty; simp)
    have heq2 : ∀ (uv : U × V) (xy : X × (∀ j : Fin m, Y j)), e2 (C.stageVal 2 (liftUV uv, xy)) = uv := fun uv xy => by
      apply eq_of_heq
      dsimp only [e2, Equiv.cast_apply]
      refine (cast_heq _ _).trans ?_
      unfold NestedChain.stageVal
      rw [dif_neg (by decide)]
      dsimp only [eq_mpr_eq_cast, id_eq]
      refine (cast_heq _ _).trans ?_
      split_ifs with h1
      · refine (cast_heq _ _).trans ?_
        dsimp only [liftUV]
        rw [dif_neg (by decide)]
        dsimp only [id_eq, eq_mpr_eq_cast]
        exact cast_heq _ _
      · exfalso; exact h1 (by decide)
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (g t.2, C.stageVal 2 t))) (Equiv.refl _) e2
    rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
    congr 1; apply ProbDist.ext_pmf; funext ⟨ω, uv0⟩
    change (joint2.map (fun t => (g t.2, e2 (C.stageVal 2 t)))).pmf (ω, uv0) =
      ((coupleAux P Qflat).map (fun t => (g t.2, t.1))).pmf (ω, uv0)
    dsimp only [ProbDist.map, joint2, coupleAux, Qchain]
    rw [Fintype.sum_prod_type, Finset.sum_comm]; symm; rw [Fintype.sum_prod_type, Finset.sum_comm]; symm
    refine Finset.sum_congr rfl fun xy _ => ?_
    trans ∑ w : ∀ s : Fin 2, Uty s, ∑ uv : U × V,
        if liftUV uv = w then (if (g xy, e2 (C.stageVal 2 (w, xy))) = (ω, uv0) then P.pmf xy * (Qflat xy.1).pmf uv else 0) else 0
    · refine Finset.sum_congr rfl fun w _ => ?_
      by_cases h1 : (g xy, e2 (C.stageVal 2 (w, xy))) = (ω, uv0)
      · rw [if_pos h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun uv _ => ?_
        by_cases hl : liftUV uv = w
        · rw [if_pos hl, if_pos hl, if_pos h1]
        · rw [if_neg hl, if_neg hl, mul_zero]
      · rw [if_neg h1]; symm; refine Finset.sum_eq_zero fun uv _ => ?_
        by_cases hl : liftUV uv = w
        · rw [if_pos hl, if_neg h1]
        · rw [if_neg hl]
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun uv _ => ?_
      rw [Finset.sum_eq_single (liftUV uv)]
      · simp only [↓reduceIte, heq2 uv xy]
      · intro w _ hne; exact if_neg (Ne.symm hne)
      · intro h; exact absurd (Finset.mem_univ _) h
  let Q1 : Channel X U := fun x => (Qflat x).map Prod.fst
  have hst1 : ∀ {Ω : Type} [Fintype Ω] (g : X × (∀ j : Fin m, Y j) → Ω),
      condEntropy (C.joint.map (fun t => (g t.2, C.stageVal 1 t))) =
      condEntropy ((coupleAux P Q1).map (fun t => (g t.2, t.1))) := fun g => by
    let e1 : C.stageType 1 ≃ U := Equiv.cast (by unfold NestedChain.stageType C Uty; simp)
    have heq1 : ∀ (uv : U × V) (xy : X × (∀ j : Fin m, Y j)), e1 (C.stageVal 1 (liftUV uv, xy)) = uv.1 := fun uv xy => by
      apply eq_of_heq
      dsimp only [e1, Equiv.cast_apply]
      refine (cast_heq _ _).trans ?_
      unfold NestedChain.stageVal
      rw [dif_neg (by decide)]
      dsimp only [eq_mpr_eq_cast, id_eq]
      refine (cast_heq _ _).trans ?_
      split_ifs with h1
      · refine (cast_heq _ _).trans ?_
        dsimp only [liftUV]
        rw [dif_pos (by decide)]
        dsimp only [id_eq, eq_mpr_eq_cast]
        exact cast_heq _ _
      · exfalso; exact h1 (by decide)
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (g t.2, C.stageVal 1 t))) (Equiv.refl _) e1
    rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
    congr 1; apply ProbDist.ext_pmf; funext ⟨ω, u0⟩
    change (joint2.map (fun t => (g t.2, e1 (C.stageVal 1 t)))).pmf (ω, u0) =
      ((coupleAux P Q1).map (fun t => (g t.2, t.1))).pmf (ω, u0)
    dsimp only [ProbDist.map, joint2, coupleAux, Qchain, Q1]
    rw [Fintype.sum_prod_type, Finset.sum_comm]; symm; rw [Fintype.sum_prod_type, Finset.sum_comm]; symm
    refine Finset.sum_congr rfl fun xy _ => ?_
    trans ∑ uv : U × V, if (g xy, uv.1) = (ω, u0) then P.pmf xy * (Qflat xy.1).pmf uv else 0
    · trans ∑ w : ∀ s : Fin 2, Uty s, ∑ uv : U × V,
          if liftUV uv = w then (if (g xy, e1 (C.stageVal 1 (w, xy))) = (ω, u0) then P.pmf xy * (Qflat xy.1).pmf uv else 0) else 0
      · refine Finset.sum_congr rfl fun w _ => ?_
        by_cases h1 : (g xy, e1 (C.stageVal 1 (w, xy))) = (ω, u0)
        · rw [if_pos h1, Finset.mul_sum]; refine Finset.sum_congr rfl fun uv _ => ?_
          by_cases hl : liftUV uv = w
          · rw [if_pos hl, if_pos hl, if_pos h1]
          · rw [if_neg hl, if_neg hl, mul_zero]
        · rw [if_neg h1]; symm; refine Finset.sum_eq_zero fun uv _ => ?_
          by_cases hl : liftUV uv = w
          · rw [if_pos hl, if_neg h1]
          · rw [if_neg hl]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun uv _ => ?_
        rw [Finset.sum_eq_single (liftUV uv)]
        · rw [if_pos rfl, heq1 uv xy]
        · intro w _ hne; exact if_neg (Ne.symm hne)
        · intro h; exact absurd (Finset.mem_univ _) h
    · symm; rw [Finset.sum_eq_single u0]
      · by_cases hg : g xy = ω
        · simp only [hg, ↓reduceIte, Finset.mul_sum]; refine Finset.sum_congr rfl fun uv _ => by by_cases hu : uv.1 = u0 <;> simp [hu]
        · simp only [hg, ↓reduceIte, Prod.mk.injEq, false_and, Finset.sum_const_zero]
      · intro u' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Use source_posterior_decomp on Qflat and Q1 to read off H(X|U,V), H(Y_j|U,V), H(X|U), H(Y_j|U)!
  have hdecomp_of_joint : ∀ {A : Type} [Fintype A] (QA : Channel X A) (μA : ProbDist A) (qA : A → ProbDist X),
      (∀ (x : X) (a : A), P.fst.pmf x * (QA x).pmf a = μA.pmf a * (qA a).pmf x) →
      condEntropy ((coupleAux P QA).map (fun t => (t.2.1, t.1))) = ∑ a : A, μA.pmf a * shannonEntropy (qA a) ∧
      (∀ j : Fin m, condEntropy ((coupleAux P QA).map (fun t => (t.2.2 j, t.1))) =
        ∑ a : A, μA.pmf a * shannonEntropy (pushforward (qA a) (sourceChannel P j))) := by
    intro A _ QA μA qA hJ
    have hneg_mul : ∀ (c p : ℝ), 0 ≤ c → 0 ≤ p → negPLogP (c * p) = c * negPLogP p + p * negPLogP c := fun c p hc hp => by
      by_cases hc0 : c = 0
      · subst hc0; simp [negPLogP]
      · by_cases hp0 : p = 0
        · subst hp0; simp [negPLogP]
        · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
          have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
          unfold negPLogP log2
          rw [if_neg (not_le.mpr (mul_pos hc_pos hp_pos)), if_neg (not_le.mpr hp_pos),
            if_neg (not_le.mpr hc_pos), Real.log_mul hc0 hp0]
          ring
    have hcond_gen : ∀ {Ω : Type} [Fintype Ω] (D : ProbDist (Ω × A)) (rA : A → ProbDist Ω),
        (∀ ω a, D.pmf (ω, a) = μA.pmf a * (rA a).pmf ω) →
        condEntropy D = ∑ a : A, μA.pmf a * shannonEntropy (rA a) := by
      intro Ω _ D rA hD
      have hsnd : ∀ a : A, D.snd.pmf a = μA.pmf a := fun a => by
        dsimp only [ProbDist.snd]; simp_rw [hD, ← Finset.mul_sum, (rA a).sum_one, mul_one]
      unfold condEntropy shannonEntropy
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [hD, hsnd]
      have hterm : ∀ a : A, (∑ ω : Ω, negPLogP (μA.pmf a * (rA a).pmf ω)) - negPLogP (μA.pmf a) =
          μA.pmf a * ∑ ω : Ω, negPLogP ((rA a).pmf ω) := fun a => by
        have h1 : ∀ ω : Ω, negPLogP (μA.pmf a * (rA a).pmf ω) =
            μA.pmf a * negPLogP ((rA a).pmf ω) + (rA a).pmf ω * negPLogP (μA.pmf a) := fun ω =>
          hneg_mul (μA.pmf a) ((rA a).pmf ω) (μA.nonneg a) ((rA a).nonneg ω)
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, (rA a).sum_one, one_mul]; ring
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => hterm a
    refine ⟨hcond_gen _ qA fun x a => ?_, fun j => hcond_gen _ (fun a => pushforward (qA a) (sourceChannel P j)) fun y a => ?_⟩
    · dsimp only [ProbDist.map, coupleAux]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
        · simp only [↓reduceIte, ← Finset.sum_mul]; exact hJ x a
        · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · dsimp only [ProbDist.map, coupleAux, pushforward, ProbDist.snd, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
      · rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hj := congrArg (fun d => d.pmf (x, y)) (sourceChannel_joint P j)
        dsimp only [jointOfChannel, ProbDist.map] at hj
        have hsum_y : ∑ ys : ∀ j' : Fin m, Y j', (if ys j = y then P.pmf (x, ys) else 0) =
            P.fst.pmf x * (sourceChannel P j x).pmf y := by
          rw [← hj, Fintype.sum_prod_type, Finset.sum_eq_single x]
          · refine Finset.sum_congr rfl fun ys _ => by simp
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        trans (∑ ys : ∀ j' : Fin m, Y j', if ys j = y then P.pmf (x, ys) else 0) * (QA x).pmf a
        · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun ys _ => by by_cases h : ys j = y <;> simp [h]
        · rw [hsum_y, mul_assoc, mul_comm ((sourceChannel P j x).pmf y), ← mul_assoc, hJ x a]; ring
      · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hQ1_joint : ∀ (x : X) (u : U), P.fst.pmf x * (Q1 x).pmf u = μ.pmf u * (q u).pmf x := fun x u => by
    dsimp only [Q1, ProbDist.map]; rw [Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_eq_single u]
    · simp only [↓reduceIte, hQflat_joint, havg2 u x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by dsimp [μflat]; ring
    · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 := hdecomp_of_joint Qflat μflat (fun uv => r uv.1 uv.2) hQflat_joint
  have h1 := hdecomp_of_joint Q1 μ q hQ1_joint
  refine ⟨C, by simp [C, Uty], by simp [C, Uty, Fintype.card_prod],
    (hst1 Prod.fst).trans h1.1, ?_, fun j => (hst1 (fun p => p.2 j)).trans (h1.2 j), fun j => ?_⟩
  · rw [hst2 Prod.fst, h2.1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by dsimp [μflat]; ring
  · rw [hst2 (fun p => p.2 j), h2.2 j, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by dsimp [μflat]; ring

/-! ### 4. Closure of `RmBounded P m B` under `binningClamp` (`B_t`) -/

/-- `RmBounded P m B` is closed under the parallel-binning clamp `binningClamp P v t`
    for all `0 ≤ t ≤ v 0`: simply replace `c s` by `min (c s) (c (m+1) - t)`. -/
lemma binningClamp_mem_RmBounded {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) {m B : ℕ}
    {v : Fin (k + 1) → ℝ} (hv : v ∈ RmBounded P m B)
    {t : ℝ} (ht0 : 0 ≤ t) (htv : t ≤ v 0) :
    binningClamp P t v ∈ RmBounded P m B := by
  rcases hv with ⟨C, c, hcard, hfeas, rfl⟩
  let c' : Fin (m + 2) → ℝ := fun s => min (c s) t
  have hfeas' : C.FeasibleCosts c' := by
    refine ⟨by dsimp [c']; rw [hfeas.1, min_eq_left ht0], fun s => ?_⟩
    have hs := hfeas.2 s
    dsimp only [c']
    constructor
    · exact sub_nonneg.mpr (min_le_min_right t (by linarith [hs.1]))
    · rcases le_total (c s.castSucc) t with h1 | h1 <;> rcases le_total (c s.succ) t with h2 | h2
      · rw [min_eq_left h1, min_eq_left h2]; exact hs.2
      · rw [min_eq_left h1, min_eq_right h2]; linarith [hs.2]
      · rw [min_eq_right h1, min_eq_left h2]; linarith [hs.1, hs.2]
      · rw [min_eq_right h1, min_eq_right h2, sub_self]; linarith [hs.1, hs.2]
  -- Helper: H(Y_j | U_s) ≥ H(Y_j | X) for every stage s, with equality at s = m + 1!
  have hHY_ge : ∀ (j : Fin k) (s : Fin (m + 2)),
      sourceHYGivenX P j ≤ condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) := by
    intro j s
    have h1 : condEntropy (C.joint.map (fun t => (t.2.2 j, (C.stageVal s t, t.2.1)))) ≤
        condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) := by
      have hle := InfoTheory.Bridge.condEntropy_le_map_right
        (C.joint.map (fun t => (t.2.2 j, (C.stageVal s t, t.2.1)))) Prod.fst
      rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle
    have h2 : condEntropy (C.joint.map (fun t => (t.2.2 j, (t.1, t.2.1)))) ≤
        condEntropy (C.joint.map (fun t => (t.2.2 j, (C.stageVal s t, t.2.1)))) := by
      let projStage : ((∀ i : Fin m, C.U i) × X) → C.stageType s × X := fun p =>
        (if h0 : s.1 = 0 then (by unfold NestedChain.stageType; rw [dif_pos h0]; exact ())
         else if hm : s.1 ≤ m then (by unfold NestedChain.stageType; rw [dif_neg h0, dif_pos hm]; exact p.1 ⟨s.1 - 1, by omega⟩)
         else (by unfold NestedChain.stageType; rw [dif_neg h0, dif_neg hm]; exact p.2), p.2)
      have hle := InfoTheory.Bridge.condEntropy_le_map_right
        (C.joint.map (fun t => (t.2.2 j, (t.1, t.2.1)))) projStage
      have hpeq : (C.joint.map (fun t => (t.2.2 j, (t.1, t.2.1)))).map (Prod.map id projStage) =
          C.joint.map (fun t => (t.2.2 j, (C.stageVal s t, t.2.1))) := by
        rw [InfoTheory.Bridge.map_comp_eq]; congr 1; funext t
        refine Prod.ext rfl (Prod.ext ?_ rfl)
        dsimp only [projStage, NestedChain.stageVal]; split_ifs <;> rfl
      rw [hpeq] at hle; exact hle
    have h3 : condEntropy (C.joint.map (fun t => (t.2.2 j, (t.1, t.2.1)))) = sourceHYGivenX P j := by
      have hMY := C.markovY; unfold IsMarkovChain at hMY
      rw [InfoTheory.Bridge.map_comp_eq] at hMY
      have hle := condMutualInfo_map_snd_le' (C.joint.map (fun t => (t.1, t.2.2, t.2.1))) (fun ys => ys j)
      have hle_eq : (C.joint.map (fun t => (t.1, t.2.2, t.2.1))).map (fun t => (t.1, t.2.1 j, t.2.2)) =
          C.joint.map (fun t => (t.1, t.2.2 j, t.2.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hle_eq] at hle
      have hMY_eq : C.joint.map ((fun t => (t.1, t.2.2, t.2.1)) ∘ fun t => (t.1, t.2.1, t.2.2)) =
          C.joint.map (fun t => (t.1, t.2.2, t.2.1)) := rfl
      rw [hMY_eq] at hMY
      have h0 : condMutualInfo (C.joint.map (fun t => (t.1, t.2.2 j, t.2.1))) = 0 :=
        le_antisymm (by linarith) (InfoTheory.Bridge.condMutualInfo_nonneg _)
      rw [condMutualInfo_comm', condMutualInfo_eq_condEntropy_sub'] at h0
      have h0_eq1 : ((C.joint.map (fun t => (t.1, t.2.2 j, t.2.1))).map (fun t => (t.2.1, t.1, t.2.2))).map (fun t => (t.1, t.2.2)) =
          P.map (fun t => (t.2 j, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        trans (C.joint.map Prod.snd).map (fun t => (t.2 j, t.1))
        · rw [InfoTheory.Bridge.map_comp_eq]; rfl
        · rw [C.margXY]
      have h0_eq2 : ((C.joint.map (fun t => (t.1, t.2.2 j, t.2.1))).map (fun t => (t.2.1, t.1, t.2.2))).map (fun t => (t.1, (t.2.1, t.2.2))) =
          C.joint.map (fun t => (t.2.2 j, (t.1, t.2.1))) := by
        rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [h0_eq1, h0_eq2] at h0; change sourceHYGivenX P j - _ = 0 at h0; linarith
    linarith
  have hHY_top : ∀ j : Fin k,
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal (Fin.last (m + 1)) t))) = sourceHYGivenX P j := fun j => by
    let eX : C.stageType (Fin.last (m + 1)) ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp [Fin.last])
    have hv_top : ∀ t, eX (C.stageVal (Fin.last (m + 1)) t) = t.2.1 := fun t => by
      apply eq_of_heq
      dsimp only [eX, Equiv.cast_apply]
      refine (cast_heq _ _).trans ?_
      unfold NestedChain.stageVal
      rw [dif_neg (by simp [Fin.last])]
      dsimp only [eq_mpr_eq_cast, id_eq]
      refine (cast_heq _ _).trans ?_
      split_ifs with h1
      · exfalso; simp [Fin.last] at h1
      · exact cast_heq _ _
    have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 j, C.stageVal (Fin.last (m + 1)) t))) (Equiv.refl _) eX
    rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
    have hm : C.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.2 j, C.stageVal (Fin.last (m + 1)) t)) =
        P.map (fun t => (t.2 j, t.1)) := by
      trans (C.joint.map Prod.snd).map (fun t => (t.2 j, t.1))
      · rw [InfoTheory.Bridge.map_comp_eq]; congr 1; funext t; exact Prod.ext rfl (hv_top t)
      · rw [C.margXY]
    rw [hm]; rfl
  refine ⟨C, c', hcard, hfeas', ?_⟩
  funext i; refine Fin.cases ?_ (fun j => ?_) i
  · change t = c' (Fin.last (m + 1))
    dsimp only [c']; rw [min_eq_right]; exact htv
  · symm
    change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin (m + 2) =>
      condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c' s) =
      min (Finset.univ.inf' Finset.univ_nonempty fun s : Fin (m + 2) =>
        condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) + c s)
        (sourceHYGivenX P j + t)
    apply le_antisymm
    · apply le_min
      · rw [Finset.le_inf'_iff]; intro s _
        refine le_trans (Finset.inf'_le _ (Finset.mem_univ s)) ?_
        dsimp only [c']; linarith [min_le_left (c s) t]
      · refine le_trans (Finset.inf'_le _ (Finset.mem_univ (Fin.last (m + 1)))) ?_
        rw [hHY_top j]; dsimp only [c']; linarith [min_le_right (c (Fin.last (m + 1))) t]
    · rw [Finset.le_inf'_iff]; intro s _
      dsimp only [c']; rw [add_min]
      exact min_le_min (Finset.inf'_le _ (Finset.mem_univ s)) (by linarith [hHY_ge j s])

/-- The deterministic encoder `F = X` point `(0, H(Y_1|X), ..., H(Y_k|X))` lies in `RmBounded P 0 B`
    (and hence `RmBounded P m B` for every `m` and `B ≥ 1`). -/
lemma zero_encoder_mem_RmBounded {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (B : ℕ) :
    Fin.cases (0 : ℝ) (fun j => sourceHYGivenX P j) ∈ RmBounded P 0 B := by
  classical
  let joint0 : ProbDist ((∀ _ : Fin 0, Unit) × X × (∀ j : Fin k, Y j)) := P.map (fun xy => (Fin.elim0, xy))
  let C0 : NestedChain P 0 :=
    { U := fun _ => Unit, instFin := fun _ => inferInstance, joint := joint0
      margXY := by dsimp only [joint0]; rw [InfoTheory.Bridge.map_comp_eq]; exact map_id_eq P
      markovY := by
        unfold IsMarkovChain
        haveI : Subsingleton (∀ _ : Fin 0, Unit) := inferInstance
        rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        have hz : ∀ {β : Type} [Fintype β] (D : ProbDist ((∀ _ : Fin 0, Unit) × β)), condEntropy D = 0 := fun D => by
          apply le_antisymm _ (condEntropy_nonneg D)
          calc condEntropy D ≤ shannonEntropy D.fst := condEntropy_le_shannonEntropy D
            _ ≤ log2 (Fintype.card (∀ _ : Fin 0, Unit) : ℝ) := shannonEntropy_le_log2_card _
            _ = 0 := by simp [log2]
        rw [hz, hz, sub_self]
      markovStep := fun s => Fin.elim0 s }
  refine ⟨C0, fun _ => 0, fun s => Fin.elim0 s, ⟨rfl, fun s => ⟨by simp, by simp; unfold NestedChain.stageStepInfo; exact InfoTheory.Bridge.condMutualInfo_nonneg _⟩⟩, ?_⟩
  funext i; refine Fin.cases rfl (fun j => ?_) i
  symm
  change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 2 =>
    condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal s t))) + 0) = sourceHYGivenX P j
  have h1 : condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 1 t))) = sourceHYGivenX P j := by
    let eX : C0.stageType 1 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
    have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 1 t))) (Equiv.refl _) eX
    rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
    have hm : C0.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.2 j, C0.stageVal 1 t)) =
        P.map (fun xy => (xy.2 j, xy.1)) := by
      change (P.map (fun xy => (Fin.elim0, xy))).map _ = _
      rw [InfoTheory.Bridge.map_comp_eq]; congr 1
    rw [hm]; rfl
  have h0 : sourceHYGivenX P j ≤ condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 0 t))) := by
    let e0 : C0.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
    have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 0 t))) (Equiv.refl _) e0
    rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
    rw [← h]
    have hm : C0.joint.map (Prod.fst ∘ (fun ab => ((Equiv.refl (Y j)) ab.1, e0 ab.2)) ∘ fun t => (t.2.2 j, C0.stageVal 0 t)) =
        P.map (fun xy => xy.2 j) := by
      change (P.map (fun xy => (Fin.elim0, xy))).map _ = _
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hm]
    have hle := condEntropy_le_shannonEntropy (P.map (fun xy => (xy.2 j, xy.1)))
    have hfst : (P.map (fun xy => (xy.2 j, xy.1))).fst = P.map (fun xy => xy.2 j) := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hfst] at hle; exact hle
  apply le_antisymm
  · refine le_trans (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 2))) (le_of_eq (by rw [h1, add_zero]))
  · rw [Finset.le_inf'_iff]; intro s _; fin_cases s
    · change sourceHYGivenX P j ≤ condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 0 t))) + 0; linarith
    · change sourceHYGivenX P j ≤ condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 1 t))) + 0; linarith

/-- The constant encoder `F = const` point `(H(X), H(Y_1), ..., H(Y_k))` lies in `RmBounded P 0 B`. -/
lemma const_encoder_mem_RmBounded {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (B : ℕ) :
    Fin.cases (sourceHX P) (fun j => sourceHY P j) ∈ RmBounded P 0 B := by
  classical
  let joint0 : ProbDist ((∀ _ : Fin 0, Unit) × X × (∀ j : Fin k, Y j)) := P.map (fun xy => (Fin.elim0, xy))
  let C0 : NestedChain P 0 :=
    { U := fun _ => Unit, instFin := fun _ => inferInstance, joint := joint0
      margXY := by dsimp only [joint0]; rw [InfoTheory.Bridge.map_comp_eq]; exact map_id_eq P
      markovY := by
        unfold IsMarkovChain
        haveI : Subsingleton (∀ _ : Fin 0, Unit) := inferInstance
        rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        have hz : ∀ {β : Type} [Fintype β] (D : ProbDist ((∀ _ : Fin 0, Unit) × β)), condEntropy D = 0 := fun D => by
          apply le_antisymm _ (condEntropy_nonneg D)
          calc condEntropy D ≤ shannonEntropy D.fst := condEntropy_le_shannonEntropy D
            _ ≤ log2 (Fintype.card (∀ _ : Fin 0, Unit) : ℝ) := shannonEntropy_le_log2_card _
            _ = 0 := by simp [log2]
        rw [hz, hz, sub_self]
      markovStep := fun s => Fin.elim0 s }
  let c : Fin 2 → ℝ := ![0, sourceHX P]
  have hstep : C0.stageStepInfo 0 = sourceHX P := by
    unfold NestedChain.stageStepInfo
    rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    have h0 : condEntropy (C0.joint.map (fun t => (t.2.1, C0.stageVal 0 t))) = sourceHX P := by
      let e0 : C0.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.1, C0.stageVal 0 t))) (Equiv.refl _) e0
      rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
      rw [← h]
      have hm : C0.joint.map (Prod.fst ∘ (fun ab => ((Equiv.refl X) ab.1, e0 ab.2)) ∘ fun t => (t.2.1, C0.stageVal 0 t)) = P.fst := by
        change (P.map (fun xy => (Fin.elim0, xy))).map _ = _
        rw [InfoTheory.Bridge.map_comp_eq, fst_eq_map]; rfl
      rw [hm]; rfl
    have h1 : condEntropy (C0.joint.map (fun t => (t.2.1, (C0.stageVal 1 t, C0.stageVal 0 t)))) = 0 := by
      apply le_antisymm _ (condEntropy_nonneg _)
      have hle := InfoTheory.Bridge.condEntropy_le_map_right
        (C0.joint.map (fun t => (t.2.1, (C0.stageVal 1 t, C0.stageVal 0 t)))) Prod.fst
      have hle_eq : (C0.joint.map (fun t => (t.2.1, (C0.stageVal 1 t, C0.stageVal 0 t)))).map (Prod.map id Prod.fst) =
          C0.joint.map (fun t => (t.2.1, C0.stageVal 1 t)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hle_eq] at hle
      let eX : C0.stageType 1 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.1, C0.stageVal 1 t))) (Equiv.refl _) eX
      rw [InfoTheory.Bridge.map_comp_eq] at h
      have hm : C0.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.1, C0.stageVal 1 t)) =
          P.fst.map (fun x => (x, x)) := by
        change (P.map (fun xy => (Fin.elim0, xy))).map _ = _
        rw [InfoTheory.Bridge.map_comp_eq, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        congr 1
      rw [hm, condEntropy_self_eq_zero] at h
      linarith
    have hEq0 : ((C0.joint.map (fun t => (t.2.1, C0.stageVal (Fin.succ 0) t, C0.stageVal (Fin.castSucc 0) t))).map
        (fun t => (t.1, t.2.2))) = C0.joint.map (fun t => (t.2.1, C0.stageVal 0 t)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hEq1 : ((C0.joint.map (fun t => (t.2.1, C0.stageVal (Fin.succ 0) t, C0.stageVal (Fin.castSucc 0) t))).map
        (fun t => (t.1, (t.2.1, t.2.2)))) = C0.joint.map (fun t => (t.2.1, (C0.stageVal 1 t, C0.stageVal 0 t))) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hlhs : condEntropy ((C0.joint.map (fun t => (t.2.1, C0.stageVal (Fin.succ 0) t, C0.stageVal (Fin.castSucc 0) t))).map (fun t => (t.1, t.2.2))) -
        condEntropy ((C0.joint.map (fun t => (t.2.1, C0.stageVal (Fin.succ 0) t, C0.stageVal (Fin.castSucc 0) t))).map (fun t => (t.1, (t.2.1, t.2.2)))) = sourceHX P := by
      rw [hEq0, hEq1, h0, h1, sub_zero]
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hlhs
    exact hlhs
  refine ⟨C0, c, fun s => Fin.elim0 s, ⟨rfl, fun s => by fin_cases s; change 0 ≤ c 1 - c 0 ∧ c 1 - c 0 ≤ C0.stageStepInfo 0; rw [hstep]; simp [c, sourceHX, shannonEntropy_nonneg]⟩, ?_⟩
  funext i; refine Fin.cases rfl (fun j => ?_) i
  symm
  change (Finset.univ.inf' Finset.univ_nonempty fun s : Fin 2 =>
    condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal s t))) + c s) = sourceHY P j
  have h0 : condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 0 t))) = sourceHY P j := by
    let e0 : C0.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
    have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 0 t))) (Equiv.refl _) e0
    rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
    rw [← h]
    have hm : C0.joint.map (Prod.fst ∘ (fun ab => ((Equiv.refl (Y j)) ab.1, e0 ab.2)) ∘ fun t => (t.2.2 j, C0.stageVal 0 t)) =
        P.map (fun xy => xy.2 j) := by
      change (P.map (fun xy => (Fin.elim0, xy))).map _ = _
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hm]; rfl
  have h1 : sourceHY P j ≤ condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 1 t))) + sourceHX P := by
    let eX : C0.stageType 1 ≃ X := Equiv.cast (by unfold NestedChain.stageType; simp)
    have h := condEntropy_map_prodCongr (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 1 t))) (Equiv.refl _) eX
    rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
    have hm : C0.joint.map ((fun p => ((Equiv.refl _) p.1, eX p.2)) ∘ fun t => (t.2.2 j, C0.stageVal 1 t)) =
        P.map (fun xy => (xy.2 j, xy.1)) := by
      change (P.map (fun xy => (Fin.elim0, xy))).map _ = _
      rw [InfoTheory.Bridge.map_comp_eq]; congr 1
    rw [hm]
    have hmi : mutualInfo (P.map (fun xy => (xy.1, xy.2 j))) ≤ sourceHX P := by
      rw [mutualInfo_eq_shannon_sub_cond']
      have hfst : (P.map (fun xy => (xy.1, xy.2 j))).fst = P.fst := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; exact (fst_eq_map P).symm
      rw [hfst]; unfold sourceHX; linarith [condEntropy_nonneg (P.map (fun xy => (xy.1, xy.2 j)))]
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hmi
    have hsw : (P.map (fun xy => (xy.1, xy.2 j))).map Prod.swap = P.map (fun xy => (xy.2 j, xy.1)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst : (P.map (fun xy => (xy.2 j, xy.1))).fst = P.map (fun xy => xy.2 j) := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hsw, hfst] at hmi; change sourceHY P j - _ ≤ sourceHX P at hmi; linarith
  apply le_antisymm
  · exact le_trans (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 2))) (le_of_eq (by rw [h0]; simp [c]))
  · rw [Finset.le_inf'_iff]; intro s _; fin_cases s
    · change sourceHY P j ≤ condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 0 t))) + c 0; rw [h0]; simp [c]
    · change sourceHY P j ≤ condEntropy (C0.joint.map (fun t => (t.2.2 j, C0.stageVal 1 t))) + c 1; simp only [c, Matrix.cons_val_one, Matrix.head_cons]; exact h1

/-- A nested envelope is attained by a chain with the separate outer and inner alphabet caps. -/
theorem nestedEnv_bounded_chain_attained {k : ℕ} {X : Type} {Y : Fin k → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin k, Y j))) (a b : Fin (k + 1) → ℝ) :
    ∃ C : NestedChain P 2,
      Fintype.card (C.U 0) ≤ Fintype.card X + 1 ∧
      Fintype.card (C.U 1) ≤ (Fintype.card X + 1) ^ 2 ∧
      (a 0 * condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 1 t))) +
       ∑ j : Fin k, a j.succ * condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 1 t)))) +
      (b 0 * condEntropy (C.joint.map (fun t => (t.2.1, C.stageVal 2 t))) +
       ∑ j : Fin k, b j.succ * condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal 2 t)))) =
        nestedEnv (linearEntropyObj P a) (linearEntropyObj P b) P.fst := by
  classical
  obtain ⟨μ, q, ν, r, hAvg1, hAvg2, hValue, _, _, _⟩ := nestedEnv_linear_attained P a b P.fst
  obtain ⟨C, hU, hV, hX1, hX2, hY1, hY2⟩ := mixture_to_NestedChain2 P μ q ν r hAvg1 hAvg2
  refine ⟨C, by simp [hU], by simp [hV, pow_two], ?_⟩
  have hLinear {I : Type} [Fintype I] (w : Fin (k + 1) → ℝ)
      (ω : I → ℝ) (ρ : I → ProbDist X) :
      w 0 * (∑ i, ω i * shannonEntropy (ρ i)) +
        ∑ j : Fin k, w j.succ * (∑ i, ω i * shannonEntropy (pushforward (ρ i) (sourceChannel P j))) =
      ∑ i, ω i * linearEntropyObj P w (ρ i) := by
    simp_rw [linearEntropyObj, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let N := Fintype.card X + 1
  let weight (uv : Fin N × Fin N) : ℝ := μ.pmf uv.1 * (ν uv.1).pmf uv.2
  let posterior (uv : Fin N × Fin N) : ProbDist X := r uv.1 uv.2
  have hFlat (f : ProbDist X → ℝ) :
      ∑ uv, weight uv * f (posterior uv) = ∑ u, μ.pmf u * ∑ v, (ν u).pmf v * f (r u v) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [weight, posterior, mul_assoc]
  have hYflat :
      (∑ j : Fin k, b j.succ * ∑ uv, weight uv *
        shannonEntropy (pushforward (posterior uv) (sourceChannel P j))) =
      ∑ j : Fin k, b j.succ * ∑ u, μ.pmf u * ∑ v, (ν u).pmf v *
        shannonEntropy (pushforward (r u v) (sourceChannel P j)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (b j.succ * ·) (hFlat (fun p => shannonEntropy (pushforward p (sourceChannel P j))))
  have hInner := hLinear b weight posterior
  rw [hFlat (fun p => shannonEntropy p), hYflat, hFlat (linearEntropyObj P b)] at hInner
  rw [hX1, hX2]
  simp_rw [hY1, hY2]
  rw [hLinear a μ.pmf q, hInner, ← hValue]
  simp_rw [mul_add, Finset.sum_add_distrib]


end InfoTheory.PaperProofs.FourSourceEntropyBinning

