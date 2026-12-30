import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.MixtureSdpi
import InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport.Barriers

/-!
# Mixture Representation of the Depth-`L` Majority Tree (Theorem 9(1))

`treeRoot δ L` is the channel of the depth-`L` ternary `MAJ_3` tree with noiseless root and independent
`BSC(δ)` noise on all internal gates and all `3^L` leaves. `tree_mixture`: it is a mixture of deterministic odd
functions of leaf subsets whose amplitudes by subset size are `p_root^{(L)}`, and its KL-SDPI cost is `Q_L²`
whenever `Q_L ≤ 1`.
-/

open scoped BigOperators
open InfoTheory
open InfoTheory.Problems.VonNeumannNoisyCircuitThreshold

namespace InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport

/-- Leaves of the depth-`L` ternary tree. -/
abbrev Leaf (L : ℕ) : Type := Fin L → Fin 3

/-- Leaf assignment of the `j`-th subtree. -/
def subT {L : ℕ} (u : Leaf (L + 1) → Bool) (j : Fin 3) : Leaf L → Bool := fun l => u (Fin.cons j l)

/-- Law of `MAJ_3` applied to independent bits. -/
def majLaw (Y : Fin 3 → ProbDist Bool) : ProbDist Bool where
  pmf := fun b => ∑ z : Fin 3 → Bool, (∏ j, (Y j).pmf (z j)) * if maj3Fn z = b then 1 else 0
  nonneg := fun b => Finset.sum_nonneg fun z _ =>
    mul_nonneg (Finset.prod_nonneg fun j _ => (Y j).nonneg _) (by split_ifs <;> norm_num)
  sum_one := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_one]
    rw [← Fintype.prod_sum (fun j c => (Y j).pmf c)]
    exact Finset.prod_eq_one fun j _ => (Y j).sum_one

/-- Passing a bit through a binary channel. -/
def thru (P : ProbDist Bool) (W : Channel Bool Bool) : ProbDist Bool where
  pmf := fun c => ∑ b, P.pmf b * (W b).pmf c
  nonneg := fun c => Finset.sum_nonneg fun b _ => mul_nonneg (P.nonneg b) ((W b).nonneg c)
  sum_one := by
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, (W _).sum_one, mul_one]
    exact P.sum_one

/-- Noisy output of the depth-`L` tree: at `L = 0` a noisy leaf, and at `L + 1` a noisy majority of three
independent noisy depth-`L` trees. -/
noncomputable def treeNoisy (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) : (L : ℕ) → Channel (Leaf L → Bool) Bool
  | 0 => fun u => bscChannel δ h0 h1 (u Fin.elim0)
  | L + 1 => fun u => thru (majLaw fun j => treeNoisy δ h0 h1 L (subT u j)) (bscChannel δ h0 h1)

/-- The depth-`(L+1)` tree channel with noiseless root. -/
noncomputable def treeRoot (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (L : ℕ) : Channel (Leaf (L + 1) → Bool) Bool :=
  fun u => majLaw fun j => treeNoisy δ h0 h1 L (subT u j)

/-- Spin mean of a binary law. -/
def bmean (P : ProbDist Bool) : ℝ := 2 * P.pmf true - 1

lemma bmean_majLaw (Y : Fin 3 → ProbDist Bool) :
    bmean (majLaw Y) = (bmean (Y 0) + bmean (Y 1) + bmean (Y 2) - bmean (Y 0) * bmean (Y 1) * bmean (Y 2)) / 2 := by
  have key : ∀ f : (Fin 3 → Bool) → ℝ, ∑ b, f b = ∑ a : Bool, ∑ b : Bool, ∑ c : Bool, f ![a, b, c] := by
    intro f
    let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun x => (x 0, x 1, x 2)
        invFun := fun t => ![t.1, t.2.1, t.2.2]
        left_inv := fun x => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro a _
    rw [Fintype.sum_prod_type]
    rfl
  unfold bmean majLaw
  dsimp only
  rw [key]
  have h : ∀ a b c, maj3Fn ![a, b, c] = ((a && b) || (a && c) || (b && c)) := by decide
  simp only [h, Fin.prod_univ_three, Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    pmf_false_eq]
  simp; ring

lemma bmean_thru_bsc (P : ProbDist Bool) (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    bmean (thru P (bscChannel δ h0 h1)) = (1 - 2 * δ) * bmean P := by
  unfold bmean thru
  simp only [Fintype.sum_bool, pmf_false_eq P]
  simp [bscChannel, ProbDist.bernoulli]; ring

lemma bmean_bsc (δ : ℝ) (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (b : Bool) :
    bmean (bscChannel δ h0 h1 b) = (1 - 2 * δ) * sp b := by
  unfold bmean; cases b <;> simp [bscChannel, ProbDist.bernoulli, sp] <;> ring

/-- `b` is a mixture of deterministic odd leaf-subset functions with amplitude `a k` on subsets of size `k`. -/
def HasMix {Λ : Type} [Fintype Λ] (N : ℕ) (b : (Λ → Bool) → ℝ) (a : ℕ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (A : ι → Finset Λ) (F : ι → (Λ → Bool) → Bool),
    (∀ i, 0 ≤ p i) ∧ (∀ i, (A i).Nonempty) ∧ (∀ i u v, (∀ l ∈ A i, u l = v l) → F i u = F i v) ∧
    (∀ i u, F i (fun l => !u l) = !F i u) ∧
    (∀ f : ℕ → ℝ, ∑ i, p i * f (A i).card = ∑ k ∈ Finset.range (N + 1), a k * f k) ∧
    ∀ u, b u = ∑ i, p i * sp (F i u)

lemma HasMix.smul {Λ : Type} [Fintype Λ] {N : ℕ} {b : (Λ → Bool) → ℝ} {a : ℕ → ℝ} (h : HasMix N b a) {c : ℝ}
    (hc : 0 ≤ c) : HasMix N (fun u => c * b u) (fun k => c * a k) := by
  obtain ⟨ι, hι, p, A, F, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨ι, hι, fun i => c * p i, A, F, fun i => mul_nonneg hc (h1 i), h2, h3, h4, fun f => ?_, fun u => ?_⟩
  · simp only [mul_assoc, ← Finset.mul_sum]; rw [h5 f]
  · change c * b u = _
    rw [h6 u, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

lemma maj3Fn_not : ∀ z : Fin 3 → Bool, maj3Fn (fun j => !z j) = !maj3Fn z := by decide

/-- One noiseless majority of three independent mixtures. -/
lemma hasMix_maj {L : ℕ} {b : (Leaf L → Bool) → ℝ} {a : ℕ → ℝ} (h : HasMix (3 ^ L) b a) {S : ℝ}
    (hS : ∑ k ∈ Finset.range (3 ^ L + 1), a k = S) (hS1 : S ≤ 1) (hsupp : ∀ k, 3 ^ L < k → a k = 0) :
    HasMix (3 ^ (L + 1)) (fun u : Leaf (L + 1) → Bool =>
      (b (subT u 0) + b (subT u 1) + b (subT u 2) - b (subT u 0) * b (subT u 1) * b (subT u 2)) / 2)
      (fun k => (3 / 2) * (1 - S ^ 2) * a k + conv3 (3 ^ L) a k) := by
  classical
  obtain ⟨ι, hι, p, A, F, h1, h2, h3, h4, h5, h6⟩ := h
  have hpS : ∑ i, p i = S := by
    have := h5 (fun _ => 1); simp only [mul_one] at this; rw [this, hS]
  have hS0 : 0 ≤ S := hpS ▸ Finset.sum_nonneg fun i _ => h1 i
  have hcons : ∀ j : Fin 3, Function.Injective (fun l : Leaf L => (Fin.cons j l : Leaf (L + 1))) :=
    fun j l l' h => by
      funext i; have := congrFun h i.succ; simpa using this
  let emb : Fin 3 → Finset (Leaf L) → Finset (Leaf (L + 1)) := fun j B => B.image fun l => Fin.cons j l
  have hcard : ∀ j B, (emb j B).card = B.card := fun j B => Finset.card_image_of_injective _ (hcons j)
  have hdisj : ∀ j k B B', j ≠ k → Disjoint (emb j B) (emb k B') := by
    intro j k B B' hjk
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨l', -, h'⟩ := Finset.mem_image.mp hx'
    have := congrFun h' 0
    simp only [Fin.cons_zero] at this
    exact hjk this.symm
  have hmem : ∀ j B l, l ∈ B → (Fin.cons j l : Leaf (L + 1)) ∈ emb j B := fun j B l hl =>
    Finset.mem_image_of_mem _ hl
  refine ⟨(Fin 3 × ι) ⊕ (ι × ι × ι), inferInstance,
    Sum.elim (fun q => (1 - S ^ 2) / 2 * p q.2) (fun q => p q.1 * p q.2.1 * p q.2.2),
    Sum.elim (fun q => emb q.1 (A q.2)) (fun q => emb 0 (A q.1) ∪ (emb 1 (A q.2.1) ∪ emb 2 (A q.2.2))),
    Sum.elim (fun q u => F q.2 (subT u q.1))
      (fun q u => maj3Fn ![F q.1 (subT u 0), F q.2.1 (subT u 1), F q.2.2 (subT u 2)]), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (q | q)
    · exact mul_nonneg (by nlinarith) (h1 _)
    · exact mul_nonneg (mul_nonneg (h1 _) (h1 _)) (h1 _)
  · rintro (q | q)
    · exact (h2 _).image _
    · exact ((h2 _).image _).mono Finset.subset_union_left
  · rintro (q | q) u v huv
    · exact h3 _ _ _ fun l hl => huv _ (hmem _ _ _ hl)
    · change maj3Fn _ = maj3Fn _
      rw [h3 q.1 (subT u 0) (subT v 0) fun l hl => huv _ (Finset.mem_union_left _ (hmem _ _ _ hl)),
        h3 q.2.1 (subT u 1) (subT v 1) fun l hl => huv _
          (Finset.mem_union_right _ (Finset.mem_union_left _ (hmem _ _ _ hl))),
        h3 q.2.2 (subT u 2) (subT v 2) fun l hl => huv _
          (Finset.mem_union_right _ (Finset.mem_union_right _ (hmem _ _ _ hl)))]
  · rintro (q | q) u
    · exact h4 _ _
    · change maj3Fn ![F q.1 (fun l => !subT u 0 l), F q.2.1 (fun l => !subT u 1 l), F q.2.2 (fun l => !subT u 2 l)] = _
      rw [h4, h4, h4]
      change _ = !maj3Fn _
      rw [← maj3Fn_not]
      congr 1; funext j; fin_cases j <;> rfl
  · intro f
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hcard]
    have e1 : ∑ q : Fin 3 × ι, (1 - S ^ 2) / 2 * p q.2 * f (A q.2).card =
        3 / 2 * (1 - S ^ 2) * ∑ k ∈ Finset.range (3 ^ L + 1), a k * f k := by
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, ← Finset.mul_sum]
      rw [h5 f]; simp; ring
    have e2 : ∑ q : ι × ι × ι, p q.1 * p q.2.1 * p q.2.2 *
        f (emb 0 (A q.1) ∪ (emb 1 (A q.2.1) ∪ emb 2 (A q.2.2))).card =
        ∑ k ∈ Finset.range (3 * 3 ^ L + 1), conv3 (3 ^ L) a k * f k := by
      have hc : ∀ q : ι × ι × ι, (emb 0 (A q.1) ∪ (emb 1 (A q.2.1) ∪ emb 2 (A q.2.2))).card =
          (A q.1).card + (A q.2.1).card + (A q.2.2).card := by
        intro q
        rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint (hdisj 1 2 _ _ (by decide)), hcard, hcard, hcard,
          add_assoc]
        exact Finset.disjoint_union_right.mpr ⟨hdisj 0 1 _ _ (by decide), hdisj 0 2 _ _ (by decide)⟩
      simp only [hc]
      rw [sum_conv3_eq', Fintype.sum_prod_type]
      have s1 : ∀ i, ∑ q : ι × ι, p i * p q.1 * p q.2 * f ((A i).card + (A q.1).card + (A q.2).card) =
          p i * ∑ j ∈ Finset.range (3 ^ L + 1), a j * ∑ m ∈ Finset.range (3 ^ L + 1), a m * f ((A i).card + j + m) := by
        intro i
        rw [Fintype.sum_prod_type]
        have s2 : ∀ j, ∑ m, p i * p j * p m * f ((A i).card + (A j).card + (A m).card) =
            p i * (p j * ∑ m ∈ Finset.range (3 ^ L + 1), a m * f ((A i).card + (A j).card + m)) := by
          intro j
          rw [← h5 (fun m => f ((A i).card + (A j).card + m)), Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ => by ring
        simp only [s2]
        rw [← Finset.mul_sum, h5 (fun j => ∑ m ∈ Finset.range (3 ^ L + 1), a m * f ((A i).card + j + m))]
      simp only [s1]
      rw [h5 (fun i => ∑ j ∈ Finset.range (3 ^ L + 1), a j * ∑ m ∈ Finset.range (3 ^ L + 1), a m * f (i + j + m))]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro m _; ring
    rw [e1, e2, show 3 ^ (L + 1) = 3 * 3 ^ L by ring]
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    congr 3
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro k _ hk
    rw [Finset.mem_range] at hk
    rw [hsupp k (by omega), zero_mul]
  · intro u
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e1 : ∑ q : Fin 3 × ι, (1 - S ^ 2) / 2 * p q.2 * sp (F q.2 (subT u q.1)) =
        (1 - S ^ 2) / 2 * (b (subT u 0) + b (subT u 1) + b (subT u 2)) := by
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, ← Finset.mul_sum, ← h6]
      rw [Fin.sum_univ_three]
    have hsp : ∀ x y z : Bool, sp (maj3Fn ![x, y, z]) = (sp x + sp y + sp z - sp x * sp y * sp z) / 2 := fun x y z =>
      sp_maj3 ![x, y, z]
    have e2 : ∑ q : ι × ι × ι, p q.1 * p q.2.1 * p q.2.2 *
        sp (maj3Fn ![F q.1 (subT u 0), F q.2.1 (subT u 1), F q.2.2 (subT u 2)]) =
        (S ^ 2 * (b (subT u 0) + b (subT u 1) + b (subT u 2)) - b (subT u 0) * b (subT u 1) * b (subT u 2)) / 2 := by
      have s0 : ∀ x y z : ι → ℝ, ∑ q : ι × ι × ι, x q.1 * y q.2.1 * z q.2.2 = (∑ i, x i) * (∑ i, y i) * ∑ i, z i := by
        intro x y z
        rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Fintype.sum_prod_type, mul_assoc, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      have t : ∀ q : ι × ι × ι, p q.1 * p q.2.1 * p q.2.2 *
          sp (maj3Fn ![F q.1 (subT u 0), F q.2.1 (subT u 1), F q.2.2 (subT u 2)]) =
          1 / 2 * ((p q.1 * sp (F q.1 (subT u 0))) * p q.2.1 * p q.2.2) +
          1 / 2 * (p q.1 * (p q.2.1 * sp (F q.2.1 (subT u 1))) * p q.2.2) +
          1 / 2 * (p q.1 * p q.2.1 * (p q.2.2 * sp (F q.2.2 (subT u 2)))) -
          1 / 2 * ((p q.1 * sp (F q.1 (subT u 0))) * (p q.2.1 * sp (F q.2.1 (subT u 1))) *
            (p q.2.2 * sp (F q.2.2 (subT u 2)))) := by
        intro q; rw [hsp]; ring
      simp only [t]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      simp only [← Finset.mul_sum]
      rw [s0 (fun i => p i * sp (F i (subT u 0))) p p, s0 p (fun i => p i * sp (F i (subT u 1))) p,
        s0 p p (fun i => p i * sp (F i (subT u 2))),
        s0 (fun i => p i * sp (F i (subT u 0))) (fun i => p i * sp (F i (subT u 1))) (fun i => p i * sp (F i (subT u 2))),
        ← h6, ← h6, ← h6, hpS]
      ring
    rw [e1, e2]; ring

/-- The noisy tree is a mixture with amplitudes `p^{(L)}`. -/
lemma treeNoisy_mix {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) (L : ℕ) :
    HasMix (3 ^ L) (fun u => bmean (treeNoisy δ h0 (by linarith) L u)) (maj3TreeAmp δ L) := by
  have hρ : 0 ≤ 1 - 2 * δ := by linarith
  induction L with
  | zero =>
    refine ⟨Unit, inferInstance, fun _ => 1 - 2 * δ, fun _ => {Fin.elim0}, fun _ u => u Fin.elim0, fun _ => hρ,
      fun _ => Finset.singleton_nonempty _, fun _ u v h => h _ (Finset.mem_singleton_self _), fun _ _ => rfl,
      fun f => ?_, fun u => ?_⟩
    · simp [maj3TreeAmp, Finset.sum_range_succ]
    · simp only [treeNoisy, bmean_bsc]; simp
  | succ L ih =>
    have hS := maj3TreeAmp_sum_eq_S (δ := δ) L
    have hb := maj3TreeS_bounds h0 h1 L
    have h := (hasMix_maj ih hS (by linarith [hb.2]) (fun k hk => maj3TreeAmp_support L k hk)).smul hρ
    have e1 : (fun u => bmean (treeNoisy δ h0 (by linarith) (L + 1) u)) = fun u : Leaf (L + 1) → Bool =>
        (1 - 2 * δ) * ((bmean (treeNoisy δ h0 (by linarith) L (subT u 0)) + bmean (treeNoisy δ h0 (by linarith) L (subT u 1)) +
          bmean (treeNoisy δ h0 (by linarith) L (subT u 2)) - bmean (treeNoisy δ h0 (by linarith) L (subT u 0)) *
          bmean (treeNoisy δ h0 (by linarith) L (subT u 1)) * bmean (treeNoisy δ h0 (by linarith) L (subT u 2))) / 2) := by
      funext u
      rw [treeNoisy, bmean_thru_bsc, bmean_majLaw]
    rw [e1]; exact h

/-- Restriction to a set of leaves. -/
def rst {Λ : Type} (S : Finset Λ) (u : Λ → Bool) : S → Bool := fun l => u l.1

/-- **Theorem 9(1), representation and cost.** For every depth `L + 1 ≥ 1` and `δ ∈ [0, 1/2)`, the tree channel
with noiseless root is a mixture of deterministic odd functions of leaf subsets with amplitudes `p_root`, and
if `Q_{L+1} ≤ 1` it satisfies a KL-SDPI subset inequality of cost exactly `Q_{L+1}²`. -/
theorem tree_mixture {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ < 1 / 2) (L : ℕ) :
    HasMix (3 ^ (L + 1)) (fun u => bmean (treeRoot δ h0 (by linarith) L u)) (maj3TreeRootAmp δ (L + 1)) ∧
    ∑ k ∈ Finset.range (3 ^ (L + 1) + 1), maj3TreeRootAmp δ (L + 1) k ≤ 1 ∧
    (maj3TreeQ δ (L + 1) ≤ 1 → ∃ α : Finset (Leaf (L + 1)) → ℝ, (∀ S, 0 ≤ α S) ∧
      ∑ S, α S * (S.card : ℝ) = maj3TreeQ δ (L + 1) ^ 2 ∧
      FamilySdpi (treeRoot δ h0 (by linarith) L) α (fun S => rst S)) := by
  classical
  have hS := maj3TreeAmp_sum_eq_S (δ := δ) L
  have hb := maj3TreeS_bounds h0 h1 L
  have hmix : HasMix (3 ^ (L + 1)) (fun u => bmean (treeRoot δ h0 (by linarith) L u)) (maj3TreeRootAmp δ (L + 1)) := by
    have h := hasMix_maj (treeNoisy_mix h0 h1 L) hS (by linarith [hb.2]) (fun k hk => maj3TreeAmp_support L k hk)
    have e1 : (fun u => bmean (treeRoot δ h0 (by linarith) L u)) = fun u : Leaf (L + 1) → Bool =>
        (bmean (treeNoisy δ h0 (by linarith) L (subT u 0)) + bmean (treeNoisy δ h0 (by linarith) L (subT u 1)) +
          bmean (treeNoisy δ h0 (by linarith) L (subT u 2)) - bmean (treeNoisy δ h0 (by linarith) L (subT u 0)) *
          bmean (treeNoisy δ h0 (by linarith) L (subT u 1)) * bmean (treeNoisy δ h0 (by linarith) L (subT u 2))) / 2 := by
      funext u; rw [treeRoot, bmean_majLaw]
    rw [e1]; exact h
  have hsum : ∑ k ∈ Finset.range (3 ^ (L + 1) + 1), maj3TreeRootAmp δ (L + 1) k =
      (3 / 2) * maj3TreeS δ L - (1 / 2) * maj3TreeS δ L ^ 3 := by
    have h5 := maj3TreeAmp_sum_eq_S (δ := δ) (L + 1)
    have h6 : ∑ k ∈ Finset.range (3 ^ (L + 1) + 1), maj3TreeAmp δ (L + 1) k =
        (1 - 2 * δ) * ∑ k ∈ Finset.range (3 ^ (L + 1) + 1), maj3TreeRootAmp δ (L + 1) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by simp only [maj3TreeAmp, maj3TreeRootAmp]
    rw [h6] at h5
    have hρ : 0 < 1 - 2 * δ := by linarith
    simp only [maj3TreeS] at h5
    exact mul_left_cancel₀ hρ.ne' h5
  have hs1 : maj3TreeS δ L ≤ 1 := by linarith [hb.2]
  have hs0 := hb.1
  refine ⟨hmix, ?_, fun hQ => ?_⟩
  · rw [hsum]
    nlinarith [mul_nonneg (sq_nonneg (1 - maj3TreeS δ L)) (by linarith : (0 : ℝ) ≤ maj3TreeS δ L + 2)]
  obtain ⟨ι, hι, p, A, F, a1, a2, a3, -, a5, a6⟩ := hmix
  set Q := maj3TreeQ δ (L + 1) with hQd
  have hQe : ∑ i, p i * Real.sqrt (A i).card = Q := by
    rw [a5 (fun k => Real.sqrt k)]; rfl
  have hsq1 : ∀ i, 1 ≤ Real.sqrt (A i).card := fun i => by
    rw [Real.one_le_sqrt]; exact_mod_cast (a2 i).card_pos
  have hQ0 : 0 < Q := by
    have h2 : ∑ i, p i ≤ Q := by
      rw [← hQe]; exact Finset.sum_le_sum fun i _ => le_mul_of_one_le_right (a1 i) (hsq1 i)
    have h3 : ∑ i, p i = (3 / 2) * maj3TreeS δ L - (1 / 2) * maj3TreeS δ L ^ 3 := by
      have h4 := a5 (fun _ => 1)
      simp only [mul_one] at h4
      rw [h4, hsum]
    have h7 : 0 < (3 / 2) * maj3TreeS δ L - (1 / 2) * maj3TreeS δ L ^ 3 := by
      have : maj3TreeS δ L ^ 3 ≤ maj3TreeS δ L := by
        have h8 : maj3TreeS δ L ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs1
        calc maj3TreeS δ L ^ 3 = maj3TreeS δ L * maj3TreeS δ L ^ 2 := by ring
          _ ≤ maj3TreeS δ L * 1 := mul_le_mul_of_nonneg_left h8 hs0.le
          _ = _ := mul_one _
      linarith
    linarith
  let s : ι → ℝ := fun i => p i * Real.sqrt (A i).card / Q
  have hps : ∀ i, p i ≤ s i := fun i => by
    change p i ≤ p i * _ / Q
    rw [le_div_iff₀ hQ0]
    exact mul_le_mul_of_nonneg_left (hQ.trans (hsq1 i)) (a1 i)
  have hs : ∑ i, s i = 1 := by
    change ∑ i, p i * Real.sqrt (A i).card / Q = 1
    rw [← Finset.sum_div, hQe, div_self hQ0.ne']
  have hfam := familySdpi_of_mixture (treeRoot δ h0 (by linarith) L) p s F (fun i => rst (A i))
    (fun i y y' h => a3 i y y' fun l hl => congrFun h ⟨l, hl⟩) a1 hps hs (fun u => a6 u)
  refine ⟨fun S => ∑ i, if A i = S then p i ^ 2 / s i else 0, fun S => ?_, ?_, ?_⟩
  · refine Finset.sum_nonneg fun i _ => ?_
    split_ifs
    · exact div_nonneg (sq_nonneg _) ((a1 i).trans (hps i))
    · exact le_rfl
  · simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    have h2 : ∀ i, ∑ S : Finset (Leaf (L + 1)), (if A i = S then p i ^ 2 / s i else 0) * (S.card : ℝ) =
        Q * (p i * Real.sqrt (A i).card) := by
      intro i
      rw [Finset.sum_eq_single (A i) (fun S _ hS => by rw [if_neg (Ne.symm hS), zero_mul])
        (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
      change p i ^ 2 / (p i * Real.sqrt (A i).card / Q) * _ = _
      by_cases hp : p i = 0
      · simp [hp]
      · have hr : Real.sqrt (A i).card ≠ 0 := by have := hsq1 i; linarith
        have hr2 : ((A i).card : ℝ) = Real.sqrt (A i).card ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg _)).symm
        have h9 : ∀ r c : ℝ, r ≠ 0 → c = r ^ 2 → p i ^ 2 / (p i * r / Q) * c = Q * (p i * r) := by
          intro r c hr hc; subst hc; field_simp
        exact h9 _ _ hr hr2
    simp only [h2]
    rw [← Finset.mul_sum, hQe]; ring
  · intro X _ P
    refine (hfam X P).trans (le_of_eq ?_)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.sum_eq_single (A i)]
    · rw [if_pos rfl]
    · intro S _ hS; rw [if_neg (Ne.symm hS), zero_mul]
    · intro hh; exact absurd (Finset.mem_univ _) hh

/-- **Theorem 9(1), exponential convergence.** For `δ ∈ (1/6, 1/2)` the cost decays exponentially, so
`Q_L < 1` for all sufficiently large `L`. -/
theorem tree_cost_decay {δ : ℝ} (h0 : 1 / 6 < δ) (h1 : δ < 1 / 2) :
    (∃ C > 0, ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ L : ℕ, maj3TreeQ δ L ^ 2 ≤ C * r ^ L) ∧
    ∀ᶠ L in Filter.atTop, maj3TreeQ δ L < 1 := by
  obtain ⟨C, hC, h⟩ := maj3TreeQ_sq_exp_decay h0 h1
  have hρ : 0 < 1 - 2 * δ := by linarith
  refine ⟨⟨C, hC, ((3 / 2) * (1 - 2 * δ)) ^ 2, by positivity, ?_, fun L => ?_⟩, ?_⟩
  · exact pow_lt_one₀ (by positivity) (by linarith) (by norm_num)
  · rw [← pow_mul]; exact h L
  · filter_upwards [(maj3TreeQ_sq_tendsto_zero h0 h1).eventually (gt_mem_nhds (zero_lt_one' ℝ))] with L hL
    nlinarith [sq_nonneg (maj3TreeQ δ L - 1)]

end InfoTheory.PaperProofs.VonNeumannNoisyCircuitThresholdSupport
