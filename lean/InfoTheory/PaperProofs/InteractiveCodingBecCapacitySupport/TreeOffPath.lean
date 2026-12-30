import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.TreeCond

open scoped BigOperators

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### Off-path subtree deficits, on-path/off-path decomposition (Step 1 of Theorem 1),
and single-bit conditional entropies `H_k(t)` -/

/-- Nodes in the child subtree rooted at `(v, b)` for `owner ∈ {0, 1}`. -/
def childSubtreeNodes (T owner : ℕ) (m : Fin T) (v : Fin m.val → Bool) (b : Bool) :
    Finset (TreeNode T owner) :=
  Finset.univ.filter fun u =>
    ∃ hd : m.val < u.1.val.val,
      u.2 ⟨m.val, hd⟩ = b ∧
      ∀ j : Fin m.val, u.2 (Fin.castLE hd.le j) = v j

/-- `childSubtreeNodes` at `(prefix p m, !(p m))` coincides with `SiblingSubtree p m`. -/
theorem mem_childSubtreeNodes_iff_sibling {T owner : ℕ} (p : Fin T → Bool) (m : Fin T)
    (u : TreeNode T owner) :
    u ∈ childSubtreeNodes T owner m (fun j => p (Fin.castLE m.isLt.le j)) (!(p m)) ↔
      u ∈ SiblingSubtree p m := by
  simp [childSubtreeNodes, SiblingSubtree, ChildSubtree]

/-- Sibling subtrees for distinct `m₁ ≠ m₂` are disjoint. -/
theorem childSubtreeNodes_sibling_disjoint {T owner : ℕ} (p : Fin T → Bool)
    {m₁ m₂ : Fin T} (hne : m₁ ≠ m₂) :
    Disjoint
      (childSubtreeNodes T owner m₁ (fun j => p (Fin.castLE m₁.isLt.le j)) (!(p m₁)))
      (childSubtreeNodes T owner m₂ (fun j => p (Fin.castLE m₂.isLt.le j)) (!(p m₂))) := by
  rw [Finset.disjoint_left]
  intro u hu₁ hu₂
  rw [mem_childSubtreeNodes_iff_sibling] at hu₁ hu₂
  exact Set.disjoint_left.mp (siblingSubtrees_disjoint p hne) hu₁ hu₂

/-- No path node lies in any sibling subtree. -/
theorem pathNode_not_mem_childSubtreeNodes_sibling {T owner : ℕ} (p : Fin T → Bool) (m : Fin T)
    (t : {t : Fin T // t.val % 2 = owner}) :
    pathNode p t ∉ childSubtreeNodes T owner m (fun j => p (Fin.castLE m.isLt.le j)) (!(p m)) := by
  rw [mem_childSubtreeNodes_iff_sibling]
  exact pathNode_outside_sibling p m t

/-- Alice's subtree bit-deficit `D_b^X(v, π_{<t}) = |sub(v, b)| - H(X_{sub(v, b)} | V_{m-1} = v, Π_{<t} = π)`. -/
noncomputable def subtreeDeficitX {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (b : Bool) (t : ℕ)
    (v : Fin m.val → Bool) (π : DeliveredBefore mask t → Bool) : ℝ :=
  let J := (treeLaw T).map fun xy =>
    ((fun u : childSubtreeNodes T 0 m v b => xy.1.labels u.1),
     ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy))
  ((childSubtreeNodes T 0 m v b).card : ℝ) - shannonEntropy (condDist J (v, π))

/-- Bob's subtree bit-deficit `D_b^Y(v, π_{<t}) = |sub(v, b)| - H(Y_{sub(v, b)} | V_{m-1} = v, Π_{<t} = π)`. -/
noncomputable def subtreeDeficitY {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (b : Bool) (t : ℕ)
    (v : Fin m.val → Bool) (π : DeliveredBefore mask t → Bool) : ℝ :=
  let J := (treeLaw T).map fun xy =>
    ((fun u : childSubtreeNodes T 1 m v b => xy.2.labels u.1),
     ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy))
  ((childSubtreeNodes T 1 m v b).card : ℝ) - shannonEntropy (condDist J (v, π))

theorem subtreeDeficitX_nonneg {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (b : Bool) (t : ℕ) (v : Fin m.val → Bool) (π : DeliveredBefore mask t → Bool) :
    0 ≤ subtreeDeficitX s m b t v π := by
  unfold subtreeDeficitX
  have h : shannonEntropy (condDist ((treeLaw T).map fun xy =>
      ((fun u : childSubtreeNodes T 0 m v b => xy.1.labels u.1),
       ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy))) (v, π)) ≤
      ((childSubtreeNodes T 0 m v b).card : ℝ) := by
    have h1 := shannonEntropy_le_card_bits (condDist ((treeLaw T).map fun xy =>
      ((fun u : childSubtreeNodes T 0 m v b => xy.1.labels u.1),
       ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy))) (v, π))
    convert h1 using 1
    rw [Fintype.card_coe]
  linarith

theorem subtreeDeficitY_nonneg {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (b : Bool) (t : ℕ) (v : Fin m.val → Bool) (π : DeliveredBefore mask t → Bool) :
    0 ≤ subtreeDeficitY s m b t v π := by
  unfold subtreeDeficitY
  have h : shannonEntropy (condDist ((treeLaw T).map fun xy =>
      ((fun u : childSubtreeNodes T 1 m v b => xy.2.labels u.1),
       ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy))) (v, π)) ≤
      ((childSubtreeNodes T 1 m v b).card : ℝ) := by
    have h1 := shannonEntropy_le_card_bits (condDist ((treeLaw T).map fun xy =>
      ((fun u : childSubtreeNodes T 1 m v b => xy.2.labels u.1),
       ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy))) (v, π))
    convert h1 using 1
    rw [Fintype.card_coe]
  linarith

/-- Total path-entropy error `e_H = H(P | Y, Π) + H(P | X, Π)`. -/
noncomputable def pathEntropyErr {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) : ℝ :=
  condEntropy ((treeLaw T).map fun xy =>
    ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy))) +
  condEntropy ((treeLaw T).map fun xy =>
    ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy)))

/-- Full Alice off-path information `I(X; Π | P, Y)`, as a conditional-entropy difference. -/
noncomputable def fullOffPathWasteA {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) : ℝ :=
  condEntropy ((treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, xy.2))) -
    condEntropy ((treeLaw T).map fun xy =>
      (xy.1, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy))))

/-- Full Bob off-path information `I(Y; Π | P, X)`, as a conditional-entropy difference. -/
noncomputable def fullOffPathWasteB {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) : ℝ :=
  condEntropy ((treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, xy.1))) -
    condEntropy ((treeLaw T).map fun xy =>
      (xy.2, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy))))

private theorem condMutualInfo_map_chain {Ω A B C : Type*}
    [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
    (law : ProbDist Ω) (a : Ω → A) (b : Ω → B) (c : Ω → C) :
    condMutualInfo (law.map fun w => (a w, b w, c w)) =
      condEntropy (law.map fun w => (a w, c w)) -
      condEntropy (law.map fun w => (a w, b w, c w)) := by
  simp only [condMutualInfo, condEntropy, probDist_map_map, probDist_map_snd, Function.comp_def]
  ring

/-- The entropy difference for Alice is the conditional mutual information
between her input and the delivered transcript given the ideal path and Bob's input. -/
theorem fullOffPathWasteA_eq_condMutualInfo {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) :
    fullOffPathWasteA s = condMutualInfo ((treeLaw T).map fun xy =>
      (xy.1, transcriptBefore s N xy, (treeProtocol T).transcript xy.1 xy.2, xy.2)) := by
  rw [condMutualInfo_map_chain]
  unfold fullOffPathWasteA
  congr 1
  let reorder := (Equiv.prodComm (DeliveredBefore mask N → Bool) ((Fin T → Bool) × TreeInput T 1)).trans
    (Equiv.prodAssoc (Fin T → Bool) (TreeInput T 1) (DeliveredBefore mask N → Bool))
  have h := condEntropy_map_equiv_snd ((treeLaw T).map fun xy =>
    (xy.1, transcriptBefore s N xy, (treeProtocol T).transcript xy.1 xy.2, xy.2)) reorder
  rwa [probDist_map_map] at h

/-- The entropy difference for Bob is the conditional mutual information
between his input and the delivered transcript given the ideal path and Alice's input. -/
theorem fullOffPathWasteB_eq_condMutualInfo {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) :
    fullOffPathWasteB s = condMutualInfo ((treeLaw T).map fun xy =>
      (xy.2, transcriptBefore s N xy, (treeProtocol T).transcript xy.1 xy.2, xy.1)) := by
  rw [condMutualInfo_map_chain]
  unfold fullOffPathWasteB
  congr 1
  let reorder := (Equiv.prodComm (DeliveredBefore mask N → Bool) ((Fin T → Bool) × TreeInput T 0)).trans
    (Equiv.prodAssoc (Fin T → Bool) (TreeInput T 0) (DeliveredBefore mask N → Bool))
  have h := condEntropy_map_equiv_snd ((treeLaw T).map fun xy =>
    (xy.2, transcriptBefore s N xy, (treeProtocol T).transcript xy.1 xy.2, xy.1)) reorder
  rwa [probDist_map_map] at h

/-- Alice's total off-path subtree waste `W_A` (summed over Bob's moves `m.val % 2 = 1`). -/
noncomputable def offPathWasteA {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) : ℝ :=
  ∑ m : {m : Fin T // m.val % 2 = 1},
    distExpect (treeLaw T) (fun xy =>
      subtreeDeficitX s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) N
        ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s N xy))

/-- Bob's total off-path subtree waste `W_B` (summed over Alice's moves `m.val % 2 = 0`). -/
noncomputable def offPathWasteB {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) : ℝ :=
  ∑ m : {m : Fin T // m.val % 2 = 0},
    distExpect (treeLaw T) (fun xy =>
      subtreeDeficitY s m.1 (!((treeProtocol T).transcript xy.1 xy.2 m.1)) N
        ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le) (transcriptBefore s N xy))

/-- Single-bit conditional entropy `H_k(t) = H(B_k | V_{k-1} = v, Π_{<t} = π)`. -/
noncomputable def bitCondEntropy {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (t : ℕ) (v : Fin k.val → Bool) (π : DeliveredBefore mask t → Bool) : ℝ :=
  shannonEntropy (condDist ((treeLaw T).map fun xy =>
    ((treeProtocol T).transcript xy.1 xy.2 k,
     ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s t xy))) (v, π))

/-- Single-bit conditional probability `q_k(t) = P(B_k = true | V_{k-1} = v, Π_{<t} = π)`. -/
noncomputable def bitCondProb {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (t : ℕ) (v : Fin k.val → Bool) (π : DeliveredBefore mask t → Bool) : ℝ :=
  (condDist ((treeLaw T).map fun xy =>
    ((treeProtocol T).transcript xy.1 xy.2 k,
     ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s t xy))) (v, π)).pmf true

theorem bitCondEntropy_eq_binaryEntropy {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (t : ℕ) (v : Fin k.val → Bool) (π : DeliveredBefore mask t → Bool) :
    bitCondEntropy s k t v π = binaryEntropy (bitCondProb s k t v π) :=
  shannonEntropy_bool _

theorem bitCondEntropy_nonneg {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (t : ℕ) (v : Fin k.val → Bool) (π : DeliveredBefore mask t → Bool) :
    0 ≤ bitCondEntropy s k t v π :=
  Bridge.shannonEntropy_nonneg _

theorem bitCondEntropy_le_one {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (k : Fin T) (t : ℕ) (v : Fin k.val → Bool) (π : DeliveredBefore mask t → Bool) :
    bitCondEntropy s k t v π ≤ 1 := by
  rw [bitCondEntropy_eq_binaryEntropy]
  unfold bitCondProb
  have hsum := (condDist ((treeLaw T).map fun xy =>
    ((treeProtocol T).transcript xy.1 xy.2 k,
     ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s t xy))) (v, π)).sum_one
  rw [Fintype.sum_bool] at hsum
  exact binaryEntropy_le_one (ProbDist.nonneg _ _) (by linarith [ProbDist.nonneg (condDist ((treeLaw T).map fun xy =>
    ((treeProtocol T).transcript xy.1 xy.2 k,
     ((treeProtocol T).prefix xy.1 xy.2 k.val k.isLt.le, transcriptBefore s t xy))) (v, π)) false])

/-- Conditioning `treeLaw T` on `(V_{m-1} = v, Π_{<t} = π)` and projecting to `X` gives `uniformOn A`. -/
theorem condDist_treeLaw_fst {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : ℕ) (hm : m ≤ T) (t : ℕ)
    (v : Fin m → Bool) (π : DeliveredBefore mask t → Bool)
    (A : Finset (TreeInput T 0)) (B : Finset (TreeInput T 1))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hiff : ∀ x y, ((treeProtocol T).prefix x y m hm, transcriptBefore s t (x, y)) = (v, π) ↔
      x ∈ A ∧ y ∈ B)
    {γ : Type*} [Fintype γ] [Nonempty γ] (f : TreeInput T 0 → γ) :
    condDist ((treeLaw T).map fun xy =>
      (f xy.1, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))) (v, π) =
      (uniformOn A hA).map f := by
  classical
  have hcond := uniform_prod_cond_rectangle
    (fun xy : TreeInput T 0 × TreeInput T 1 =>
      ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))
    (v, π) A B hiff hA hB
  have hpos_full := hcond.1
  have hpos_f : 0 < ((treeLaw T).map fun xy =>
      (f xy.1, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))).snd.pmf (v, π) := by
    rw [probDist_map_snd]; rw [probDist_map_snd] at hpos_full; exact hpos_full
  apply probDist_eq_of_pmf'; intro c
  rw [condDist_pmf _ hpos_f, probDist_map_snd]
  have hden : ((treeLaw T).map fun xy =>
      ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy)).pmf (v, π) =
      ((treeLaw T).map fun xy =>
        (xy, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))).snd.pmf (v, π) := by
    rw [probDist_map_snd]
  rw [hden]
  have hnum : ((treeLaw T).map fun xy =>
      (f xy.1, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))).pmf (c, (v, π)) =
      ∑ xy : TreeInput T 0 × TreeInput T 1,
        if f xy.1 = c then
          ((treeLaw T).map fun xy' =>
            (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m hm, transcriptBefore s t xy'))).pmf (xy, (v, π))
        else 0 := by
    simp only [ProbDist.map]
    have hpush : ∀ xy : TreeInput T 0 × TreeInput T 1,
        (if f xy.1 = c then
          ∑ xy' : TreeInput T 0 × TreeInput T 1,
            if (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m hm, transcriptBefore s t xy')) = (xy, (v, π)) then
              (treeLaw T).pmf xy' else 0
        else 0) =
        ∑ xy' : TreeInput T 0 × TreeInput T 1,
          if f xy.1 = c ∧ (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m hm, transcriptBefore s t xy')) = (xy, (v, π)) then
            (treeLaw T).pmf xy' else 0 := by
      intro xy; by_cases hf : f xy.1 = c <;> simp [hf]
    simp_rw [hpush]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro xy' _
    rw [Finset.sum_eq_single xy']
    · by_cases hf : f xy'.1 = c <;> simp [hf]
    · intro xy _ hne
      by_cases hf : f xy.1 = c <;> simp [hf, hne.symm]
    · simp
  rw [hnum, Finset.sum_div]
  have hstep : ∀ xy : TreeInput T 0 × TreeInput T 1,
      (if f xy.1 = c then
        ((treeLaw T).map fun xy' =>
          (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m hm, transcriptBefore s t xy'))).pmf (xy, (v, π))
      else 0) /
      ((treeLaw T).map fun xy' =>
        (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m hm, transcriptBefore s t xy'))).snd.pmf (v, π) =
      if f xy.1 = c then ((uniformOn A hA).prod (uniformOn B hB)).pmf xy else 0 := by
    intro xy
    by_cases hf : f xy.1 = c
    · simp only [hf, ↓reduceIte]
      have hc := condDist_pmf _ hpos_full xy
      have h2 := congrArg (fun d : ProbDist (TreeInput T 0 × TreeInput T 1) => d.pmf xy) hcond.2
      exact hc.symm.trans h2
    · simp [hf]
  simp_rw [hstep]
  have hmap : (((uniformOn A hA).prod (uniformOn B hB)).map fun xy => f xy.1).pmf c =
      ((uniformOn A hA).map f).pmf c := by
    rw [prod_map_fst]
  exact hmap

/-- Symmetric version for Bob's `Y`: conditioning `treeLaw T` on `(V_{m-1} = v, Π_{<t} = π)`
and projecting to `Y` gives `uniformOn B`. -/
theorem condDist_treeLaw_snd {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : ℕ) (hm : m ≤ T) (t : ℕ)
    (v : Fin m → Bool) (π : DeliveredBefore mask t → Bool)
    (A : Finset (TreeInput T 0)) (B : Finset (TreeInput T 1))
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hiff : ∀ x y, ((treeProtocol T).prefix x y m hm, transcriptBefore s t (x, y)) = (v, π) ↔
      x ∈ A ∧ y ∈ B)
    {γ : Type*} [Fintype γ] [Nonempty γ] (f : TreeInput T 1 → γ) :
    condDist ((treeLaw T).map fun xy =>
      (f xy.2, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))) (v, π) =
      (uniformOn B hB).map f := by
  classical
  have hcond := uniform_prod_cond_rectangle
    (fun xy : TreeInput T 0 × TreeInput T 1 =>
      ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))
    (v, π) A B hiff hA hB
  have hpos_full := hcond.1
  have hpos_f : 0 < ((treeLaw T).map fun xy =>
      (f xy.2, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))).snd.pmf (v, π) := by
    rw [probDist_map_snd]; rw [probDist_map_snd] at hpos_full; exact hpos_full
  apply probDist_eq_of_pmf'; intro c
  rw [condDist_pmf _ hpos_f, probDist_map_snd]
  have hden : ((treeLaw T).map fun xy =>
      ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy)).pmf (v, π) =
      ((treeLaw T).map fun xy =>
        (xy, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))).snd.pmf (v, π) := by
    rw [probDist_map_snd]
  rw [hden]
  have hnum : ((treeLaw T).map fun xy =>
      (f xy.2, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))).pmf (c, (v, π)) =
      ∑ xy : TreeInput T 0 × TreeInput T 1,
        if f xy.2 = c then
          ((treeLaw T).map fun xy' =>
            (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m hm, transcriptBefore s t xy'))).pmf (xy, (v, π))
        else 0 := by
    simp only [ProbDist.map]
    have hpush : ∀ xy : TreeInput T 0 × TreeInput T 1,
        (if f xy.2 = c then
          ∑ xy' : TreeInput T 0 × TreeInput T 1,
            if (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m hm, transcriptBefore s t xy')) = (xy, (v, π)) then
              (treeLaw T).pmf xy' else 0
        else 0) =
        ∑ xy' : TreeInput T 0 × TreeInput T 1,
          if f xy.2 = c ∧ (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m hm, transcriptBefore s t xy')) = (xy, (v, π)) then
            (treeLaw T).pmf xy' else 0 := by
      intro xy; by_cases hf : f xy.2 = c <;> simp [hf]
    simp_rw [hpush]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro xy' _
    rw [Finset.sum_eq_single xy']
    · by_cases hf : f xy'.2 = c <;> simp [hf]
    · intro xy _ hne
      by_cases hf : f xy.2 = c <;> simp [hf, hne.symm]
    · simp
  rw [hnum, Finset.sum_div]
  have hstep : ∀ xy : TreeInput T 0 × TreeInput T 1,
      (if f xy.2 = c then
        ((treeLaw T).map fun xy' =>
          (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m hm, transcriptBefore s t xy'))).pmf (xy, (v, π))
      else 0) /
      ((treeLaw T).map fun xy' =>
        (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m hm, transcriptBefore s t xy'))).snd.pmf (v, π) =
      if f xy.2 = c then ((uniformOn A hA).prod (uniformOn B hB)).pmf xy else 0 := by
    intro xy
    by_cases hf : f xy.2 = c
    · simp only [hf, ↓reduceIte]
      have hc := condDist_pmf _ hpos_full xy
      have h2 := congrArg (fun d : ProbDist (TreeInput T 0 × TreeInput T 1) => d.pmf xy) hcond.2
      exact hc.symm.trans h2
    · simp [hf]
  simp_rw [hstep]
  have hmap : (((uniformOn A hA).prod (uniformOn B hB)).map fun xy => f xy.2).pmf c =
      ((uniformOn B hB).map f).pmf c := by
    rw [prod_map_snd]
  exact hmap

/-- Non-dependent masked subtree projection: keeps labels inside `childSubtreeNodes T owner m v b`
and sets all other labels to `false`. Has the exact same Shannon entropy as the restricted function! -/
def maskSubtree (T owner : ℕ) (m : Fin T) (v : Fin m.val → Bool) (b : Bool)
    (f : TreeNode T owner → Bool) : TreeNode T owner → Bool :=
  fun u => if u ∈ childSubtreeNodes T owner m v b then f u else false

/-- `maskSubtree` has the exact same Shannon entropy as restricting to `childSubtreeNodes`. -/
theorem shannonEntropy_maskSubtree {T owner : ℕ} (m : Fin T) (v : Fin m.val → Bool) (b : Bool)
    (P : ProbDist (TreeInput T owner)) :
    shannonEntropy (P.map fun x => maskSubtree T owner m v b x.labels) =
      shannonEntropy (P.map fun x => fun u : childSubtreeNodes T owner m v b => x.labels u.1) := by
  let ext : (childSubtreeNodes T owner m v b → Bool) → (TreeNode T owner → Bool) :=
    fun g u => if hu : u ∈ childSubtreeNodes T owner m v b then g ⟨u, hu⟩ else false
  let res : (TreeNode T owner → Bool) → (childSubtreeNodes T owner m v b → Bool) :=
    fun f u => f u.1
  have h1 : P.map (fun x => maskSubtree T owner m v b x.labels) =
      (P.map fun x => fun u : childSubtreeNodes T owner m v b => x.labels u.1).map ext := by
    rw [probDist_map_map]; congr 1
  have h2 : P.map (fun x => fun u : childSubtreeNodes T owner m v b => x.labels u.1) =
      (P.map fun x => maskSubtree T owner m v b x.labels).map res := by
    rw [probDist_map_map]; congr 1; funext x
    dsimp only [Function.comp_apply, maskSubtree, res]
    funext u; simp [u.2]
  apply le_antisymm
  · rw [h1]; exact Bridge.shannonEntropy_map_le ext _
  · rw [h2]; exact Bridge.shannonEntropy_map_le res _

/-- For any fixed `m` (Bob's move, `m.val % 2 = 1`), conditioning `maskSubtree X` on `(V_{m-1}, B_m, Π)`
equals conditioning on `(V_{m-1}, Π)` (since `B_m = Y_{V_{m-1}} ⊥ X | (V_{m-1}, Π)`). -/
theorem condEntropy_maskSubtreeX_drop_Bm {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (hm : m.val % 2 = 1) (t : ℕ) :
    condEntropy ((treeLaw T).map fun xy =>
      (maskSubtree T 0 m ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
        (!((treeProtocol T).transcript xy.1 xy.2 m)) xy.1.labels,
       (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le,
         (treeProtocol T).transcript xy.1 xy.2 m), transcriptBefore s t xy))) =
    distExpect (treeLaw T) (fun xy =>
      shannonEntropy (condDist ((treeLaw T).map fun xy' =>
        ((fun u : childSubtreeNodes T 0 m
            ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
            (!((treeProtocol T).transcript xy.1 xy.2 m)) => xy'.1.labels u.1),
         ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s t xy')))
        ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy))) := by
  -- Evaluate LHS via `condEntropy_eq_expect`, showing that for each `(v, b, π)` with positive pmf,
  -- the conditional law of `X` given `(V_{m-1} = v, B_m = b, Π_{<t} = π)` equals `uniformOn A`
  -- (the SAME `A` as given `(V_{m-1} = v, Π_{<t} = π)`!), because `B_m = Y_v` only restricts `B`!
  rw [condEntropy_eq_expect]
  let J := (treeLaw T).map fun xy =>
    (maskSubtree T 0 m ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
      (!((treeProtocol T).transcript xy.1 xy.2 m)) xy.1.labels,
     (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le,
       (treeProtocol T).transcript xy.1 xy.2 m), transcriptBefore s t xy))
  have hJsnd : J.snd = (treeLaw T).map fun xy =>
      (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le,
        (treeProtocol T).transcript xy.1 xy.2 m), transcriptBefore s t xy) :=
    probDist_map_snd _ _ _
  rw [hJsnd, distExpect_map]
  -- Pointwise equality on the support of `treeLaw T`
  unfold distExpect
  apply Finset.sum_congr rfl; intro xy _
  congr 1
  set v := (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le
  set b := (treeProtocol T).transcript xy.1 xy.2 m
  set π := transcriptBefore s t xy
  have hpos_vπ : 0 < ((treeLaw T).map fun xy' =>
      (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s t xy'))).snd.pmf (v, π) := by
    rw [probDist_map_snd]; simp only [ProbDist.map]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun xy' _ => by
      split_ifs; exact (treeLaw T).nonneg xy'; exact le_rfl) (Finset.mem_univ xy))
    simp only [v, π, ↓reduceIte, treeLaw, ProbDist.prod, ProbDist.uniform]
    have h0 : 0 < Fintype.card (TreeInput T 0) := Fintype.card_pos
    have h1 : 0 < Fintype.card (TreeInput T 1) := Fintype.card_pos
    positivity
  obtain ⟨A, B, hA, hB, hiff, _⟩ := treeLaw_cond_prefix_prod s m.val m.isLt.le t v π hpos_vπ
  -- On `{V_{m-1} = v, Π_{<t} = π}`, `B_m = y ⟨m, hm⟩ v` depends ONLY on `y`!
  let B' : Finset (TreeInput T 1) := B.filter fun y => y ⟨m, hm⟩ v = b
  have hiff' : ∀ x y, (((treeProtocol T).prefix x y m.val m.isLt.le, (treeProtocol T).transcript x y m),
      transcriptBefore s t (x, y)) = ((v, b), π) ↔ x ∈ A ∧ y ∈ B' := by
    intro x y
    constructor
    · intro h
      have hv : (treeProtocol T).prefix x y m.val m.isLt.le = v := congrArg (fun q => q.1.1) h
      have hbm : (treeProtocol T).transcript x y m = b := congrArg (fun q => q.1.2) h
      have hπ : transcriptBefore s t (x, y) = π := congrArg Prod.snd h
      have hvπ : ((treeProtocol T).prefix x y m.val m.isLt.le, transcriptBefore s t (x, y)) = (v, π) :=
        Prod.ext hv hπ
      obtain ⟨hx, hy⟩ := (hiff x y).mp hvπ
      have hstep := (treeProtocol T).transcript_step x y m
      have hne0 : ¬ (m.val % 2 = 0) := by omega
      simp only [hne0, ↓reduceIte] at hstep
      have hpref_eq : (fun j : Fin m.val => (treeProtocol T).transcript x y (Fin.castLE m.isLt.le j)) = v := by
        rw [← hv]; funext j
        exact (treeProtocol T).prefix_castLE x y m.isLt.le le_rfl j
      rw [hpref_eq] at hstep
      refine ⟨hx, Finset.mem_filter.mpr ⟨hy, ?_⟩⟩
      simp only [treeProtocol, hm, ↓reduceDIte] at hstep
      exact hstep.symm.trans hbm
    · intro ⟨hx, hy'⟩
      obtain ⟨hy, hby⟩ := Finset.mem_filter.mp hy'
      have hvπ := (hiff x y).mpr ⟨hx, hy⟩
      have hv : (treeProtocol T).prefix x y m.val m.isLt.le = v := congrArg Prod.fst hvπ
      have hπ : transcriptBefore s t (x, y) = π := congrArg Prod.snd hvπ
      have hstep := (treeProtocol T).transcript_step x y m
      have hne0 : ¬ (m.val % 2 = 0) := by omega
      simp only [hne0, ↓reduceIte] at hstep
      have hpref_eq : (fun j : Fin m.val => (treeProtocol T).transcript x y (Fin.castLE m.isLt.le j)) = v := by
        rw [← hv]; funext j
        exact (treeProtocol T).prefix_castLE x y m.isLt.le le_rfl j
      rw [hpref_eq] at hstep
      have hbm : (treeProtocol T).transcript x y m = b := by
        simp only [treeProtocol, hm, ↓reduceDIte] at hstep
        exact hstep.trans hby
      exact Prod.ext (Prod.ext hv hbm) hπ
  have hB' : B'.Nonempty := ⟨xy.2, ((hiff' xy.1 xy.2).mp rfl).2⟩
  -- Both conditional distributions of `X` equal `uniformOn A hA`!
  have hcond_rhs := condDist_treeLaw_fst s m.val m.isLt.le t v π A B hA hB hiff
    (fun x => fun u : childSubtreeNodes T 0 m v (!b) => x.labels u.1)
  dsimp only
  rw [hcond_rhs, ← shannonEntropy_maskSubtree m v (!b) (uniformOn A hA)]
  congr 1
  -- Show `condDist J ((v, b), π) = (uniformOn A hA).map (maskSubtree T 0 m v (!b) ∘ TreeInput.labels)`!
  have hrect' := uniform_prod_cond_rectangle
    (fun xy' : TreeInput T 0 × TreeInput T 1 =>
      (((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, (treeProtocol T).transcript xy'.1 xy'.2 m),
        transcriptBefore s t xy'))
    ((v, b), π) A B' hiff' hA hB'
  have hpos_J : 0 < J.snd.pmf ((v, b), π) := by
    rw [hJsnd]; have := hrect'.1; rw [probDist_map_snd] at this; exact this
  apply probDist_eq_of_pmf'; intro f
  rw [condDist_pmf J hpos_J]
  have hnum : J.pmf (f, ((v, b), π)) =
      ∑ xy' : TreeInput T 0 × TreeInput T 1,
        if maskSubtree T 0 m v (!b) xy'.1.labels = f then
          ((treeLaw T).map fun xy'' =>
            (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
              (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy''))).pmf (xy', ((v, b), π))
        else 0 := by
    classical
    simp only [J, ProbDist.map]
    have hpush : ∀ xy' : TreeInput T 0 × TreeInput T 1,
        (if maskSubtree T 0 m v (!b) xy'.1.labels = f then
          ∑ xy'' : TreeInput T 0 × TreeInput T 1,
            if (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
              (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy'')) = (xy', ((v, b), π)) then
              (treeLaw T).pmf xy'' else 0
        else 0) =
        ∑ xy'' : TreeInput T 0 × TreeInput T 1,
          if maskSubtree T 0 m v (!b) xy'.1.labels = f ∧
             (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
              (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy'')) = (xy', ((v, b), π)) then
            (treeLaw T).pmf xy'' else 0 := by
      intro xy'; by_cases hf : maskSubtree T 0 m v (!b) xy'.1.labels = f <;> simp [hf]
    simp_rw [hpush]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro xy'' _
    rw [Finset.sum_eq_single xy'']
    · by_cases heq : (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
          (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy'') = ((v, b), π)
      · have hv : (treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le = v := congrArg (fun q => q.1.1) heq
        have hb : (treeProtocol T).transcript xy''.1 xy''.2 m = b := congrArg (fun q => q.1.2) heq
        simp [heq, hv, hb]
      · by_cases hf : maskSubtree T 0 m v (!b) xy''.1.labels = f <;> simp [heq, hf]
    · intro xy' _ hne
      by_cases hf : maskSubtree T 0 m v (!b) xy'.1.labels = f <;> simp [hf, hne.symm]
    · simp
  have hden : J.snd.pmf ((v, b), π) =
      ((treeLaw T).map fun xy'' =>
        (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
          (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy''))).snd.pmf ((v, b), π) := by
    rw [hJsnd, probDist_map_snd]
  rw [hnum, hden, Finset.sum_div]
  have hstep : ∀ xy' : TreeInput T 0 × TreeInput T 1,
      (if maskSubtree T 0 m v (!b) xy'.1.labels = f then
        ((treeLaw T).map fun xy'' =>
          (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
            (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy''))).pmf (xy', ((v, b), π))
      else 0) /
      ((treeLaw T).map fun xy'' =>
        (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
          (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy''))).snd.pmf ((v, b), π) =
      if maskSubtree T 0 m v (!b) xy'.1.labels = f then ((uniformOn A hA).prod (uniformOn B' hB')).pmf xy' else 0 := by
    intro xy'
    by_cases hf : maskSubtree T 0 m v (!b) xy'.1.labels = f
    · simp only [hf, ↓reduceIte]
      have hc := condDist_pmf _ hrect'.1 xy'
      exact hc.symm.trans (congrArg (fun d : ProbDist (TreeInput T 0 × TreeInput T 1) => d.pmf xy') hrect'.2)
    · simp only [hf, ↓reduceIte, zero_div]
  simp_rw [hstep]
  rw [Fintype.sum_prod_type]
  simp only [ProbDist.map, ProbDist.prod]
  apply Finset.sum_congr rfl; intro x _
  by_cases hf : maskSubtree T 0 m v (!b) x.labels = f
  · simp [hf, ← Finset.mul_sum, (uniformOn B' hB').sum_one]
  · simp [hf]

/-- Symmetric lemma for Bob's `Y` at Alice's move `m.val % 2 = 0`. -/
theorem condEntropy_maskSubtreeY_drop_Bm {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : Fin T) (hm : m.val % 2 = 0) (t : ℕ) :
    condEntropy ((treeLaw T).map fun xy =>
      (maskSubtree T 1 m ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
        (!((treeProtocol T).transcript xy.1 xy.2 m)) xy.2.labels,
       (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le,
         (treeProtocol T).transcript xy.1 xy.2 m), transcriptBefore s t xy))) =
    distExpect (treeLaw T) (fun xy =>
      shannonEntropy (condDist ((treeLaw T).map fun xy' =>
        ((fun u : childSubtreeNodes T 1 m
            ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
            (!((treeProtocol T).transcript xy.1 xy.2 m)) => xy'.2.labels u.1),
         ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s t xy')))
        ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le, transcriptBefore s t xy))) := by
  rw [condEntropy_eq_expect]
  let J := (treeLaw T).map fun xy =>
    (maskSubtree T 1 m ((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le)
      (!((treeProtocol T).transcript xy.1 xy.2 m)) xy.2.labels,
     (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le,
       (treeProtocol T).transcript xy.1 xy.2 m), transcriptBefore s t xy))
  have hJsnd : J.snd = (treeLaw T).map fun xy =>
      (((treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le,
        (treeProtocol T).transcript xy.1 xy.2 m), transcriptBefore s t xy) :=
    probDist_map_snd _ _ _
  rw [hJsnd, distExpect_map]
  unfold distExpect
  apply Finset.sum_congr rfl; intro xy _
  congr 1
  set v := (treeProtocol T).prefix xy.1 xy.2 m.val m.isLt.le
  set b := (treeProtocol T).transcript xy.1 xy.2 m
  set π := transcriptBefore s t xy
  have hpos_vπ : 0 < ((treeLaw T).map fun xy' =>
      (xy', ((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, transcriptBefore s t xy'))).snd.pmf (v, π) := by
    rw [probDist_map_snd]; simp only [ProbDist.map]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun xy' _ => by
      split_ifs; exact (treeLaw T).nonneg xy'; exact le_rfl) (Finset.mem_univ xy))
    simp only [v, π, ↓reduceIte, treeLaw, ProbDist.prod, ProbDist.uniform]
    have h0 : 0 < Fintype.card (TreeInput T 0) := Fintype.card_pos
    have h1 : 0 < Fintype.card (TreeInput T 1) := Fintype.card_pos
    positivity
  obtain ⟨A, B, hA, hB, hiff, _⟩ := treeLaw_cond_prefix_prod s m.val m.isLt.le t v π hpos_vπ
  let A' : Finset (TreeInput T 0) := A.filter fun x => x ⟨m, hm⟩ v = b
  have hiff' : ∀ x y, (((treeProtocol T).prefix x y m.val m.isLt.le, (treeProtocol T).transcript x y m),
      transcriptBefore s t (x, y)) = ((v, b), π) ↔ x ∈ A' ∧ y ∈ B := by
    intro x y
    constructor
    · intro h
      have hv : (treeProtocol T).prefix x y m.val m.isLt.le = v := congrArg (fun q => q.1.1) h
      have hbm : (treeProtocol T).transcript x y m = b := congrArg (fun q => q.1.2) h
      have hπ : transcriptBefore s t (x, y) = π := congrArg Prod.snd h
      have hvπ : ((treeProtocol T).prefix x y m.val m.isLt.le, transcriptBefore s t (x, y)) = (v, π) :=
        Prod.ext hv hπ
      obtain ⟨hx, hy⟩ := (hiff x y).mp hvπ
      have hstep := (treeProtocol T).transcript_step x y m
      simp only [hm, ↓reduceIte] at hstep
      have hpref_eq : (fun j : Fin m.val => (treeProtocol T).transcript x y (Fin.castLE m.isLt.le j)) = v := by
        rw [← hv]; funext j
        exact (treeProtocol T).prefix_castLE x y m.isLt.le le_rfl j
      rw [hpref_eq] at hstep
      refine ⟨Finset.mem_filter.mpr ⟨hx, ?_⟩, hy⟩
      simp only [treeProtocol, hm, ↓reduceDIte] at hstep
      exact hstep.symm.trans hbm
    · intro ⟨hx', hy⟩
      obtain ⟨hx, hbx⟩ := Finset.mem_filter.mp hx'
      have hvπ := (hiff x y).mpr ⟨hx, hy⟩
      have hv : (treeProtocol T).prefix x y m.val m.isLt.le = v := congrArg Prod.fst hvπ
      have hπ : transcriptBefore s t (x, y) = π := congrArg Prod.snd hvπ
      have hstep := (treeProtocol T).transcript_step x y m
      simp only [hm, ↓reduceIte] at hstep
      have hpref_eq : (fun j : Fin m.val => (treeProtocol T).transcript x y (Fin.castLE m.isLt.le j)) = v := by
        rw [← hv]; funext j
        exact (treeProtocol T).prefix_castLE x y m.isLt.le le_rfl j
      rw [hpref_eq] at hstep
      have hbm : (treeProtocol T).transcript x y m = b := by
        simp only [treeProtocol, hm, ↓reduceDIte] at hstep
        exact hstep.trans hbx
      exact Prod.ext (Prod.ext hv hbm) hπ
  have hA' : A'.Nonempty := ⟨xy.1, ((hiff' xy.1 xy.2).mp rfl).1⟩
  have hcond_rhs := condDist_treeLaw_snd s m.val m.isLt.le t v π A B hA hB hiff
    (fun y => fun u : childSubtreeNodes T 1 m v (!b) => y.labels u.1)
  dsimp only
  rw [hcond_rhs, ← shannonEntropy_maskSubtree m v (!b) (uniformOn B hB)]
  congr 1
  have hrect' := uniform_prod_cond_rectangle
    (fun xy' : TreeInput T 0 × TreeInput T 1 =>
      (((treeProtocol T).prefix xy'.1 xy'.2 m.val m.isLt.le, (treeProtocol T).transcript xy'.1 xy'.2 m),
        transcriptBefore s t xy'))
    ((v, b), π) A' B hiff' hA' hB
  have hpos_J : 0 < J.snd.pmf ((v, b), π) := by
    rw [hJsnd]; have := hrect'.1; rw [probDist_map_snd] at this; exact this
  apply probDist_eq_of_pmf'; intro f
  rw [condDist_pmf J hpos_J]
  have hnum : J.pmf (f, ((v, b), π)) =
      ∑ xy' : TreeInput T 0 × TreeInput T 1,
        if maskSubtree T 1 m v (!b) xy'.2.labels = f then
          ((treeLaw T).map fun xy'' =>
            (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
              (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy''))).pmf (xy', ((v, b), π))
        else 0 := by
    classical
    simp only [J, ProbDist.map]
    have hpush : ∀ xy' : TreeInput T 0 × TreeInput T 1,
        (if maskSubtree T 1 m v (!b) xy'.2.labels = f then
          ∑ xy'' : TreeInput T 0 × TreeInput T 1,
            if (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
              (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy'')) = (xy', ((v, b), π)) then
              (treeLaw T).pmf xy'' else 0
        else 0) =
        ∑ xy'' : TreeInput T 0 × TreeInput T 1,
          if maskSubtree T 1 m v (!b) xy'.2.labels = f ∧
             (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
              (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy'')) = (xy', ((v, b), π)) then
            (treeLaw T).pmf xy'' else 0 := by
      intro xy'; by_cases hf : maskSubtree T 1 m v (!b) xy'.2.labels = f <;> simp [hf]
    simp_rw [hpush]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro xy'' _
    rw [Finset.sum_eq_single xy'']
    · by_cases heq : (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
          (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy'') = ((v, b), π)
      · have hv : (treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le = v := congrArg (fun q => q.1.1) heq
        have hb : (treeProtocol T).transcript xy''.1 xy''.2 m = b := congrArg (fun q => q.1.2) heq
        simp [heq, hv, hb]
      · by_cases hf : maskSubtree T 1 m v (!b) xy''.2.labels = f <;> simp [heq, hf]
    · intro xy' _ hne
      by_cases hf : maskSubtree T 1 m v (!b) xy'.2.labels = f <;> simp [hf, hne.symm]
    · simp
  have hden : J.snd.pmf ((v, b), π) =
      ((treeLaw T).map fun xy'' =>
        (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
          (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy''))).snd.pmf ((v, b), π) := by
    rw [hJsnd, probDist_map_snd]
  rw [hnum, hden, Finset.sum_div]
  have hstep : ∀ xy' : TreeInput T 0 × TreeInput T 1,
      (if maskSubtree T 1 m v (!b) xy'.2.labels = f then
        ((treeLaw T).map fun xy'' =>
          (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
            (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy''))).pmf (xy', ((v, b), π))
      else 0) /
      ((treeLaw T).map fun xy'' =>
        (xy'', (((treeProtocol T).prefix xy''.1 xy''.2 m.val m.isLt.le,
          (treeProtocol T).transcript xy''.1 xy''.2 m), transcriptBefore s t xy''))).snd.pmf ((v, b), π) =
      if maskSubtree T 1 m v (!b) xy'.2.labels = f then ((uniformOn A' hA').prod (uniformOn B hB)).pmf xy' else 0 := by
    intro xy'
    by_cases hf : maskSubtree T 1 m v (!b) xy'.2.labels = f
    · simp only [hf, ↓reduceIte]
      have hc := condDist_pmf _ hrect'.1 xy'
      exact hc.symm.trans (congrArg (fun d : ProbDist (TreeInput T 0 × TreeInput T 1) => d.pmf xy') hrect'.2)
    · simp only [hf, ↓reduceIte, zero_div]
  simp_rw [hstep]
  rw [Fintype.sum_prod_type_right]
  simp only [ProbDist.map, ProbDist.prod]
  apply Finset.sum_congr rfl; intro y _
  by_cases hf : maskSubtree T 1 m v (!b) y.labels = f
  · simp [hf, ← Finset.sum_mul, (uniformOn A' hA').sum_one]
  · simp [hf]

set_option maxHeartbeats 1200000 in
/-- The delivered-bit budget for the full conditional off-path information. The
marginal sibling-subtree deficits are bounded individually by this full information. -/
theorem noiseless_full_offPath_budgets {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) :
    ((T : ℝ) - pathEntropyErr s + fullOffPathWasteA s + fullOffPathWasteB s ≤
      (Fintype.card (Delivered mask) : ℝ)) ∧
    offPathWasteA s ≤ fullOffPathWasteA s ∧ offPathWasteB s ≤ fullOffPathWasteB s := by
  -- 1. `H(Π_{<N}) ≤ |DeliveredBefore mask N| = |Delivered mask|`
  have hM : shannonEntropy ((treeLaw T).map (transcriptBefore s N)) ≤ (Fintype.card (Delivered mask) : ℝ) := by
    have h1 : shannonEntropy ((treeLaw T).map (transcriptBefore s N)) ≤ (Fintype.card (DeliveredBefore mask N) : ℝ) := by
      have hle := shannonEntropy_le_card_bits ((treeLaw T).map (transcriptBefore s N))
      convert hle using 1
    have hcard : Fintype.card (DeliveredBefore mask N) = Fintype.card (Delivered mask) := by
      apply Fintype.card_congr
      exact { toFun := Subtype.val, invFun := fun d => ⟨d, d.1.isLt⟩,
              left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    rw [hcard] at h1; exact h1
  -- 2. `H(Π_{<N}) = (H(X|Y) - H(X|Y, Π)) + (H(Y|X) - H(Y|X, Π))`
  have hsplit := noiseless_transcript_entropy_split s N le_rfl
  -- 3. Decompose `H(X|Y) - H(X|Y, Π) = (H(P|Y) - H(P|Y, Π)) + (H(X|P, Y) - H(X|P, Y, Π))`
  -- Since `P` is a function of `(X, Y)`, `H(X, P | Y) = H(X | Y)` and `H(X, P | Y, Π) = H(X | Y, Π)`!
  have hA_chain :
      condEntropy ((treeLaw T).map fun xy => (xy.1, xy.2)) -
      condEntropy ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s N xy))) =
      (condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.2)) -
       condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy)))) +
      (condEntropy ((treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, xy.2))) -
       condEntropy ((treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy))))) := by
    have hp1 := condEntropy_pair ((treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, xy.2)))
    have hp2 := condEntropy_pair ((treeLaw T).map fun xy => (((treeProtocol T).transcript xy.1 xy.2), (xy.1, xy.2)))
    have hdet1 : condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, xy.2))) = 0 := by
      have h := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.1, xy.2))
        (fun q => (treeProtocol T).transcript q.1 q.2)
      rw [probDist_map_map] at h; exact h
    have hswap1 := condEntropy_map_equiv_fst
      ((treeLaw T).map fun xy => ((xy.1, (treeProtocol T).transcript xy.1 xy.2), xy.2))
      (Equiv.prodComm (TreeInput T 0) (Fin T → Bool))
    simp only [probDist_map_map, Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp1 hp2 hswap1
    have hEq1 : condEntropy ((treeLaw T).map fun xy => (xy.1, xy.2)) =
        condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.2)) +
        condEntropy ((treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, xy.2))) := by
      linarith
    have hp3 := condEntropy_pair ((treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy))))
    have hp4 := condEntropy_pair ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, (xy.2, transcriptBefore s N xy))))
    have hdet2 : condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, (xy.2, transcriptBefore s N xy)))) = 0 := by
      have h := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s N xy)))
        (fun q => (treeProtocol T).transcript q.1 q.2.1)
      rw [probDist_map_map] at h; exact h
    have hswap2 := condEntropy_map_equiv_fst
      ((treeLaw T).map fun xy => ((xy.1, (treeProtocol T).transcript xy.1 xy.2), (xy.2, transcriptBefore s N xy)))
      (Equiv.prodComm (TreeInput T 0) (Fin T → Bool))
    simp only [probDist_map_map, Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp3 hp4 hswap2
    have hEq2 : condEntropy ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s N xy))) =
        condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy))) +
        condEntropy ((treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy)))) := by
      linarith
    linarith
  have hB_chain :
      condEntropy ((treeLaw T).map fun xy => (xy.2, xy.1)) -
      condEntropy ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s N xy))) =
      (condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.1)) -
       condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy)))) +
      (condEntropy ((treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, xy.1))) -
       condEntropy ((treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy))))) := by
    have hp1 := condEntropy_pair ((treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, xy.1)))
    have hp2 := condEntropy_pair ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.2, xy.1)))
    have hdet1 : condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.2, xy.1))) = 0 := by
      have h := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.2, xy.1))
        (fun q => (treeProtocol T).transcript q.2 q.1)
      rw [probDist_map_map] at h; exact h
    have hswap1 := condEntropy_map_equiv_fst
      ((treeLaw T).map fun xy => ((xy.2, (treeProtocol T).transcript xy.1 xy.2), xy.1))
      (Equiv.prodComm (TreeInput T 1) (Fin T → Bool))
    simp only [probDist_map_map, Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp1 hp2 hswap1
    have hEq1 : condEntropy ((treeLaw T).map fun xy => (xy.2, xy.1)) =
        condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, xy.1)) +
        condEntropy ((treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, xy.1))) := by
      linarith
    have hp3 := condEntropy_pair ((treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy))))
    have hp4 := condEntropy_pair ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.2, (xy.1, transcriptBefore s N xy))))
    have hdet2 : condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.2, (xy.1, transcriptBefore s N xy)))) = 0 := by
      have h := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s N xy)))
        (fun q => (treeProtocol T).transcript q.2.1 q.1)
      rw [probDist_map_map] at h; exact h
    have hswap2 := condEntropy_map_equiv_fst
      ((treeLaw T).map fun xy => ((xy.2, (treeProtocol T).transcript xy.1 xy.2), (xy.1, transcriptBefore s N xy)))
      (Equiv.prodComm (TreeInput T 1) (Fin T → Bool))
    simp only [probDist_map_map, Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp3 hp4 hswap2
    have hEq2 : condEntropy ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s N xy))) =
        condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy))) +
        condEntropy ((treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy)))) := by
      linarith
    linarith
  -- 4. Exact values of `H(X | P, Y) = |TreeNode T 0| - |AlicePath|` and `H(Y | P, X) = |TreeNode T 1| - |BobPath|`
  have hX_ent : condEntropy ((treeLaw T).map fun xy => (xy.1, xy.2)) = (Fintype.card (TreeNode T 0) : ℝ) := by
    have h1 : (treeLaw T).map (fun xy => (xy.1, xy.2)) =
        (ProbDist.uniform : ProbDist (TreeInput T 0)).prod (ProbDist.uniform : ProbDist (TreeInput T 1)) := by
      unfold treeLaw; exact probDist_map_id _
    rw [h1, condEntropy_prod, ← Bridge.shannonEntropy_map_equiv (treeLabelsEquiv T 0)]
    have hunif : (ProbDist.uniform : ProbDist (TreeInput T 0)).map (treeLabelsEquiv T 0) =
        (ProbDist.uniform : ProbDist (TreeNode T 0 → Bool)) := by
      apply probDist_eq_of_pmf'; intro f
      simp only [ProbDist.map, ProbDist.uniform]
      rw [Finset.sum_eq_single ((treeLabelsEquiv T 0).symm f)]
      · simp [Fintype.card_congr (treeLabelsEquiv T 0)]
      · intro x _ hne
        have : (treeLabelsEquiv T 0) x ≠ f := fun h => hne ((treeLabelsEquiv T 0).symm_apply_eq.mpr h.symm).symm
        simp [this]
      · simp
    rw [hunif]
    exact shannonEntropy_uniform_bits
  have hY_ent : condEntropy ((treeLaw T).map fun xy => (xy.2, xy.1)) = (Fintype.card (TreeNode T 1) : ℝ) := by
    have h1 : (treeLaw T).map (fun xy => (xy.2, xy.1)) =
        (ProbDist.uniform : ProbDist (TreeInput T 1)).prod (ProbDist.uniform : ProbDist (TreeInput T 0)) := by
      apply probDist_eq_of_pmf'; intro ⟨y, x⟩
      simp only [ProbDist.map, treeLaw, ProbDist.prod, ProbDist.uniform]
      rw [Finset.sum_eq_single (x, y)]
      · simp [mul_comm]
      · intro xy _ hne
        have : ¬ (xy.2, xy.1) = (y, x) := fun h => hne (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        simp [this]
      · simp
    rw [h1, condEntropy_prod, ← Bridge.shannonEntropy_map_equiv (treeLabelsEquiv T 1)]
    have hunif : (ProbDist.uniform : ProbDist (TreeInput T 1)).map (treeLabelsEquiv T 1) =
        (ProbDist.uniform : ProbDist (TreeNode T 1 → Bool)) := by
      apply probDist_eq_of_pmf'; intro f
      simp only [ProbDist.map, ProbDist.uniform]
      rw [Finset.sum_eq_single ((treeLabelsEquiv T 1).symm f)]
      · simp [Fintype.card_congr (treeLabelsEquiv T 1)]
      · intro y _ hne
        have : (treeLabelsEquiv T 1) y ≠ f := fun h => hne ((treeLabelsEquiv T 1).symm_apply_eq.mpr h.symm).symm
        simp [this]
      · simp
    rw [hunif]
    exact shannonEntropy_uniform_bits
  -- 5. Bound `H(X | P, Y) - H(X | P, Y, Π) ≥ W_A` using `bit_deficit_disjoint_sum`!
  -- Notice `H(X | P, Y) = H(X | Y) - H(P | Y) = |TreeNode T 0| - |{t : Fin T // t.val % 2 = 0}|`!
  -- And on each `(p, y, π)`, `X` has fixed values on `{pathNode p t | t.val % 2 = 0}` (size `|AlicePath|`),
  -- so `H(X | P = p, Y = y, Π = π) = H(X_{non-path} | P = p, Y = y, Π = π)`,
  -- whence `(|TreeNode T 0| - |AlicePath|) - H(X | P = p, Y = y, Π = π) = |non-path| - H(X_{non-path} | ...)`
  -- `≥ ∑_{m : m.val % 2 = 1} (|SiblingSubtree p m| - H(X_{SiblingSubtree p m} | P = p, Y = y, Π = π))`!
  have hWA : offPathWasteA s ≤
      condEntropy ((treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, xy.2))) -
      condEntropy ((treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy)))) := by
    -- Rewrite `H(X | P, Y)` as `|TreeNode T 0| - |{t : Fin T // t.val % 2 = 0}|`
    have hH_XPY : condEntropy ((treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, xy.2))) =
        (Fintype.card (TreeNode T 0) : ℝ) - (Fintype.card {t : Fin T // t.val % 2 = 0} : ℝ) := by
      have hp1 := condEntropy_pair ((treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, xy.2)))
      have hp2 := condEntropy_pair ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, xy.2)))
      have hdet1 : condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.1, xy.2))) = 0 := by
        have h := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.1, xy.2))
          (fun q => (treeProtocol T).transcript q.1 q.2)
        rw [probDist_map_map] at h; exact h
      have hswap1 := condEntropy_map_equiv_fst
        ((treeLaw T).map fun xy => ((xy.1, (treeProtocol T).transcript xy.1 xy.2), xy.2))
        (Equiv.prodComm (TreeInput T 0) (Fin T → Bool))
      simp only [probDist_map_map, Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp1 hp2 hswap1
      linarith [hX_ent, tree_path_entropy_given_bob T]
    rw [hH_XPY, condEntropy_eq_expect]
    -- Apply `bit_deficit_disjoint_sum` on each atom `(p, y, π)` of `(P, Y, Π)`!
    let Jfull := (treeLaw T).map fun xy => (xy.1, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy)))
    have hpoint : ∀ c : (Fin T → Bool) × (TreeInput T 1 × (DeliveredBefore mask N → Bool)),
        0 < Jfull.snd.pmf c →
        ∑ m : {m : Fin T // m.val % 2 = 1},
          (((childSubtreeNodes T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1))).card : ℝ) -
            shannonEntropy ((condDist Jfull c).map fun x =>
              fun u : childSubtreeNodes T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) => x.labels u.1)) ≤
        ((Fintype.card (TreeNode T 0) : ℝ) - (Fintype.card {t : Fin T // t.val % 2 = 0} : ℝ)) -
          shannonEntropy (condDist Jfull c) := by
      intro ⟨p, y, π⟩ hcpos
      -- On `condDist Jfull (p, y, π)`, every `x` with positive pmf satisfies `x.labels (pathNode p t) = p t.1`!
      let pathSet : Finset (TreeNode T 0) := Finset.univ.image (pathNode p)
      let nonPath := {u : TreeNode T 0 // u ∉ pathSet}
      have hpath_card : pathSet.card = Fintype.card {t : Fin T // t.val % 2 = 0} := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_univ
        · intro t₁ t₂ heq
          exact congrArg Sigma.fst heq
      have hnonPath_card : (Fintype.card nonPath : ℝ) =
          (Fintype.card (TreeNode T 0) : ℝ) - (Fintype.card {t : Fin T // t.val % 2 = 0} : ℝ) := by
        have hnat : Fintype.card nonPath + pathSet.card = Fintype.card (TreeNode T 0) := by
          have : Fintype.card nonPath = (Finset.univ \ pathSet).card := by
            rw [Fintype.card_subtype]; congr 1; ext u; simp
          rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          have := Finset.card_le_univ pathSet
          omega
        rw [hpath_card] at hnat
        have : (Fintype.card nonPath : ℝ) + (Fintype.card {t : Fin T // t.val % 2 = 0} : ℝ) =
            (Fintype.card (TreeNode T 0) : ℝ) := by exact_mod_cast hnat
        linarith
      -- `shannonEntropy (condDist Jfull (p, y, π)) = shannonEntropy ((condDist Jfull (p, y, π)).map (restrict nonPath))`
      have hH_eq : shannonEntropy (condDist Jfull (p, y, π)) =
          shannonEntropy ((condDist Jfull (p, y, π)).map fun x => fun u : nonPath => x.labels u.1) := by
        apply le_antisymm _ (Bridge.shannonEntropy_map_le _ _)
        -- Reconstruct `x` from `x|_{nonPath}` on the support of `condDist Jfull (p, y, π)`!
        let recon : (nonPath → Bool) → TreeInput T 0 := fun g =>
          (treeLabelsEquiv T 0).symm fun u =>
            if hu : u ∈ pathSet then p u.1.1 else g ⟨u, hu⟩
        have hrecon : ((condDist Jfull (p, y, π)).map fun x => fun u : nonPath => x.labels u.1).map recon =
            condDist Jfull (p, y, π) := by
          rw [probDist_map_map]
          apply probDist_eq_of_pmf'; intro x
          simp only [ProbDist.map, Function.comp_apply]
          have hsupp : ∀ x' : TreeInput T 0, (condDist Jfull (p, y, π)).pmf x' ≠ 0 →
              recon (fun u : nonPath => x'.labels u.1) = x' := by
            intro x' hx'
            have hJpos : Jfull.pmf (x', (p, y, π)) ≠ 0 := by
              rw [condDist_pmf _ hcpos] at hx'
              intro h0; exact hx' (by rw [h0, zero_div])
            have htr : (treeProtocol T).transcript x' y = p := by
              by_contra hne
              apply hJpos
              simp only [Jfull, ProbDist.map]
              apply Finset.sum_eq_zero; intro xy _
              by_cases hx1 : xy.1 = x' <;> by_cases hy1 : xy.2 = y
              · have : xy = (x', y) := Prod.ext hx1 hy1
                subst this; simp [hne]
              · simp [hy1]
              · simp [hx1]
              · simp [hx1]
            apply (treeLabelsEquiv T 0).injective
            funext u
            dsimp only [recon]
            rw [Equiv.apply_symm_apply]
            by_cases hu : u ∈ pathSet
            · simp only [hu, ↓reduceDIte]
              rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
              have hstep := (treeProtocol T).transcript_step x' y t.1
              rw [htr] at hstep
              simp only [t.2, ↓reduceIte, treeProtocol, ↓reduceDIte] at hstep
              exact hstep
            · simp [hu]; rfl
          have hterm : ∀ x' : TreeInput T 0,
              (if recon (fun u : nonPath => x'.labels u.1) = x then (condDist Jfull (p, y, π)).pmf x' else 0) =
              if x' = x then (condDist Jfull (p, y, π)).pmf x' else 0 := by
            intro x'
            by_cases h0 : (condDist Jfull (p, y, π)).pmf x' = 0
            · simp [h0]
            · rw [hsupp x' h0]
          trans (∑ x' : TreeInput T 0, if x' = x then (condDist Jfull (p, y, π)).pmf x' else 0)
          · exact Finset.sum_congr rfl fun x' _ => by convert hterm x'
          rw [Finset.sum_eq_single x]
          · simp
          · intro x' _ hne; simp [hne]
          · simp
        calc shannonEntropy (condDist Jfull (p, y, π))
            = shannonEntropy (((condDist Jfull (p, y, π)).map fun x => fun u : nonPath => x.labels u.1).map recon) := by
              rw [hrecon]
          _ ≤ shannonEntropy ((condDist Jfull (p, y, π)).map fun x => fun u : nonPath => x.labels u.1) :=
              Bridge.shannonEntropy_map_le recon _
      -- Apply `bit_deficit_disjoint_sum` to the sibling subtrees embedded inside `nonPath`!
      let S : {m : Fin T // m.val % 2 = 1} → Finset nonPath := fun m =>
        Finset.univ.filter fun u : nonPath =>
          u.1 ∈ childSubtreeNodes T 0 m.1 (fun j => p (Fin.castLE m.1.isLt.le j)) (!(p m.1))
      have hdisj : ∀ m₁ m₂ : {m : Fin T // m.val % 2 = 1}, m₁ ≠ m₂ → Disjoint (S m₁) (S m₂) := by
        intro m₁ m₂ hne
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        exact Finset.disjoint_left.mp (childSubtreeNodes_sibling_disjoint p (fun h => hne (Subtype.ext h))) h1 h2
      have hbd := bit_deficit_disjoint_sum S hdisj
        ((condDist Jfull (p, y, π)).map fun x => fun u : nonPath => x.labels u.1)
      rw [hnonPath_card, ← hH_eq] at hbd
      refine le_trans ?_ hbd
      apply le_of_eq
      apply Finset.sum_congr rfl; intro m _
      -- Bijection between `S m` and `childSubtreeNodes T 0 m.1 ...`
      let eSub : (S m) ≃ (childSubtreeNodes T 0 m.1 (fun j => p (Fin.castLE m.1.isLt.le j)) (!(p m.1))) :=
        { toFun := fun u => ⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩
          invFun := fun u => ⟨⟨u.1, by
            intro hmem; rcases Finset.mem_image.mp hmem with ⟨t, _, hEq⟩
            exact pathNode_not_mem_childSubtreeNodes_sibling p m.1 t (hEq ▸ u.2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hcard_eq : (S m).card = (childSubtreeNodes T 0 m.1 (fun j => p (Fin.castLE m.1.isLt.le j)) (!(p m.1))).card := by
        have := Fintype.card_congr eSub
        simpa [Fintype.card_coe] using this
      rw [hcard_eq]
      congr 1
      rw [probDist_map_map]
      let eFun : (S m → Bool) ≃ (childSubtreeNodes T 0 m.1 (fun j => p (Fin.castLE m.1.isLt.le j)) (!(p m.1)) → Bool) :=
        Equiv.arrowCongr eSub (Equiv.refl Bool)
      rw [← Bridge.shannonEntropy_map_equiv eFun, probDist_map_map]
      rfl
    -- Now average `hpoint` over `Jfull.snd` and use `condEntropy_conditioning_le` + `condEntropy_maskSubtreeX_drop_Bm`!
    have havg : ∑ m : {m : Fin T // m.val % 2 = 1},
        distExpect Jfull.snd (fun c =>
          ((childSubtreeNodes T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1))).card : ℝ) -
          shannonEntropy ((condDist Jfull c).map fun x =>
            maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels)) ≤
        ((Fintype.card (TreeNode T 0) : ℝ) - (Fintype.card {t : Fin T // t.val % 2 = 0} : ℝ)) -
          distExpect Jfull.snd (fun c => shannonEntropy (condDist Jfull c)) := by
      rw [← distExpect_finset_sum]
      calc distExpect Jfull.snd (fun c => ∑ m : {m : Fin T // m.val % 2 = 1},
              (((childSubtreeNodes T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1))).card : ℝ) -
               shannonEntropy ((condDist Jfull c).map fun x =>
                 maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels)))
          ≤ distExpect Jfull.snd (fun c =>
              ((Fintype.card (TreeNode T 0) : ℝ) - (Fintype.card {t : Fin T // t.val % 2 = 0} : ℝ)) -
              shannonEntropy (condDist Jfull c)) := by
            unfold distExpect
            apply Finset.sum_le_sum; intro c _
            by_cases hc0 : Jfull.snd.pmf c = 0
            · simp [hc0]
            · apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
              have hcpos : 0 < Jfull.snd.pmf c := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hc0)
              have hp := hpoint c hcpos
              refine le_trans ?_ hp
              apply le_of_eq; apply Finset.sum_congr rfl; intro m _
              congr 1; exact shannonEntropy_maskSubtree _ _ _ _
        _ = ((Fintype.card (TreeNode T 0) : ℝ) - (Fintype.card {t : Fin T // t.val % 2 = 0} : ℝ)) -
              distExpect Jfull.snd (fun c => shannonEntropy (condDist Jfull c)) := by
            rw [distExpect_sub, distExpect_const]
    refine le_trans ?_ havg
    unfold offPathWasteA
    apply Finset.sum_le_sum; intro m _
    unfold subtreeDeficitX
    rw [distExpect_sub, distExpect_sub]
    have hcard_eq : distExpect (treeLaw T) (fun xy =>
        ((childSubtreeNodes T 0 m.1 ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (!((treeProtocol T).transcript xy.1 xy.2 m.1))).card : ℝ)) =
        distExpect Jfull.snd (fun c =>
          ((childSubtreeNodes T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1))).card : ℝ)) := by
      have hJsnd : Jfull.snd = (treeLaw T).map fun xy =>
          ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy)) := probDist_map_snd _ _ _
      rw [hJsnd, distExpect_map]
      congr 1; funext xy
      have hpref : (fun j : Fin m.1.val => (treeProtocol T).transcript xy.1 xy.2 (Fin.castLE m.1.isLt.le j)) =
          (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le :=
        funext fun j => (treeProtocol T).prefix_castLE xy.1 xy.2 m.1.isLt.le le_rfl j
      rw [hpref]
    rw [hcard_eq]
    -- Show `H(maskSubtree X | P, Y, Π) ≤ H(maskSubtree X | V_{m-1}, B_m, Π) = E[H(X_sub | V_{m-1}, Π)]`!
    have hH_le : distExpect Jfull.snd (fun c =>
        shannonEntropy ((condDist Jfull c).map fun x =>
          maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels)) ≤
        distExpect (treeLaw T) (fun xy =>
          shannonEntropy (condDist ((treeLaw T).map fun xy' =>
            ((fun u : childSubtreeNodes T 0 m.1
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (!((treeProtocol T).transcript xy.1 xy.2 m.1)) => xy'.1.labels u.1),
             ((treeProtocol T).prefix xy'.1 xy'.2 m.1.val m.1.isLt.le, transcriptBefore s N xy')))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s N xy))) := by
      rw [← condEntropy_maskSubtreeX_drop_Bm s m.1 m.2 N]
      -- Identify LHS with `condEntropy (maskSubtree X | P, Y, Π)`
      let Jm := (treeLaw T).map fun xy =>
        (maskSubtree T 0 m.1 ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy.1.labels,
         ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy)))
      have hJm_eq : distExpect Jfull.snd (fun c =>
          shannonEntropy ((condDist Jfull c).map fun x =>
            maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels)) =
          condEntropy Jm := by
        rw [condEntropy_eq_expect]
        have hsnd_eq : Jm.snd = Jfull.snd := by rw [probDist_map_snd, probDist_map_snd]
        rw [hsnd_eq]
        unfold distExpect
        apply Finset.sum_congr rfl; intro c _
        by_cases hc0 : Jfull.snd.pmf c = 0
        · simp [hc0]
        · congr 1; apply congrArg shannonEntropy
          have hcpos : 0 < Jfull.snd.pmf c := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hc0)
          have hcpos_m : 0 < Jm.snd.pmf c := by rw [hsnd_eq]; exact hcpos
          apply probDist_eq_of_pmf'; intro f
          classical
          rw [condDist_pmf Jm hcpos_m, hsnd_eq]
          simp only [ProbDist.map]
          have h1 : ∀ x : TreeInput T 0,
              (if maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels = f then
                (condDist Jfull c).pmf x else 0) =
              (if maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels = f then
                Jfull.pmf (x, c) else 0) / Jfull.snd.pmf c := by
            intro x; by_cases hf : maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels = f
            · simp [hf, condDist_pmf Jfull hcpos]
            · simp [hf]
          trans (∑ x : TreeInput T 0,
              (if maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels = f then
                Jfull.pmf (x, c) else 0) / Jfull.snd.pmf c)
          · exact Finset.sum_congr rfl fun x _ => by convert h1 x
          rw [← Finset.sum_div]
          congr 1
          simp only [Jfull, Jm, ProbDist.map]
          have hpush : ∀ x : TreeInput T 0,
              (if maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels = f then
                ∑ xy : TreeInput T 0 × TreeInput T 1,
                  if (xy.1, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy))) = (x, c) then
                    (treeLaw T).pmf xy else 0
              else 0) =
              ∑ xy : TreeInput T 0 × TreeInput T 1,
                if maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels = f ∧
                   (xy.1, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy))) = (x, c) then
                  (treeLaw T).pmf xy else 0 := by
            intro x; by_cases hf : maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels = f <;> simp [hf]
          trans (∑ x : TreeInput T 0, ∑ xy : TreeInput T 0 × TreeInput T 1,
              if maskSubtree T 0 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) x.labels = f ∧
                 (xy.1, ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy))) = (x, c) then
                (treeLaw T).pmf xy else 0)
          · exact Finset.sum_congr rfl fun x _ => by convert hpush x
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro xy _
          rw [Finset.sum_eq_single xy.1]
          · by_cases heq : ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy)) = c
            · have hp : (treeProtocol T).transcript xy.1 xy.2 = c.1 := congrArg Prod.fst heq
              have hpref : (fun j : Fin m.1.val => c.1 (Fin.castLE m.1.isLt.le j)) =
                  (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le := by
                rw [← hp]; funext j; exact (treeProtocol T).prefix_castLE xy.1 xy.2 m.1.isLt.le le_rfl j
              simp [heq, hp, hpref]
            · simp [heq]
          · intro x _ hne; simp [hne.symm]
          · simp
      rw [hJm_eq]
      -- Now apply `condEntropy_conditioning_le` to `(maskSubtree X, (P, Y, Π), (V_{m-1}, B_m, Π))`!
      have hcond_le := condEntropy_conditioning_le ((treeLaw T).map fun xy =>
        (maskSubtree T 0 m.1 ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy.1.labels,
         (((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy)),
          (((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le,
            (treeProtocol T).transcript xy.1 xy.2 m.1), transcriptBefore s N xy))))
      rw [probDist_map_map, probDist_map_map] at hcond_le
      refine le_trans ?_ hcond_le
      -- Dropping redundant `((V_{m-1}, B_m), Π)` (which is a function of `(P, (Y, Π))`) preserves `condEntropy`!
      apply le_of_eq
      have hpair1 := condEntropy_pair ((treeLaw T).map fun xy =>
        ((((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le,
          (treeProtocol T).transcript xy.1 xy.2 m.1), transcriptBefore s N xy),
         (maskSubtree T 0 m.1 ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
           (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy.1.labels,
          ((treeProtocol T).transcript xy.1 xy.2, (xy.2, transcriptBefore s N xy)))))
      -- Simpler: use `condEntropy_map_equiv_snd` on the support? Even simpler: `H(A | (B, f(B))) = H(A | B)`!
      have hdrop_fn : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
          (P : ProbDist (α × β)) (f : β → γ),
          condEntropy (P.map fun p => (p.1, (p.2, f p.2))) = condEntropy P := by
        intro α β γ _ _ _ P f
        have hp1 := condEntropy_pair (P.map fun p => (f p.2, (p.1, p.2)))
        have hp2 := condEntropy_pair (P.map fun p => (p.1, (f p.2, p.2)))
        have hdet1 : condEntropy (P.map fun p => (f p.2, (p.1, p.2))) = 0 := by
          have h := condEntropy_det_zero P (fun p => f p.2)
          convert h using 2
        have hdet2 : condEntropy (P.map fun p => (f p.2, p.2)) = 0 := by
          have h := condEntropy_det_zero P.snd f
          have hPsnd : P.snd = P.map Prod.snd := by
            rw [← probDist_map_snd P Prod.fst Prod.snd]
            congr 1; exact (probDist_map_id P).symm
          rw [hPsnd, probDist_map_map] at h
          exact h
        have hswap := condEntropy_map_equiv_fst (P.map fun p => ((f p.2, p.1), p.2)) (Equiv.prodComm γ α)
        have hswap2 := condEntropy_map_equiv_snd (P.map fun p => (p.1, (f p.2, p.2))) (Equiv.prodComm γ β)
        simp only [probDist_map_map, Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp1 hp2 hswap hswap2
        have hPid : P.map (fun x => (x.1, x.2)) = P := probDist_map_id P
        rw [hPid] at hp1
        linarith
      exact (hdrop_fn Jm (fun c => ((fun j => c.1 (Fin.castLE m.1.isLt.le j), c.1 m.1), c.2.2))).symm.trans (by
        rw [probDist_map_map]; congr 2; funext xy
        have hpref : (fun j : Fin m.1.val => (treeProtocol T).transcript xy.1 xy.2 (Fin.castLE m.1.isLt.le j)) =
            (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le :=
          funext fun j => (treeProtocol T).prefix_castLE xy.1 xy.2 m.1.isLt.le le_rfl j
        simp [hpref])
    linarith
  -- 6. Completely symmetric bound `hWB` for Bob's off-path waste `W_B`!
  have hWB : offPathWasteB s ≤
      condEntropy ((treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, xy.1))) -
      condEntropy ((treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy)))) := by
    have hH_YPX : condEntropy ((treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, xy.1))) =
        (Fintype.card (TreeNode T 1) : ℝ) - (Fintype.card {t : Fin T // t.val % 2 = 1} : ℝ) := by
      have hp1 := condEntropy_pair ((treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, xy.1)))
      have hp2 := condEntropy_pair ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.2, xy.1)))
      have hdet1 : condEntropy ((treeLaw T).map fun xy => ((treeProtocol T).transcript xy.1 xy.2, (xy.2, xy.1))) = 0 := by
        have h := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.2, xy.1))
          (fun q => (treeProtocol T).transcript q.2 q.1)
        rw [probDist_map_map] at h; exact h
      have hswap1 := condEntropy_map_equiv_fst
        ((treeLaw T).map fun xy => ((xy.2, (treeProtocol T).transcript xy.1 xy.2), xy.1))
        (Equiv.prodComm (TreeInput T 1) (Fin T → Bool))
      simp only [probDist_map_map, Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp1 hp2 hswap1
      linarith [hY_ent, tree_path_entropy_given_alice T]
    rw [hH_YPX, condEntropy_eq_expect]
    let Jfull := (treeLaw T).map fun xy => (xy.2, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy)))
    have hpoint : ∀ c : (Fin T → Bool) × (TreeInput T 0 × (DeliveredBefore mask N → Bool)),
        0 < Jfull.snd.pmf c →
        ∑ m : {m : Fin T // m.val % 2 = 0},
          (((childSubtreeNodes T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1))).card : ℝ) -
            shannonEntropy ((condDist Jfull c).map fun y =>
              fun u : childSubtreeNodes T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) => y.labels u.1)) ≤
        ((Fintype.card (TreeNode T 1) : ℝ) - (Fintype.card {t : Fin T // t.val % 2 = 1} : ℝ)) -
          shannonEntropy (condDist Jfull c) := by
      intro ⟨p, x, π⟩ hcpos
      let pathSet : Finset (TreeNode T 1) := Finset.univ.image (pathNode p)
      let nonPath := {u : TreeNode T 1 // u ∉ pathSet}
      have hpath_card : pathSet.card = Fintype.card {t : Fin T // t.val % 2 = 1} := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_univ
        · intro t₁ t₂ heq; exact congrArg Sigma.fst heq
      have hnonPath_card : (Fintype.card nonPath : ℝ) =
          (Fintype.card (TreeNode T 1) : ℝ) - (Fintype.card {t : Fin T // t.val % 2 = 1} : ℝ) := by
        have hnat : Fintype.card nonPath + pathSet.card = Fintype.card (TreeNode T 1) := by
          have : Fintype.card nonPath = (Finset.univ \ pathSet).card := by
            rw [Fintype.card_subtype]; congr 1; ext u; simp
          rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
          have := Finset.card_le_univ pathSet
          omega
        rw [hpath_card] at hnat
        have : (Fintype.card nonPath : ℝ) + (Fintype.card {t : Fin T // t.val % 2 = 1} : ℝ) =
            (Fintype.card (TreeNode T 1) : ℝ) := by exact_mod_cast hnat
        linarith
      have hH_eq : shannonEntropy (condDist Jfull (p, x, π)) =
          shannonEntropy ((condDist Jfull (p, x, π)).map fun y => fun u : nonPath => y.labels u.1) := by
        apply le_antisymm _ (Bridge.shannonEntropy_map_le _ _)
        let recon : (nonPath → Bool) → TreeInput T 1 := fun g =>
          (treeLabelsEquiv T 1).symm fun u =>
            if hu : u ∈ pathSet then p u.1.1 else g ⟨u, hu⟩
        have hrecon : ((condDist Jfull (p, x, π)).map fun y => fun u : nonPath => y.labels u.1).map recon =
            condDist Jfull (p, x, π) := by
          rw [probDist_map_map]
          apply probDist_eq_of_pmf'; intro y
          simp only [ProbDist.map, Function.comp_apply]
          have hsupp : ∀ y' : TreeInput T 1, (condDist Jfull (p, x, π)).pmf y' ≠ 0 →
              recon (fun u : nonPath => y'.labels u.1) = y' := by
            intro y' hy'
            have hJpos : Jfull.pmf (y', (p, x, π)) ≠ 0 := by
              rw [condDist_pmf _ hcpos] at hy'
              intro h0; exact hy' (by rw [h0, zero_div])
            have htr : (treeProtocol T).transcript x y' = p := by
              by_contra hne
              apply hJpos
              simp only [Jfull, ProbDist.map]
              apply Finset.sum_eq_zero; intro xy _
              by_cases hx1 : xy.1 = x <;> by_cases hy1 : xy.2 = y'
              · have : xy = (x, y') := Prod.ext hx1 hy1
                subst this; simp [hne]
              · simp [hy1]
              · simp [hx1]
              · simp [hx1]
            apply (treeLabelsEquiv T 1).injective
            funext u
            dsimp only [recon]
            rw [Equiv.apply_symm_apply]
            by_cases hu : u ∈ pathSet
            · simp only [hu, ↓reduceDIte]
              rcases Finset.mem_image.mp hu with ⟨t, _, rfl⟩
              have hstep := (treeProtocol T).transcript_step x y' t.1
              rw [htr] at hstep
              simp only [treeProtocol, t.2, Nat.one_ne_zero, ↓reduceIte, ↓reduceDIte] at hstep
              exact hstep
            · simp [hu]; rfl
          have hterm : ∀ y' : TreeInput T 1,
              (if recon (fun u : nonPath => y'.labels u.1) = y then (condDist Jfull (p, x, π)).pmf y' else 0) =
              if y' = y then (condDist Jfull (p, x, π)).pmf y' else 0 := by
            intro y'
            by_cases h0 : (condDist Jfull (p, x, π)).pmf y' = 0
            · simp [h0]
            · rw [hsupp y' h0]
          trans (∑ y' : TreeInput T 1, if y' = y then (condDist Jfull (p, x, π)).pmf y' else 0)
          · exact Finset.sum_congr rfl fun y' _ => by convert hterm y'
          rw [Finset.sum_eq_single y]
          · simp
          · intro y' _ hne; simp [hne]
          · simp
        calc shannonEntropy (condDist Jfull (p, x, π))
            = shannonEntropy (((condDist Jfull (p, x, π)).map fun y => fun u : nonPath => y.labels u.1).map recon) := by
              rw [hrecon]
          _ ≤ shannonEntropy ((condDist Jfull (p, x, π)).map fun y => fun u : nonPath => y.labels u.1) :=
              Bridge.shannonEntropy_map_le recon _
      let S : {m : Fin T // m.val % 2 = 0} → Finset nonPath := fun m =>
        Finset.univ.filter fun u : nonPath =>
          u.1 ∈ childSubtreeNodes T 1 m.1 (fun j => p (Fin.castLE m.1.isLt.le j)) (!(p m.1))
      have hdisj : ∀ m₁ m₂ : {m : Fin T // m.val % 2 = 0}, m₁ ≠ m₂ → Disjoint (S m₁) (S m₂) := by
        intro m₁ m₂ hne
        rw [Finset.disjoint_left]
        intro u hu₁ hu₂
        have h1 := (Finset.mem_filter.mp hu₁).2
        have h2 := (Finset.mem_filter.mp hu₂).2
        exact Finset.disjoint_left.mp (childSubtreeNodes_sibling_disjoint p (fun h => hne (Subtype.ext h))) h1 h2
      have hbd := bit_deficit_disjoint_sum S hdisj
        ((condDist Jfull (p, x, π)).map fun y => fun u : nonPath => y.labels u.1)
      rw [hnonPath_card, ← hH_eq] at hbd
      refine le_trans ?_ hbd
      apply le_of_eq
      apply Finset.sum_congr rfl; intro m _
      let eSub : (S m) ≃ (childSubtreeNodes T 1 m.1 (fun j => p (Fin.castLE m.1.isLt.le j)) (!(p m.1))) :=
        { toFun := fun u => ⟨u.1.1, (Finset.mem_filter.mp u.2).2⟩
          invFun := fun u => ⟨⟨u.1, by
            intro hmem; rcases Finset.mem_image.mp hmem with ⟨t, _, hEq⟩
            exact pathNode_not_mem_childSubtreeNodes_sibling p m.1 t (hEq ▸ u.2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hcard_eq : (S m).card = (childSubtreeNodes T 1 m.1 (fun j => p (Fin.castLE m.1.isLt.le j)) (!(p m.1))).card := by
        have := Fintype.card_congr eSub; simpa [Fintype.card_coe] using this
      rw [hcard_eq]; congr 1; rw [probDist_map_map]
      let eFun : (S m → Bool) ≃ (childSubtreeNodes T 1 m.1 (fun j => p (Fin.castLE m.1.isLt.le j)) (!(p m.1)) → Bool) :=
        Equiv.arrowCongr eSub (Equiv.refl Bool)
      rw [← Bridge.shannonEntropy_map_equiv eFun, probDist_map_map]; rfl
    have havg : ∑ m : {m : Fin T // m.val % 2 = 0},
        distExpect Jfull.snd (fun c =>
          ((childSubtreeNodes T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1))).card : ℝ) -
          shannonEntropy ((condDist Jfull c).map fun y =>
            maskSubtree T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) y.labels)) ≤
        ((Fintype.card (TreeNode T 1) : ℝ) - (Fintype.card {t : Fin T // t.val % 2 = 1} : ℝ)) -
          distExpect Jfull.snd (fun c => shannonEntropy (condDist Jfull c)) := by
      rw [← distExpect_finset_sum]
      calc _ ≤ distExpect Jfull.snd (fun c =>
              ((Fintype.card (TreeNode T 1) : ℝ) - (Fintype.card {t : Fin T // t.val % 2 = 1} : ℝ)) -
              shannonEntropy (condDist Jfull c)) := by
            unfold distExpect
            apply Finset.sum_le_sum; intro c _
            by_cases hc0 : Jfull.snd.pmf c = 0
            · simp [hc0]
            · apply mul_le_mul_of_nonneg_left _ (ProbDist.nonneg _ _)
              have hcpos : 0 < Jfull.snd.pmf c := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hc0)
              have hp := hpoint c hcpos
              refine le_trans ?_ hp
              apply le_of_eq; apply Finset.sum_congr rfl; intro m _
              congr 1; exact shannonEntropy_maskSubtree _ _ _ _
        _ = _ := by rw [distExpect_sub, distExpect_const]
    refine le_trans ?_ havg
    unfold offPathWasteB
    apply Finset.sum_le_sum; intro m _
    unfold subtreeDeficitY
    rw [distExpect_sub, distExpect_sub]
    have hcard_eq : distExpect (treeLaw T) (fun xy =>
        ((childSubtreeNodes T 1 m.1 ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (!((treeProtocol T).transcript xy.1 xy.2 m.1))).card : ℝ)) =
        distExpect Jfull.snd (fun c =>
          ((childSubtreeNodes T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1))).card : ℝ)) := by
      have hJsnd : Jfull.snd = (treeLaw T).map fun xy =>
          ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy)) := probDist_map_snd _ _ _
      rw [hJsnd, distExpect_map]; congr 1; funext xy
      have hpref : (fun j : Fin m.1.val => (treeProtocol T).transcript xy.1 xy.2 (Fin.castLE m.1.isLt.le j)) =
          (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le :=
        funext fun j => (treeProtocol T).prefix_castLE xy.1 xy.2 m.1.isLt.le le_rfl j
      rw [hpref]
    rw [hcard_eq]
    have hH_le : distExpect Jfull.snd (fun c =>
        shannonEntropy ((condDist Jfull c).map fun y =>
          maskSubtree T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) y.labels)) ≤
        distExpect (treeLaw T) (fun xy =>
          shannonEntropy (condDist ((treeLaw T).map fun xy' =>
            ((fun u : childSubtreeNodes T 1 m.1
                ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
                (!((treeProtocol T).transcript xy.1 xy.2 m.1)) => xy'.2.labels u.1),
             ((treeProtocol T).prefix xy'.1 xy'.2 m.1.val m.1.isLt.le, transcriptBefore s N xy')))
            ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le, transcriptBefore s N xy))) := by
      rw [← condEntropy_maskSubtreeY_drop_Bm s m.1 m.2 N]
      let Jm := (treeLaw T).map fun xy =>
        (maskSubtree T 1 m.1 ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy.2.labels,
         ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy)))
      have hJm_eq : distExpect Jfull.snd (fun c =>
          shannonEntropy ((condDist Jfull c).map fun y =>
            maskSubtree T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) y.labels)) =
          condEntropy Jm := by
        rw [condEntropy_eq_expect]
        have hsnd_eq : Jm.snd = Jfull.snd := by rw [probDist_map_snd, probDist_map_snd]
        rw [hsnd_eq]; unfold distExpect
        apply Finset.sum_congr rfl; intro c _
        by_cases hc0 : Jfull.snd.pmf c = 0
        · simp [hc0]
        · congr 1; apply congrArg shannonEntropy
          have hcpos : 0 < Jfull.snd.pmf c := lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hc0)
          have hcpos_m : 0 < Jm.snd.pmf c := by rw [hsnd_eq]; exact hcpos
          apply probDist_eq_of_pmf'; intro f
          classical
          rw [condDist_pmf Jm hcpos_m, hsnd_eq]
          simp only [ProbDist.map]
          have h1 : ∀ y : TreeInput T 1,
              (if maskSubtree T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) y.labels = f then
                (condDist Jfull c).pmf y else 0) =
              (if maskSubtree T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) y.labels = f then
                Jfull.pmf (y, c) else 0) / Jfull.snd.pmf c := by
            intro y; by_cases hf : maskSubtree T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) y.labels = f
            · simp [hf, condDist_pmf Jfull hcpos]
            · simp [hf]
          trans (∑ y : TreeInput T 1,
              (if maskSubtree T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) y.labels = f then
                Jfull.pmf (y, c) else 0) / Jfull.snd.pmf c)
          · exact Finset.sum_congr rfl fun y _ => by convert h1 y
          rw [← Finset.sum_div]; congr 1
          simp only [Jfull, Jm, ProbDist.map]
          have hpush : ∀ y : TreeInput T 1,
              (if maskSubtree T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) y.labels = f then
                ∑ xy : TreeInput T 0 × TreeInput T 1,
                  if (xy.2, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy))) = (y, c) then
                    (treeLaw T).pmf xy else 0
              else 0) =
              ∑ xy : TreeInput T 0 × TreeInput T 1,
                if maskSubtree T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) y.labels = f ∧
                   (xy.2, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy))) = (y, c) then
                  (treeLaw T).pmf xy else 0 := by
            intro y; by_cases hf : maskSubtree T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) y.labels = f <;> simp [hf]
          trans (∑ y : TreeInput T 1, ∑ xy : TreeInput T 0 × TreeInput T 1,
              if maskSubtree T 1 m.1 (fun j => c.1 (Fin.castLE m.1.isLt.le j)) (!(c.1 m.1)) y.labels = f ∧
                 (xy.2, ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy))) = (y, c) then
                (treeLaw T).pmf xy else 0)
          · exact Finset.sum_congr rfl fun y _ => by convert hpush y
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro xy _
          rw [Finset.sum_eq_single xy.2]
          · by_cases heq : ((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy)) = c
            · have hp : (treeProtocol T).transcript xy.1 xy.2 = c.1 := congrArg Prod.fst heq
              have hpref : (fun j : Fin m.1.val => c.1 (Fin.castLE m.1.isLt.le j)) =
                  (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le := by
                rw [← hp]; funext j; exact (treeProtocol T).prefix_castLE xy.1 xy.2 m.1.isLt.le le_rfl j
              simp [heq, hp, hpref]
            · simp [heq]
          · intro y _ hne; simp [hne.symm]
          · simp
      rw [hJm_eq]
      have hcond_le := condEntropy_conditioning_le ((treeLaw T).map fun xy =>
        (maskSubtree T 1 m.1 ((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le)
          (!((treeProtocol T).transcript xy.1 xy.2 m.1)) xy.2.labels,
         (((treeProtocol T).transcript xy.1 xy.2, (xy.1, transcriptBefore s N xy)),
          (((treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le,
            (treeProtocol T).transcript xy.1 xy.2 m.1), transcriptBefore s N xy))))
      rw [probDist_map_map, probDist_map_map] at hcond_le
      refine le_trans ?_ hcond_le
      apply le_of_eq
      have hdrop_fn : ∀ {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
          (P : ProbDist (α × β)) (f : β → γ),
          condEntropy (P.map fun p => (p.1, (p.2, f p.2))) = condEntropy P := by
        intro α β γ _ _ _ P f
        have hp1 := condEntropy_pair (P.map fun p => (f p.2, (p.1, p.2)))
        have hp2 := condEntropy_pair (P.map fun p => (p.1, (f p.2, p.2)))
        have hdet1 : condEntropy (P.map fun p => (f p.2, (p.1, p.2))) = 0 := by
          have h := condEntropy_det_zero P (fun p => f p.2)
          convert h using 2
        have hdet2 : condEntropy (P.map fun p => (f p.2, p.2)) = 0 := by
          have h := condEntropy_det_zero P.snd f
          have hPsnd : P.snd = P.map Prod.snd := by
            rw [← probDist_map_snd P Prod.fst Prod.snd]
            congr 1; exact (probDist_map_id P).symm
          rw [hPsnd, probDist_map_map] at h
          exact h
        have hswap := condEntropy_map_equiv_fst (P.map fun p => ((f p.2, p.1), p.2)) (Equiv.prodComm γ α)
        have hswap2 := condEntropy_map_equiv_snd (P.map fun p => (p.1, (f p.2, p.2))) (Equiv.prodComm γ β)
        simp only [probDist_map_map, Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk] at hp1 hp2 hswap hswap2
        have hPid : P.map (fun x => (x.1, x.2)) = P := probDist_map_id P
        rw [hPid] at hp1
        linarith
      exact (hdrop_fn Jm (fun c => ((fun j => c.1 (Fin.castLE m.1.isLt.le j), c.1 m.1), c.2.2))).symm.trans (by
        rw [probDist_map_map]; congr 2; funext xy
        have hpref : (fun j : Fin m.1.val => (treeProtocol T).transcript xy.1 xy.2 (Fin.castLE m.1.isLt.le j)) =
            (treeProtocol T).prefix xy.1 xy.2 m.1.val m.1.isLt.le :=
          funext fun j => (treeProtocol T).prefix_castLE xy.1 xy.2 m.1.isLt.le le_rfl j
        simp [hpref])
    linarith
  -- 7. Combine everything!
  have hsum := tree_path_entropy_sum T
  refine ⟨?_, hWA, hWB⟩
  unfold pathEntropyErr fullOffPathWasteA fullOffPathWasteB
  linarith only [hM, hsplit, hA_chain, hB_chain, hsum]

/-- Delivered-bit bound for the marginal sibling-subtree deficits. -/
theorem noiseless_on_off_decomposition {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) :
    (T : ℝ) - pathEntropyErr s + offPathWasteA s + offPathWasteB s ≤
      (Fintype.card (Delivered mask) : ℝ) := by
  obtain ⟨hFull, hA, hB⟩ := noiseless_full_offPath_budgets s
  linarith

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
