import InfoTheory.PaperProofs.InteractiveCodingBecCapacitySupport.RunStructure
import InfoTheory.Bridge.CoverThomas

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.InteractiveCodingBecCapacity

/-! ### General finite-distribution entropy helpers -/

/-- Extensionality for `ProbDist` via pointwise equality of `pmf`. -/
theorem probDist_eq_of_pmf' {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; exact funext h

/-- `P.map id = P`. -/
theorem probDist_map_id {α : Type*} [Fintype α] (P : ProbDist α) : P.map id = P := by
  apply probDist_eq_of_pmf'; intro a
  simp only [ProbDist.map, id_eq]
  rw [Finset.sum_eq_single a]
  · simp
  · intro x _ hne; simp [hne]
  · simp

/-- Sum of `1` over a finset predicate equals its cardinality (independent of the `Decidable` instance). -/
private theorem sum_ite_mem_one {α : Type*} [Fintype α] (A : Finset α) [DecidablePred (· ∈ A)] :
    (∑ x : α, if x ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
  have h : (∑ x : α, if x ∈ A then (1 : ℝ) else 0) =
      ∑ x ∈ Finset.univ.filter (fun x => x ∈ A), (1 : ℝ) := by
    rw [Finset.sum_filter]
  rw [h, Finset.sum_const, nsmul_eq_mul, mul_one]
  congr 1
  have : Finset.univ.filter (fun x => x ∈ A) = A := by ext x; simp
  rw [this]

/-- Helper for evaluating `((uniformOn A hA).map f).pmf b`. -/
private theorem uniformOn_map_pmf {α β : Type*} [Fintype α] [Fintype β]
    (A : Finset α) (hA : A.Nonempty) (f : α → β) (b : β) :
    ((uniformOn A hA).map f).pmf b = ((A.filter fun x => f x = b).card : ℝ) / (A.card : ℝ) := by
  simp only [ProbDist.map, uniformOn]
  have h : ∀ x : α, (if f x = b then if x ∈ A then (1 : ℝ) / (A.card : ℝ) else 0 else 0) =
      (if x ∈ A.filter (fun x => f x = b) then (1 : ℝ) else 0) * (1 / (A.card : ℝ)) := by
    intro x
    by_cases hx : x ∈ A <;> by_cases hb : f x = b <;> simp [hx, hb]
  simp_rw [h, ← Finset.sum_mul, sum_ite_mem_one, mul_one_div]

/-- Composition law for `ProbDist.map`. -/
theorem probDist_map_map {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  apply probDist_eq_of_pmf'; intro c
  simp only [ProbDist.map, Function.comp_apply]
  have hpush : ∀ b : β, (if g b = c then ∑ a : α, if f a = b then P.pmf a else 0 else 0) =
      ∑ a : α, if g b = c ∧ f a = b then P.pmf a else 0 := by
    intro b; by_cases h : g b = c <;> simp [h]
  simp_rw [hpush]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne; simp [hne.symm]
  · simp

/-- Second marginal of a paired map `(f, g)`. -/
theorem probDist_map_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : α → γ) :
    (P.map fun a => (f a, g a)).snd = P.map g := by
  apply probDist_eq_of_pmf'; intro c
  simp only [ProbDist.snd, ProbDist.map]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_eq_single (f a)]
  · simp
  · intro b _ hne; simp [hne.symm]
  · simp

/-- First marginal of a paired map `(f, g)`. -/
theorem probDist_map_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : α → γ) :
    (P.map fun a => (f a, g a)).fst = P.map f := by
  apply probDist_eq_of_pmf'; intro b
  simp only [ProbDist.fst, ProbDist.map]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_eq_single (g a)]
  · simp
  · intro c _ hne; simp [hne.symm]
  · simp

/-- Bijecting the conditioning variable leaves conditional entropy unchanged. -/
theorem condEntropy_map_equiv_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (e : β ≃ γ) :
    condEntropy (P.map fun p => (p.1, e p.2)) = condEntropy P := by
  let ePair : (α × β) ≃ (α × γ) := Equiv.prodCongr (Equiv.refl α) e
  have h1 : P.map (fun p => (p.1, e p.2)) = P.map ePair := rfl
  have h2 : (P.map fun p => (p.1, e p.2)).snd = P.snd.map e := by
    apply probDist_eq_of_pmf'; intro c
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    have hpush : ∀ b : β, (if e b = c then ∑ a : α, P.pmf (a, b) else 0) =
        ∑ a : α, if e b = c then P.pmf (a, b) else 0 := by
      intro b; by_cases h : e b = c <;> simp [h]
    simp_rw [hpush]
    rw [Fintype.sum_prod_type]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ hne; simp [hne.symm]
    · simp
  unfold condEntropy
  rw [h2, h1, Bridge.shannonEntropy_map_equiv ePair P, Bridge.shannonEntropy_map_equiv e P.snd]

/-- Bijecting the first variable leaves conditional entropy unchanged. -/
theorem condEntropy_map_equiv_fst {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (e : α ≃ γ) :
    condEntropy (P.map fun p => (e p.1, p.2)) = condEntropy P := by
  let ePair : (α × β) ≃ (γ × β) := Equiv.prodCongr e (Equiv.refl β)
  have h1 : P.map (fun p => (e p.1, p.2)) = P.map ePair := rfl
  have h2 : (P.map fun p => (e p.1, p.2)).snd = P.snd := by
    apply probDist_eq_of_pmf'; intro b
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm, Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single b]
    · apply Finset.sum_congr rfl; intro a _
      rw [Finset.sum_eq_single (e a)]
      · simp
      · intro c _ hne; simp [hne.symm]
      · simp
    · intro b' _ hne
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro c _
      simp [hne]
    · simp
  unfold condEntropy
  rw [h2, h1, Bridge.shannonEntropy_map_equiv ePair P]

/-- `log2 (2^n) = n`. -/
theorem log2_two_pow (n : ℕ) : log2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  unfold log2
  rw [Real.log_pow]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  field_simp [hlog2]

/-- Entropy of any distribution on `ι → Bool` is at most `|ι|`. -/
theorem shannonEntropy_le_card_bits {ι : Type*} [Fintype ι] [DecidableEq ι] (P : ProbDist (ι → Bool)) :
    shannonEntropy P ≤ (Fintype.card ι : ℝ) := by
  have h := Bridge.shannonEntropy_le_log2_card P
  rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, log2_two_pow] at h
  exact h

/-- Entropy of the uniform distribution on `ι → Bool` equals `|ι|`. -/
theorem shannonEntropy_uniform_bits {ι : Type*} [Fintype ι] [DecidableEq ι] :
    shannonEntropy (ProbDist.uniform : ProbDist (ι → Bool)) = (Fintype.card ι : ℝ) := by
  unfold shannonEntropy ProbDist.uniform
  have hcard : (Fintype.card (ι → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card ι := by
    rw [Fintype.card_fun, Fintype.card_bool]; norm_cast
  have hpos : (0 : ℝ) < 1 / (Fintype.card (ι → Bool) : ℝ) := by
    rw [hcard]; positivity
  have hneg : ¬ (1 / (Fintype.card (ι → Bool) : ℝ) ≤ 0) := not_le.mpr hpos
  simp only [negPLogP, hneg, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hcard]
  have hpow : (2 : ℝ) ^ Fintype.card ι ≠ 0 := by positivity
  have hlog : log2 (1 / (2 : ℝ) ^ Fintype.card ι) = -(Fintype.card ι : ℝ) := by
    unfold log2
    rw [one_div, Real.log_inv, Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    field_simp [hlog2]
  rw [hlog]
  field_simp [hpow]

/-- Conditional entropy of `A | B` when `A = f(B)` is deterministic is `0`. -/
theorem condEntropy_det_zero {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist β) (f : β → α) :
    condEntropy (P.map fun b => (f b, b)) = 0 := by
  have hsnd : (P.map fun b => (f b, b)).snd = P :=
    (probDist_map_snd P f id).trans (probDist_map_id P)
  have hH : shannonEntropy (P.map fun b => (f b, b)) = shannonEntropy P := by
    apply le_antisymm (Bridge.shannonEntropy_map_le _ P)
    have hmap : (P.map fun b => (f b, b)).map Prod.snd = P :=
      (probDist_map_map P (fun b => (f b, b)) Prod.snd).trans (probDist_map_id P)
    calc shannonEntropy P = shannonEntropy ((P.map fun b => (f b, b)).map Prod.snd) := by rw [hmap]
      _ ≤ shannonEntropy (P.map fun b => (f b, b)) := Bridge.shannonEntropy_map_le Prod.snd _
  unfold condEntropy
  rw [hH, hsnd, sub_self]

/-- Conditioning reduces entropy: `H(A | B, C) ≤ H(A | C)`. -/
theorem condEntropy_conditioning_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) :
    condEntropy (P.map fun x => (x.1, (x.2.1, x.2.2))) ≤
      condEntropy (P.map fun x => (x.1, x.2.2)) := by
  have hmi := Bridge.condMutualInfo_nonneg P
  have hP : P.map (fun x : α × β × γ => (x.1, (x.2.1, x.2.2))) = P := by
    apply probDist_eq_of_pmf'; intro ⟨a, b, c⟩
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single (a, b, c)]
    · simp
    · intro x _ hne; simp [hne]
    · simp
  have hsnd1 : (P.map fun x => (x.1, x.2.2)).snd = P.map (fun x => x.2.2) :=
    probDist_map_snd P (fun x => x.1) (fun x => x.2.2)
  have hsnd2 : P.snd = P.map (fun x => (x.2.1, x.2.2)) := by
    conv_lhs => rw [← hP]
    exact probDist_map_snd P (fun x => x.1) (fun x => (x.2.1, x.2.2))
  unfold condMutualInfo at hmi
  unfold condEntropy
  rw [hP, hsnd1, hsnd2]
  linarith

/-- Conditional entropy of a product distribution equals the entropy of the first factor. -/
theorem condEntropy_prod {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (Q : ProbDist β) :
    condEntropy (P.prod Q) = shannonEntropy P := by
  unfold condEntropy
  have hsnd : (P.prod Q).snd = Q := by
    apply probDist_eq_of_pmf'; intro b
    simp only [ProbDist.snd, ProbDist.prod, ← Finset.sum_mul, P.sum_one, one_mul]
  rw [Bridge.shannonEntropy_prod, hsnd]
  ring

/-- Chain rule for conditional entropy: `H(A, B | C) = H(B | C) + H(A | B, C)`. -/
theorem condEntropy_pair {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β × γ)) :
    condEntropy (P.map fun x => ((x.1, x.2.1), x.2.2)) =
      condEntropy (P.map fun x => (x.2.1, x.2.2)) +
      condEntropy (P.map fun x => (x.1, (x.2.1, x.2.2))) := by
  let heqv : ((α × β) × γ) ≃ (α × β × γ) := Equiv.prodAssoc α β γ
  have h1 : shannonEntropy (P.map fun x => ((x.1, x.2.1), x.2.2)) = shannonEntropy P :=
    Bridge.shannonEntropy_map_equiv heqv.symm P
  have hsnd1 : (P.map fun x => ((x.1, x.2.1), x.2.2)).snd = P.map (fun x => x.2.2) :=
    probDist_map_snd P (fun x => (x.1, x.2.1)) (fun x => x.2.2)
  have hsnd2 : (P.map fun x => (x.2.1, x.2.2)).snd = P.map (fun x => x.2.2) :=
    probDist_map_snd P (fun x => x.2.1) (fun x => x.2.2)
  have hsnd3 : (P.map fun x => (x.1, (x.2.1, x.2.2))).snd = P.map (fun x => (x.2.1, x.2.2)) :=
    probDist_map_snd P (fun x => x.1) (fun x => (x.2.1, x.2.2))
  have hP3 : P.map (fun x : α × β × γ => (x.1, (x.2.1, x.2.2))) = P := by
    apply probDist_eq_of_pmf'; intro ⟨a, b, c⟩
    simp only [ProbDist.map]
    rw [Finset.sum_eq_single (a, b, c)]
    · simp
    · intro x _ hne; simp [hne]
    · simp
  unfold condEntropy
  rw [h1, hsnd1, hsnd2, hsnd3, hP3]
  ring

/-- Subadditivity of `|S| - H(X_S)` over a finite family of pairwise disjoint subsets `S_k ⊆ ι`. -/
theorem bit_deficit_disjoint_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (S : κ → Finset ι) (hdisj : ∀ k₁ k₂, k₁ ≠ k₂ → Disjoint (S k₁) (S k₂))
    (P : ProbDist (ι → Bool)) :
    ∑ k : κ, (((S k).card : ℝ) - shannonEntropy (P.map fun f => fun i : S k => f i.1)) ≤
      (Fintype.card ι : ℝ) - shannonEntropy P := by
  have hgen : ∀ (K : Finset κ),
      shannonEntropy P ≤
        (∑ k ∈ K, shannonEntropy (P.map fun f => fun i : S k => f i.1)) +
        shannonEntropy (P.map fun f => fun i : {x : ι // ∀ k ∈ K, x ∉ S k} => f i.1) := by
    intro K
    induction K using Finset.induction with
    | empty =>
      simp only [Finset.sum_empty, zero_add]
      let e : (ι → Bool) ≃ ({x : ι // ∀ k ∈ (∅ : Finset κ), x ∉ S k} → Bool) :=
        { toFun := fun f i => f i.1
          invFun := fun g x => g ⟨x, by simp⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact le_of_eq (Bridge.shannonEntropy_map_equiv e P).symm
    | @insert k₀ K hk₀ ih =>
      rw [Finset.sum_insert hk₀]
      let R₀ := {x : ι // ∀ k ∈ K, x ∉ S k}
      let R₁ := {x : ι // ∀ k ∈ insert k₀ K, x ∉ S k}
      have hsub : ∀ x ∈ S k₀, ∀ k ∈ K, x ∉ S k := by
        intro x hx k hk
        exact Finset.disjoint_left.mp (hdisj k₀ k (fun h => hk₀ (h ▸ hk))) hx
      let e : (R₀ → Bool) ≃ ((S k₀ → Bool) × (R₁ → Bool)) :=
        { toFun := fun g =>
            (fun i => g ⟨i.1, hsub i.1 i.2⟩,
             fun i => g ⟨i.1, fun k hk => i.2 k (Finset.mem_insert_of_mem hk)⟩)
          invFun := fun p i =>
            if hx : i.1 ∈ S k₀ then p.1 ⟨i.1, hx⟩
            else p.2 ⟨i.1, fun k hk => by
              rcases Finset.mem_insert.mp hk with rfl | hk'
              · exact hx
              · exact i.2 k hk'⟩
          left_inv := fun g => by funext ⟨x, hx⟩; dsimp only; split_ifs <;> rfl
          right_inv := fun ⟨p1, p2⟩ => by
            ext i
            · dsimp only; simp [i.2]
            · dsimp only; simp [i.2 k₀ (Finset.mem_insert_self k₀ K)] }
      have hsplit : shannonEntropy (P.map fun f => fun i : R₀ => f i.1) ≤
          shannonEntropy (P.map fun f => fun i : S k₀ => f i.1) +
          shannonEntropy (P.map fun f => fun i : R₁ => f i.1) := by
        rw [← Bridge.shannonEntropy_map_equiv e, probDist_map_map]
        have hsubadd := Bridge.shannonEntropy_subadd
          (P.map fun f => (fun i : S k₀ => f i.1, fun i : R₁ => f i.1))
        rw [probDist_map_fst, probDist_map_snd] at hsubadd
        exact hsubadd
      linarith
  have hU := hgen Finset.univ
  have hrest : shannonEntropy (P.map fun f => fun i : {x : ι // ∀ k ∈ (Finset.univ : Finset κ), x ∉ S k} => f i.1) ≤
      (Fintype.card {x : ι // ∀ k ∈ (Finset.univ : Finset κ), x ∉ S k} : ℝ) := by
    have h := Bridge.shannonEntropy_le_log2_card
      (P.map fun f => fun i : {x : ι // ∀ k ∈ (Finset.univ : Finset κ), x ∉ S k} => f i.1)
    rw [Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, log2_two_pow] at h
    exact h
  have hcard : (Fintype.card {x : ι // ∀ k ∈ (Finset.univ : Finset κ), x ∉ S k} : ℝ) +
      ∑ k : κ, ((S k).card : ℝ) = (Fintype.card ι : ℝ) := by
    have hnat : Fintype.card {x : ι // ∀ k ∈ (Finset.univ : Finset κ), x ∉ S k} +
        ∑ k : κ, (S k).card = Fintype.card ι := by
      have hbi : (Finset.univ.biUnion S).card = ∑ k : κ, (S k).card :=
        Finset.card_biUnion fun k₁ _ k₂ _ hne => hdisj k₁ k₂ hne
      rw [← hbi]
      have hcomp : Fintype.card {x : ι // ∀ k ∈ (Finset.univ : Finset κ), x ∉ S k} =
          (Finset.univ \ Finset.univ.biUnion S).card := by
        rw [Fintype.card_subtype]; congr 1; ext x; simp
      rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
      have hle : (Finset.univ.biUnion S).card ≤ Fintype.card ι := by
        simpa using Finset.card_le_univ (Finset.univ.biUnion S)
      omega
    exact_mod_cast hnat
  rw [Finset.sum_sub_distrib]
  linarith

/-! ### Tree-protocol prefix & transcript conditioning -/

/-- Transcript bits of a `NoiselessStrategy` delivered strictly before time `t`. -/
def transcriptBefore {X Y : Type*} {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy X Y T N mask) (t : ℕ) (xy : X × Y) :
    DeliveredBefore mask t → Bool :=
  fun i => s.transcript xy.1 xy.2 i.1

/-- Conditioning `treeLaw T` on `(V_m = v, Π_{<t} = π)` (when probability > 0) produces
a product of uniform distributions `uniformOn A × uniformOn B`. -/
theorem treeLaw_cond_prefix_prod {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask)
    (m : ℕ) (hm : m ≤ T) (t : ℕ)
    (v : Fin m → Bool) (π : DeliveredBefore mask t → Bool)
    (hpos : 0 < ((treeLaw T).map fun xy =>
      (xy, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))).snd.pmf (v, π)) :
    ∃ (A : Finset (TreeInput T 0)) (B : Finset (TreeInput T 1))
      (hA : A.Nonempty) (hB : B.Nonempty),
      (∀ x y, ((treeProtocol T).prefix x y m hm, transcriptBefore s t (x, y)) = (v, π) ↔
        x ∈ A ∧ y ∈ B) ∧
      condDist ((treeLaw T).map fun xy =>
        (xy, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))) (v, π) =
      (uniformOn A hA).prod (uniformOn B hB) := by
  obtain ⟨Aset, Bset, hrect⟩ :=
    simultaneous_prefix_rectangle (treeProtocol T) s hm v π
  let A : Finset (TreeInput T 0) := Finset.univ.filter (fun x => x ∈ Aset)
  let B : Finset (TreeInput T 1) := Finset.univ.filter (fun y => y ∈ Bset)
  have hiff : ∀ x y, ((treeProtocol T).prefix x y m hm, transcriptBefore s t (x, y)) = (v, π) ↔
      x ∈ A ∧ y ∈ B := by
    intro x y
    have hmem : (x, y) ∈ {xy : TreeInput T 0 × TreeInput T 1 |
        (treeProtocol T).prefix xy.1 xy.2 m hm = v ∧
        ∀ i : DeliveredBefore mask t, s.transcript xy.1 xy.2 i.val = π i} ↔
        (x, y) ∈ Aset ×ˢ Bset := by rw [hrect]
    simp only [Set.mem_setOf_eq, Set.mem_prod, Prod.mk.injEq, A, B,
      Finset.mem_filter, Finset.mem_univ, true_and] at hmem ⊢
    constructor
    · intro ⟨h1, h2⟩; exact hmem.mp ⟨h1, fun i => congrFun h2 i⟩
    · intro h; obtain ⟨h1, h2⟩ := hmem.mpr h; exact ⟨h1, funext h2⟩
  have hex : ∃ x y, x ∈ A ∧ y ∈ B := by
    by_contra hnone
    push Not at hnone
    have hzero : ((treeLaw T).map fun xy =>
        (xy, ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))).snd.pmf (v, π) = 0 := by
      rw [probDist_map_snd]; simp only [ProbDist.map]
      apply Finset.sum_eq_zero; intro xy _
      by_cases heq : ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy) = (v, π)
      · obtain ⟨hx, hy⟩ := (hiff xy.1 xy.2).mp heq
        exact absurd hy (hnone xy.1 xy.2 hx)
      · simp [heq]
    linarith
  obtain ⟨x0, y0, hx0, hy0⟩ := hex
  have hA : A.Nonempty := ⟨x0, hx0⟩
  have hB : B.Nonempty := ⟨y0, hy0⟩
  have hcond := uniform_prod_cond_rectangle
    (fun xy : TreeInput T 0 × TreeInput T 1 =>
      ((treeProtocol T).prefix xy.1 xy.2 m hm, transcriptBefore s t xy))
    (v, π) A B hiff hA hB
  exact ⟨A, B, hA, hB, hiff, hcond.2⟩

set_option maxHeartbeats 800000 in
/-- Splitting the transcript entropy into Alice's and Bob's mutual informations:
`H(Π_{<t}) = (H(X|Y) - H(X|Y, Π_{<t})) + (H(Y|X) - H(Y|X, Π_{<t}))`. -/
theorem noiseless_transcript_entropy_split {T N : ℕ} {mask : Fin N → Bool}
    (s : NoiselessStrategy (TreeInput T 0) (TreeInput T 1) T N mask) :
    ∀ t ≤ N,
      shannonEntropy ((treeLaw T).map (transcriptBefore s t)) =
        (condEntropy ((treeLaw T).map fun xy => (xy.1, xy.2)) -
          condEntropy ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s t xy)))) +
        (condEntropy ((treeLaw T).map fun xy => (xy.2, xy.1)) -
          condEntropy ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s t xy)))) := by
  intro t
  induction t with
  | zero =>
    intro _
    haveI : Unique (DeliveredBefore mask 0 → Bool) :=
      ⟨⟨fun i => absurd i.2 (Nat.not_lt_zero _)⟩,
       fun f => funext fun i => absurd i.2 (Nat.not_lt_zero _)⟩
    have hH0 : shannonEntropy ((treeLaw T).map (transcriptBefore s 0)) = 0 := by
      have hle := Bridge.shannonEntropy_le_log2_card ((treeLaw T).map (transcriptBefore s 0))
      rw [Fintype.card_unique, Nat.cast_one, show log2 1 = 0 by unfold log2; simp] at hle
      exact le_antisymm hle (Bridge.shannonEntropy_nonneg _)
    let u0 : DeliveredBefore mask 0 → Bool := default
    let eY : (TreeInput T 1 × (DeliveredBefore mask 0 → Bool)) ≃ TreeInput T 1 :=
      { toFun := Prod.fst, invFun := fun y => (y, u0),
        left_inv := fun ⟨y, _⟩ => Prod.ext rfl (Subsingleton.elim _ _),
        right_inv := fun _ => rfl }
    let eX : (TreeInput T 0 × (DeliveredBefore mask 0 → Bool)) ≃ TreeInput T 0 :=
      { toFun := Prod.fst, invFun := fun x => (x, u0),
        left_inv := fun ⟨x, _⟩ => Prod.ext rfl (Subsingleton.elim _ _),
        right_inv := fun _ => rfl }
    have hA : condEntropy ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s 0 xy))) =
        condEntropy ((treeLaw T).map fun xy => (xy.1, xy.2)) := by
      have h := condEntropy_map_equiv_snd
        ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s 0 xy))) eY
      rw [probDist_map_map] at h
      exact h.symm
    have hB : condEntropy ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s 0 xy))) =
        condEntropy ((treeLaw T).map fun xy => (xy.2, xy.1)) := by
      have h := condEntropy_map_equiv_snd
        ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s 0 xy))) eX
      rw [probDist_map_map] at h
      exact h.symm
    rw [hH0, hA, hB]; ring
  | succ t ih =>
    intro ht
    have ht' : t ≤ N := Nat.le_of_succ_le ht
    have hih := ih ht'
    by_cases hm : mask ⟨t, ht⟩ = false
    · let d : Delivered mask := ⟨⟨t, ht⟩, hm⟩
      let bit : TreeInput T 0 × TreeInput T 1 → Bool := fun xy => s.transcript xy.1 xy.2 d
      let eqv : (DeliveredBefore mask (t + 1) → Bool) ≃ (Bool × (DeliveredBefore mask t → Bool)) :=
        { toFun := fun f => (f ⟨d, Nat.lt_succ_self t⟩, fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)
          invFun := fun p i =>
            if hi : i.1.1.val = t then p.1
            else p.2 ⟨i.1, lt_of_le_of_ne (Nat.le_of_lt_succ i.2) hi⟩
          left_inv := fun f => by
            funext ⟨i, hi⟩; dsimp only
            by_cases h : i.1.val = t
            · rw [dite_eq_left h]
              congr 1; apply Subtype.ext; apply Subtype.ext; exact Fin.ext h.symm
            · rw [dite_eq_right h]
          right_inv := fun ⟨b, g⟩ => by
            ext
            · simp [d]
            · rename_i i
              have hne : i.1.1.val ≠ t := ne_of_lt i.2
              simp [hne] }
      have hH_inc : shannonEntropy ((treeLaw T).map (transcriptBefore s (t + 1))) -
          shannonEntropy ((treeLaw T).map (transcriptBefore s t)) =
          condEntropy ((treeLaw T).map fun xy => (bit xy, transcriptBefore s t xy)) := by
        unfold condEntropy
        rw [probDist_map_snd, ← Bridge.shannonEntropy_map_equiv eqv, probDist_map_map]
        rfl
      -- Mutual information identity for Alice and Bob
      let eY : (TreeInput T 1 × (DeliveredBefore mask (t + 1) → Bool)) ≃
          (Bool × (TreeInput T 1 × (DeliveredBefore mask t → Bool))) :=
        { toFun := fun p => ((eqv p.2).1, (p.1, (eqv p.2).2))
          invFun := fun p => (p.2.1, eqv.symm (p.1, p.2.2))
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun ⟨_, _, _⟩ => by simp }
      let eX : (TreeInput T 0 × (DeliveredBefore mask (t + 1) → Bool)) ≃
          (Bool × (TreeInput T 0 × (DeliveredBefore mask t → Bool))) :=
        { toFun := fun p => ((eqv p.2).1, (p.1, (eqv p.2).2))
          invFun := fun p => (p.2.1, eqv.symm (p.1, p.2.2))
          left_inv := fun ⟨_, _⟩ => by simp
          right_inv := fun ⟨_, _, _⟩ => by simp }
      have hA_inc :
          condEntropy ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s t xy))) -
          condEntropy ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s (t + 1) xy))) =
          condEntropy ((treeLaw T).map fun xy => (bit xy, (xy.2, transcriptBefore s t xy))) -
          condEntropy ((treeLaw T).map fun xy => (bit xy, (xy.1, (xy.2, transcriptBefore s t xy)))) := by
        have hrew : condEntropy ((treeLaw T).map fun xy => (xy.1, (bit xy, (xy.2, transcriptBefore s t xy)))) =
            condEntropy ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s (t + 1) xy))) := by
          have h := condEntropy_map_equiv_snd
            ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s (t + 1) xy))) eY
          rw [probDist_map_map] at h; exact h
        have hpair1 := condEntropy_pair ((treeLaw T).map fun xy => (bit xy, (xy.1, (xy.2, transcriptBefore s t xy))))
        have hpair2 := condEntropy_pair ((treeLaw T).map fun xy => (xy.1, (bit xy, (xy.2, transcriptBefore s t xy))))
        rw [probDist_map_map, probDist_map_map, probDist_map_map] at hpair1 hpair2
        have hswap : condEntropy ((treeLaw T).map fun xy => ((xy.1, bit xy), (xy.2, transcriptBefore s t xy))) =
            condEntropy ((treeLaw T).map fun xy => ((bit xy, xy.1), (xy.2, transcriptBefore s t xy))) := by
          have h := condEntropy_map_equiv_fst
            ((treeLaw T).map fun xy => ((bit xy, xy.1), (xy.2, transcriptBefore s t xy)))
            (Equiv.prodComm Bool (TreeInput T 0))
          rw [probDist_map_map] at h; exact h
        dsimp only [Function.comp_def] at hpair1 hpair2
        linarith
      have hB_inc :
          condEntropy ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s t xy))) -
          condEntropy ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s (t + 1) xy))) =
          condEntropy ((treeLaw T).map fun xy => (bit xy, (xy.1, transcriptBefore s t xy))) -
          condEntropy ((treeLaw T).map fun xy => (bit xy, (xy.2, (xy.1, transcriptBefore s t xy)))) := by
        have hrew : condEntropy ((treeLaw T).map fun xy => (xy.2, (bit xy, (xy.1, transcriptBefore s t xy)))) =
            condEntropy ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s (t + 1) xy))) := by
          have h := condEntropy_map_equiv_snd
            ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s (t + 1) xy))) eX
          rw [probDist_map_map] at h; exact h
        have hpair1 := condEntropy_pair ((treeLaw T).map fun xy => (bit xy, (xy.2, (xy.1, transcriptBefore s t xy))))
        have hpair2 := condEntropy_pair ((treeLaw T).map fun xy => (xy.2, (bit xy, (xy.1, transcriptBefore s t xy))))
        rw [probDist_map_map, probDist_map_map, probDist_map_map] at hpair1 hpair2
        have hswap : condEntropy ((treeLaw T).map fun xy => ((xy.2, bit xy), (xy.1, transcriptBefore s t xy))) =
            condEntropy ((treeLaw T).map fun xy => ((bit xy, xy.2), (xy.1, transcriptBefore s t xy))) := by
          have h := condEntropy_map_equiv_fst
            ((treeLaw T).map fun xy => ((bit xy, xy.2), (xy.1, transcriptBefore s t xy)))
            (Equiv.prodComm Bool (TreeInput T 1))
          rw [probDist_map_map] at h; exact h
        dsimp only [Function.comp_def] at hpair1 hpair2
        linarith
      have hdetA : condEntropy ((treeLaw T).map fun xy => (bit xy, (xy.1, (xy.2, transcriptBefore s t xy)))) = 0 := by
        have h := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s t xy)))
          (fun q => bit (q.1, q.2.1))
        rw [probDist_map_map] at h; exact h
      have hdetB : condEntropy ((treeLaw T).map fun xy => (bit xy, (xy.2, (xy.1, transcriptBefore s t xy)))) = 0 := by
        have h := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s t xy)))
          (fun q => bit (q.2.1, q.1))
        rw [probDist_map_map] at h; exact h
      have hfol := fun xy : TreeInput T 0 × TreeInput T 1 => s.transcript_follows xy.1 xy.2 d
      by_cases hsp : s.schedule d = false
      · have hbit_fn : ∀ xy, bit xy = s.alice d xy.1 (transcriptBefore s t xy) := by
          intro xy; have h := hfol xy; simp only [hsp, Bool.false_eq_true, ↓reduceIte] at h; exact h
        have hzeroB : condEntropy ((treeLaw T).map fun xy => (bit xy, (xy.1, transcriptBefore s t xy))) = 0 := by
          have h := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.1, transcriptBefore s t xy))
            (fun q => s.alice d q.1 q.2)
          rw [probDist_map_map] at h
          have heq : ((treeLaw T).map fun xy => (bit xy, (xy.1, transcriptBefore s t xy))) =
              ((treeLaw T).map fun xy => (s.alice d xy.1 (transcriptBefore s t xy), (xy.1, transcriptBefore s t xy))) := by
            congr 1; funext xy; simp [hbit_fn]
          rw [heq]; exact h
        -- `H(bit | Y, Π_{<t}) = H(bit | Π_{<t})` because `X ⊥ Y | Π_{<t}`
        have heqA : condEntropy ((treeLaw T).map fun xy => (bit xy, (xy.2, transcriptBefore s t xy))) =
            condEntropy ((treeLaw T).map fun xy => (bit xy, transcriptBefore s t xy)) := by
          rw [condEntropy_eq_expect, condEntropy_eq_expect]
          unfold distExpect
          rw [Fintype.sum_prod_type_right]
          apply Finset.sum_congr rfl; intro π _
          by_cases hπ : ((treeLaw T).map fun xy => (bit xy, transcriptBefore s t xy)).snd.pmf π = 0
          · rw [hπ, zero_mul]
            apply Finset.sum_eq_zero; intro y _
            have hy0 : ((treeLaw T).map fun xy => (bit xy, (xy.2, transcriptBefore s t xy))).snd.pmf (y, π) = 0 := by
              rw [probDist_map_snd] at hπ ⊢
              have hle : ((treeLaw T).map fun xy => (xy.2, transcriptBefore s t xy)).pmf (y, π) ≤
                  ((treeLaw T).map (transcriptBefore s t)).pmf π := by
                simp only [ProbDist.map]
                apply Finset.sum_le_sum; intro xy _
                by_cases h1 : xy.2 = y <;> by_cases h2 : transcriptBefore s t xy = π <;>
                  simp [h1, h2, (treeLaw T).nonneg]
              exact le_antisymm (by linarith) (ProbDist.nonneg _ _)
            rw [hy0, zero_mul]
          · have hπpos : 0 < ((treeLaw T).map fun xy => (bit xy, transcriptBefore s t xy)).snd.pmf π :=
              lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hπ)
            have hcond_pos : 0 < ((treeLaw T).map fun xy =>
                (xy, ((treeProtocol T).prefix xy.1 xy.2 0 (Nat.zero_le T), transcriptBefore s t xy))).snd.pmf
                (Fin.elim0, π) := by
              rw [probDist_map_snd] at hπpos ⊢
              convert hπpos using 1
              simp only [ProbDist.map]
              apply Finset.sum_congr rfl; intro xy _
              have h0 : (treeProtocol T).prefix xy.1 xy.2 0 (Nat.zero_le T) = Fin.elim0 :=
                funext fun i => Fin.elim0 i
              simp [h0]
            obtain ⟨A, B, hA, hB, hiff, _⟩ :=
              treeLaw_cond_prefix_prod s 0 (Nat.zero_le T) t Fin.elim0 π hcond_pos
            have hiff' : ∀ x y, transcriptBefore s t (x, y) = π ↔ x ∈ A ∧ y ∈ B := by
              intro x y
              have h0 : (treeProtocol T).prefix x y 0 (Nat.zero_le T) = Fin.elim0 :=
                funext fun i => Fin.elim0 i
              simpa [h0] using hiff x y
            have hApos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
            have hBpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
            have hc0 : (Fintype.card (TreeInput T 0) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
            have hc1 : (Fintype.card (TreeInput T 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
            have hbit_π : condDist ((treeLaw T).map fun xy => (bit xy, transcriptBefore s t xy)) π =
                (uniformOn A hA).map (fun x => s.alice d x π) := by
              apply probDist_eq_of_pmf'; intro b
              rw [condDist_pmf _ hπpos, probDist_map_snd]
              have hnum : ((treeLaw T).map fun xy => (bit xy, transcriptBefore s t xy)).pmf (b, π) =
                  ((A.filter fun x => s.alice d x π = b).card : ℝ) * (B.card : ℝ) *
                  ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                simp only [ProbDist.map, Fintype.sum_prod_type]
                have htl : ∀ x y, (treeLaw T).pmf (x, y) =
                    (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) :=
                  fun _ _ => rfl
                simp_rw [htl]
                have : ∀ x : TreeInput T 0, ∀ y : TreeInput T 1,
                    (if (bit (x, y), transcriptBefore s t (x, y)) = (b, π) then
                      (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0) =
                    (if x ∈ A ∧ s.alice d x π = b then (1 : ℝ) else 0) * (if y ∈ B then (1 : ℝ) else 0) *
                      ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                  intro x y; by_cases hx : x ∈ A <;> by_cases hy : y ∈ B
                  · have htr := (hiff' x y).mpr ⟨hx, hy⟩
                    have hbf : bit (x, y) = s.alice d x π := by rw [hbit_fn, htr]
                    by_cases hb : s.alice d x π = b <;> simp [hx, hy, htr, hbf, hb]
                  · have hnt : transcriptBefore s t (x, y) ≠ π := fun h => hy ((hiff' x y).mp h).2
                    simp [hx, hy, hnt]
                  · have hnt : transcriptBefore s t (x, y) ≠ π := fun h => hx ((hiff' x y).mp h).1
                    simp [hx, hy, hnt]
                  · have hnt : transcriptBefore s t (x, y) ≠ π := fun h => hx ((hiff' x y).mp h).1
                    simp [hx, hy, hnt]
                simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, sum_ite_mem_one, ← Finset.sum_mul]
                have hA' : (∑ x : TreeInput T 0, if x ∈ A ∧ s.alice d x π = b then (1 : ℝ) else 0) =
                    ((A.filter fun x => s.alice d x π = b).card : ℝ) := by
                  have h1 : ∀ x : TreeInput T 0, (if x ∈ A ∧ s.alice d x π = b then (1 : ℝ) else 0) =
                      if x ∈ A.filter (fun x => s.alice d x π = b) then (1 : ℝ) else 0 := by
                    intro x; by_cases hx : x ∈ A <;> by_cases hb : s.alice d x π = b <;> simp [hx, hb]
                  simp_rw [h1]; exact sum_ite_mem_one _
                rw [hA']
              have hden : ((treeLaw T).map (transcriptBefore s t)).pmf π =
                  (A.card : ℝ) * (B.card : ℝ) *
                  ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                simp only [ProbDist.map, Fintype.sum_prod_type]
                have htl : ∀ x y, (treeLaw T).pmf (x, y) =
                    (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) :=
                  fun _ _ => rfl
                simp_rw [htl]
                have : ∀ x : TreeInput T 0, ∀ y : TreeInput T 1,
                    (if transcriptBefore s t (x, y) = π then
                      (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0) =
                    (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ B then (1 : ℝ) else 0) *
                      ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                  intro x y; by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hiff' x y, hx, hy]
                simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, sum_ite_mem_one, ← Finset.sum_mul, sum_ite_mem_one]
              rw [hnum, hden, uniformOn_map_pmf]
              field_simp [hApos, hBpos, hc0, hc1]; congr 2; ext; simp
            have hbit_yπ : ∀ y : TreeInput T 1,
                ((treeLaw T).map fun xy => (bit xy, (xy.2, transcriptBefore s t xy))).snd.pmf (y, π) *
                shannonEntropy (condDist ((treeLaw T).map fun xy => (bit xy, (xy.2, transcriptBefore s t xy))) (y, π)) =
                ((treeLaw T).map fun xy => (bit xy, (xy.2, transcriptBefore s t xy))).snd.pmf (y, π) *
                shannonEntropy ((uniformOn A hA).map (fun x => s.alice d x π)) := by
              intro y
              rw [probDist_map_snd]
              by_cases hy : y ∈ B
              · have hden : ((treeLaw T).map fun xy => (xy.2, transcriptBefore s t xy)).pmf (y, π) =
                    (A.card : ℝ) * ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                  simp only [ProbDist.map, Fintype.sum_prod_type]
                  have htl : ∀ x y', (treeLaw T).pmf (x, y') =
                      (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) :=
                    fun _ _ => rfl
                  simp_rw [htl]
                  have : ∀ x : TreeInput T 0,
                      (∑ y' : TreeInput T 1, if (y', transcriptBefore s t (x, y')) = (y, π) then
                        (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0) =
                      (if x ∈ A then (1 : ℝ) else 0) * ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                    intro x; rw [Finset.sum_eq_single y]
                    · simp [hiff' x y, hy]
                    · intro y' _ hne; simp [hne]
                    · simp
                  simp_rw [this, ← Finset.sum_mul, sum_ite_mem_one]
                have hypos : 0 < ((treeLaw T).map fun xy => (bit xy, (xy.2, transcriptBefore s t xy))).snd.pmf (y, π) := by
                  rw [probDist_map_snd, hden]; have := hA.card_pos; positivity
                congr 1; apply congrArg shannonEntropy
                apply probDist_eq_of_pmf'; intro b
                rw [condDist_pmf _ hypos, probDist_map_snd, hden]
                have hnum : ((treeLaw T).map fun xy => (bit xy, (xy.2, transcriptBefore s t xy))).pmf (b, (y, π)) =
                    ((A.filter fun x => s.alice d x π = b).card : ℝ) *
                    ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                  simp only [ProbDist.map, Fintype.sum_prod_type]
                  have htl : ∀ x y', (treeLaw T).pmf (x, y') =
                      (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) :=
                    fun _ _ => rfl
                  simp_rw [htl]
                  have : ∀ x : TreeInput T 0,
                      (∑ y' : TreeInput T 1, if (bit (x, y'), (y', transcriptBefore s t (x, y'))) = (b, (y, π)) then
                        (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0) =
                      (if x ∈ A.filter (fun x => s.alice d x π = b) then (1 : ℝ) else 0) *
                        ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                    intro x; rw [Finset.sum_eq_single y]
                    · by_cases hx : x ∈ A
                      · have htr := (hiff' x y).mpr ⟨hx, hy⟩
                        have hbf : bit (x, y) = s.alice d x π := by rw [hbit_fn, htr]
                        by_cases hb : s.alice d x π = b <;> simp [hx, htr, hbf, hb]
                      · have hnt : transcriptBefore s t (x, y) ≠ π := fun h => hx ((hiff' x y).mp h).1
                        simp [hx, hnt]
                    · intro y' _ hne; simp [hne]
                    · simp
                  simp_rw [this, ← Finset.sum_mul, sum_ite_mem_one]
                rw [hnum, uniformOn_map_pmf]
                field_simp [hApos, hc0, hc1]; congr 2; ext; simp
              · have hy0 : ((treeLaw T).map fun xy => (xy.2, transcriptBefore s t xy)).pmf (y, π) = 0 := by
                  simp only [ProbDist.map]
                  apply Finset.sum_eq_zero; intro xy _
                  by_cases heq : (xy.2, transcriptBefore s t xy) = (y, π)
                  · have htr : transcriptBefore s t xy = π := congrArg Prod.snd heq
                    have hy' : xy.2 = y := congrArg Prod.fst heq
                    exact absurd (hy' ▸ ((hiff' xy.1 xy.2).mp htr).2) hy
                  · simp [heq]
                rw [hy0, zero_mul, zero_mul]
            simp_rw [hbit_yπ, hbit_π, ← Finset.sum_mul]
            congr 1
            rw [probDist_map_snd, probDist_map_snd]
            simp only [ProbDist.map]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro xy _
            rw [Finset.sum_eq_single xy.2]
            · simp
            · intro y _ hne; simp [hne.symm]
            · simp
        linarith
      · -- Bob speaks (`s.schedule d = true`)
        have hsp' : s.schedule d = true := by cases h : s.schedule d <;> simp_all
        have hbit_fn : ∀ xy, bit xy = s.bob d xy.2 (transcriptBefore s t xy) := by
          intro xy; have h := hfol xy; simp only [hsp', ↓reduceIte] at h; exact h
        have hzeroA : condEntropy ((treeLaw T).map fun xy => (bit xy, (xy.2, transcriptBefore s t xy))) = 0 := by
          have h := condEntropy_det_zero ((treeLaw T).map fun xy => (xy.2, transcriptBefore s t xy))
            (fun q => s.bob d q.1 q.2)
          rw [probDist_map_map] at h
          have heq : ((treeLaw T).map fun xy => (bit xy, (xy.2, transcriptBefore s t xy))) =
              ((treeLaw T).map fun xy => (s.bob d xy.2 (transcriptBefore s t xy), (xy.2, transcriptBefore s t xy))) := by
            congr 1; funext xy; simp [hbit_fn]
          rw [heq]; exact h
        have heqB : condEntropy ((treeLaw T).map fun xy => (bit xy, (xy.1, transcriptBefore s t xy))) =
            condEntropy ((treeLaw T).map fun xy => (bit xy, transcriptBefore s t xy)) := by
          rw [condEntropy_eq_expect, condEntropy_eq_expect]
          unfold distExpect
          rw [Fintype.sum_prod_type_right]
          apply Finset.sum_congr rfl; intro π _
          by_cases hπ : ((treeLaw T).map fun xy => (bit xy, transcriptBefore s t xy)).snd.pmf π = 0
          · rw [hπ, zero_mul]
            apply Finset.sum_eq_zero; intro x _
            have hx0 : ((treeLaw T).map fun xy => (bit xy, (xy.1, transcriptBefore s t xy))).snd.pmf (x, π) = 0 := by
              rw [probDist_map_snd] at hπ ⊢
              have hle : ((treeLaw T).map fun xy => (xy.1, transcriptBefore s t xy)).pmf (x, π) ≤
                  ((treeLaw T).map (transcriptBefore s t)).pmf π := by
                simp only [ProbDist.map]
                apply Finset.sum_le_sum; intro xy _
                by_cases h1 : xy.1 = x <;> by_cases h2 : transcriptBefore s t xy = π <;>
                  simp [h1, h2, (treeLaw T).nonneg]
              exact le_antisymm (by linarith) (ProbDist.nonneg _ _)
            rw [hx0, zero_mul]
          · have hπpos : 0 < ((treeLaw T).map fun xy => (bit xy, transcriptBefore s t xy)).snd.pmf π :=
              lt_of_le_of_ne (ProbDist.nonneg _ _) (Ne.symm hπ)
            have hcond_pos : 0 < ((treeLaw T).map fun xy =>
                (xy, ((treeProtocol T).prefix xy.1 xy.2 0 (Nat.zero_le T), transcriptBefore s t xy))).snd.pmf
                (Fin.elim0, π) := by
              rw [probDist_map_snd] at hπpos ⊢
              convert hπpos using 1
              simp only [ProbDist.map]
              apply Finset.sum_congr rfl; intro xy _
              have h0 : (treeProtocol T).prefix xy.1 xy.2 0 (Nat.zero_le T) = Fin.elim0 :=
                funext fun i => Fin.elim0 i
              simp [h0]
            obtain ⟨A, B, hA, hB, hiff, _⟩ :=
              treeLaw_cond_prefix_prod s 0 (Nat.zero_le T) t Fin.elim0 π hcond_pos
            have hiff' : ∀ x y, transcriptBefore s t (x, y) = π ↔ x ∈ A ∧ y ∈ B := by
              intro x y
              have h0 : (treeProtocol T).prefix x y 0 (Nat.zero_le T) = Fin.elim0 :=
                funext fun i => Fin.elim0 i
              simpa [h0] using hiff x y
            have hApos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
            have hBpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.card_pos.ne'
            have hc0 : (Fintype.card (TreeInput T 0) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
            have hc1 : (Fintype.card (TreeInput T 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
            have hbit_π : condDist ((treeLaw T).map fun xy => (bit xy, transcriptBefore s t xy)) π =
                (uniformOn B hB).map (fun y => s.bob d y π) := by
              apply probDist_eq_of_pmf'; intro b
              rw [condDist_pmf _ hπpos, probDist_map_snd]
              have hnum : ((treeLaw T).map fun xy => (bit xy, transcriptBefore s t xy)).pmf (b, π) =
                  (A.card : ℝ) * ((B.filter fun y => s.bob d y π = b).card : ℝ) *
                  ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                simp only [ProbDist.map, Fintype.sum_prod_type]
                have htl : ∀ x y, (treeLaw T).pmf (x, y) =
                    (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) :=
                  fun _ _ => rfl
                simp_rw [htl]
                have : ∀ x : TreeInput T 0, ∀ y : TreeInput T 1,
                    (if (bit (x, y), transcriptBefore s t (x, y)) = (b, π) then
                      (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0) =
                    (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ B ∧ s.bob d y π = b then (1 : ℝ) else 0) *
                      ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                  intro x y; by_cases hx : x ∈ A <;> by_cases hy : y ∈ B
                  · have htr := (hiff' x y).mpr ⟨hx, hy⟩
                    have hbf : bit (x, y) = s.bob d y π := by rw [hbit_fn, htr]
                    by_cases hb : s.bob d y π = b <;> simp [hx, hy, htr, hbf, hb]
                  · have hnt : transcriptBefore s t (x, y) ≠ π := fun h => hy ((hiff' x y).mp h).2
                    simp [hx, hy, hnt]
                  · have hnt : transcriptBefore s t (x, y) ≠ π := fun h => hx ((hiff' x y).mp h).1
                    simp [hx, hy, hnt]
                  · have hnt : transcriptBefore s t (x, y) ≠ π := fun h => hx ((hiff' x y).mp h).1
                    simp [hx, hy, hnt]
                simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum]
                have hB' : (∑ y : TreeInput T 1, if y ∈ B ∧ s.bob d y π = b then (1 : ℝ) else 0) =
                    ((B.filter fun y => s.bob d y π = b).card : ℝ) := by
                  have h1 : ∀ y : TreeInput T 1, (if y ∈ B ∧ s.bob d y π = b then (1 : ℝ) else 0) =
                      if y ∈ B.filter (fun y => s.bob d y π = b) then (1 : ℝ) else 0 := by
                    intro y; by_cases hy : y ∈ B <;> by_cases hb : s.bob d y π = b <;> simp [hy, hb]
                  simp_rw [h1]; exact sum_ite_mem_one _
                simp_rw [hB', ← Finset.sum_mul, sum_ite_mem_one]
              have hden : ((treeLaw T).map (transcriptBefore s t)).pmf π =
                  (A.card : ℝ) * (B.card : ℝ) *
                  ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                simp only [ProbDist.map, Fintype.sum_prod_type]
                have htl : ∀ x y, (treeLaw T).pmf (x, y) =
                    (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) :=
                  fun _ _ => rfl
                simp_rw [htl]
                have : ∀ x : TreeInput T 0, ∀ y : TreeInput T 1,
                    (if transcriptBefore s t (x, y) = π then
                      (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0) =
                    (if x ∈ A then (1 : ℝ) else 0) * (if y ∈ B then (1 : ℝ) else 0) *
                      ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                  intro x y; by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hiff' x y, hx, hy]
                simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, sum_ite_mem_one, ← Finset.sum_mul, sum_ite_mem_one]
              rw [hnum, hden, uniformOn_map_pmf]
              field_simp [hApos, hBpos, hc0, hc1]; congr 2; ext; simp
            have hbit_xπ : ∀ x : TreeInput T 0,
                ((treeLaw T).map fun xy => (bit xy, (xy.1, transcriptBefore s t xy))).snd.pmf (x, π) *
                shannonEntropy (condDist ((treeLaw T).map fun xy => (bit xy, (xy.1, transcriptBefore s t xy))) (x, π)) =
                ((treeLaw T).map fun xy => (bit xy, (xy.1, transcriptBefore s t xy))).snd.pmf (x, π) *
                shannonEntropy ((uniformOn B hB).map (fun y => s.bob d y π)) := by
              intro x
              rw [probDist_map_snd]
              by_cases hx : x ∈ A
              · have hden : ((treeLaw T).map fun xy => (xy.1, transcriptBefore s t xy)).pmf (x, π) =
                    (B.card : ℝ) * ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                  simp only [ProbDist.map, Fintype.sum_prod_type_right]
                  have htl : ∀ x' y, (treeLaw T).pmf (x', y) =
                      (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) :=
                    fun _ _ => rfl
                  simp_rw [htl]
                  have : ∀ y : TreeInput T 1,
                      (∑ x' : TreeInput T 0, if (x', transcriptBefore s t (x', y)) = (x, π) then
                        (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0) =
                      (if y ∈ B then (1 : ℝ) else 0) * ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                    intro y; rw [Finset.sum_eq_single x]
                    · simp [hiff' x y, hx]
                    · intro x' _ hne; simp [hne]
                    · simp
                  simp_rw [this, ← Finset.sum_mul, sum_ite_mem_one]
                have hxpos : 0 < ((treeLaw T).map fun xy => (bit xy, (xy.1, transcriptBefore s t xy))).snd.pmf (x, π) := by
                  rw [probDist_map_snd, hden]; have := hB.card_pos; positivity
                congr 1; apply congrArg shannonEntropy
                apply probDist_eq_of_pmf'; intro b
                rw [condDist_pmf _ hxpos, probDist_map_snd, hden]
                have hnum : ((treeLaw T).map fun xy => (bit xy, (xy.1, transcriptBefore s t xy))).pmf (b, (x, π)) =
                    ((B.filter fun y => s.bob d y π = b).card : ℝ) *
                    ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                  simp only [ProbDist.map, Fintype.sum_prod_type_right]
                  have htl : ∀ x' y, (treeLaw T).pmf (x', y) =
                      (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) :=
                    fun _ _ => rfl
                  simp_rw [htl]
                  have : ∀ y : TreeInput T 1,
                      (∑ x' : TreeInput T 0, if (bit (x', y), (x', transcriptBefore s t (x', y))) = (b, (x, π)) then
                        (1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ)) else 0) =
                      (if y ∈ B.filter (fun y => s.bob d y π = b) then (1 : ℝ) else 0) *
                        ((1 / (Fintype.card (TreeInput T 0) : ℝ)) * (1 / (Fintype.card (TreeInput T 1) : ℝ))) := by
                    intro y; rw [Finset.sum_eq_single x]
                    · by_cases hy : y ∈ B
                      · have htr := (hiff' x y).mpr ⟨hx, hy⟩
                        have hbf : bit (x, y) = s.bob d y π := by rw [hbit_fn, htr]
                        by_cases hb : s.bob d y π = b <;> simp [hy, htr, hbf, hb]
                      · have hnt : transcriptBefore s t (x, y) ≠ π := fun h => hy ((hiff' x y).mp h).2
                        simp [hy, hnt]
                    · intro x' _ hne; simp [hne]
                    · simp
                  simp_rw [this, ← Finset.sum_mul, sum_ite_mem_one]
                rw [hnum, uniformOn_map_pmf]
                field_simp [hBpos, hc0, hc1]; congr 2; ext; simp
              · have hx0 : ((treeLaw T).map fun xy => (xy.1, transcriptBefore s t xy)).pmf (x, π) = 0 := by
                  simp only [ProbDist.map]
                  apply Finset.sum_eq_zero; intro xy _
                  by_cases heq : (xy.1, transcriptBefore s t xy) = (x, π)
                  · have htr : transcriptBefore s t xy = π := congrArg Prod.snd heq
                    have hx' : xy.1 = x := congrArg Prod.fst heq
                    exact absurd (hx' ▸ ((hiff' xy.1 xy.2).mp htr).1) hx
                  · simp [heq]
                rw [hx0, zero_mul, zero_mul]
            simp_rw [hbit_xπ, hbit_π, ← Finset.sum_mul]
            congr 1
            rw [probDist_map_snd, probDist_map_snd]
            simp only [ProbDist.map]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro xy _
            rw [Finset.sum_eq_single xy.1]
            · simp
            · intro x _ hne; simp [hne.symm]
            · simp
        linarith
    · -- Slot `t` is erased: `DeliveredBefore mask (t + 1) ≃ DeliveredBefore mask t`!
      let eqv : (DeliveredBefore mask (t + 1) → Bool) ≃ (DeliveredBefore mask t → Bool) :=
        { toFun := fun f i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩
          invFun := fun g i => g ⟨i.1, lt_of_le_of_ne (Nat.le_of_lt_succ i.2) (fun h => by
            have : i.1.1 = ⟨t, ht⟩ := Fin.ext h
            exact hm (this ▸ i.1.2))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hH : shannonEntropy ((treeLaw T).map (transcriptBefore s (t + 1))) =
          shannonEntropy ((treeLaw T).map (transcriptBefore s t)) := by
        rw [← Bridge.shannonEntropy_map_equiv eqv, probDist_map_map]; rfl
      have hA : condEntropy ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s (t + 1) xy))) =
          condEntropy ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s t xy))) := by
        have h := condEntropy_map_equiv_snd
          ((treeLaw T).map fun xy => (xy.1, (xy.2, transcriptBefore s (t + 1) xy)))
          (Equiv.prodCongr (Equiv.refl (TreeInput T 1)) eqv)
        rw [probDist_map_map] at h; exact h.symm
      have hB : condEntropy ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s (t + 1) xy))) =
          condEntropy ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s t xy))) := by
        have h := condEntropy_map_equiv_snd
          ((treeLaw T).map fun xy => (xy.2, (xy.1, transcriptBefore s (t + 1) xy)))
          (Equiv.prodCongr (Equiv.refl (TreeInput T 0)) eqv)
        rw [probDist_map_map] at h; exact h.symm
      rw [hH, hA, hB]
      exact hih

end InfoTheory.PaperProofs.InteractiveCodingBecCapacity
