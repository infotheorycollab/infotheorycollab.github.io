import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.AnchorHansel
import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.HessianWeights
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.BigOperators
import Lean.Util.CollectAxioms

/-! Counting coordinate patterns in the average over the unfixed anchor words. -/

open Finset InfoTheory

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

variable {k n : ℕ}

private abbrev Word (k n : ℕ) := Fin n → Fin k

/-- The empirical coordinate distribution of a finite codebook. -/
noncomputable def symbolMass (C : Finset (Word k n)) (i : Fin n) (a : Fin k) : ℝ :=
  ((C.filter fun w => w i = a).card : ℝ) / (C.card : ℝ)

private theorem sum_symbolMass (C : Finset (Word k n)) (i : Fin n) (S : Finset (Fin k)) :
    ∑ a ∈ S, symbolMass C i a =
      ((C.filter fun w => w i ∈ S).card : ℝ) / (C.card : ℝ) := by
  classical
  simp only [symbolMass, ← Finset.sum_div, ← Nat.cast_sum]
  rw [Finset.sum_card_fiberwise_eq_card_filter]

theorem sum_symbolMass_univ {C : Finset (Word k n)} (hC : C.Nonempty) (i : Fin n) :
    ∑ a, symbolMass C i a = 1 := by
  classical
  rw [sum_symbolMass, Finset.filter_true_of_mem (fun _ _ => Finset.mem_univ _)]
  exact div_self (Nat.cast_ne_zero.mpr hC.card_ne_zero)

theorem symbolMass_nonneg (C : Finset (Word k n)) (i : Fin n) (a : Fin k) :
    0 ≤ symbolMass C i a := by unfold symbolMass; positivity

theorem symbolMass_pos_of_mem {C : Finset (Word k n)} {w : Word k n} (hw : w ∈ C)
    (i : Fin n) : 0 < symbolMass C i (w i) := by
  unfold symbolMass
  have hp := Finset.card_pos.mpr (show (C.filter fun v => v i = w i).Nonempty from
    ⟨w,Finset.mem_filter.mpr ⟨hw,rfl⟩⟩)
  exact div_pos (by exact_mod_cast hp) (by exact_mod_cast (Finset.card_pos.mpr ⟨w,hw⟩))

theorem symbolMass_expect {C : Finset (Word k n)} (hC : C.Nonempty) (i : Fin n) (g : Fin k → ℝ) :
    (∑ x ∈ C, g (x i)) = (C.card : ℝ)*(∑ a, symbolMass C i a*g a) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.univ)
    (g := fun x : Word k n => x i) (fun _ _ => Finset.mem_univ _) (fun w => g (w i))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he (w : Word k n) (hw : w ∈ C.filter (fun w => w i = a)) : g (w i) = g a :=
    congrArg g (Finset.mem_filter.mp hw).2
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
  unfold symbolMass
  have hC' : ((C.card : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_ne_zero
  field_simp <;> ring

private theorem anchorContribution_eq {C H : Finset (Word k n)} (hC : C.Nonempty) (i : Fin n)
    (h : Set.InjOn (fun w : Fin n → Fin k => w i) ↑H) :
    anchorContribution C H i = 1 - ∑ a ∈ H.image (fun w => w i), symbolMass C i a := by
  classical
  rw [anchorContribution, if_pos h, ← sum_symbolMass_univ hC i]
  rw [← Finset.sum_sdiff (Finset.subset_univ _), add_sub_cancel_right, sum_symbolMass]
  have he : C.filter (fun w => w i ∈ Finset.univ \ H.image (fun v => v i)) =
      C.filter (fun w => w i ∉ H.image (fun v => v i)) := by
    ext w
    simp
  rw [he]

private noncomputable def anchorWords (C : Finset (Word k n)) (x y : Word k n) :=
  (C.erase x).erase y

private noncomputable def anchorSet {C : Finset (Word k n)} {x y : Word k n} {j : ℕ}
    (t : Fin j ↪ anchorWords C x y) : Finset (Word k n) := by
  classical
  exact insert x (insert y (Finset.univ.map (t.trans (Function.Embedding.subtype _))))

private theorem mem_anchorWords {C : Finset (Word k n)} {x y z : Word k n} :
    z ∈ anchorWords C x y ↔ z ≠ y ∧ z ≠ x ∧ z ∈ C := by
  classical
  simp [anchorWords, Finset.mem_erase]

private theorem mem_anchorSet {C : Finset (Word k n)} {x y z : Word k n} {j : ℕ}
    (t : Fin j ↪ anchorWords C x y) :
    z ∈ anchorSet t ↔ z = x ∨ z = y ∨ ∃ a, (t a).val = z := by
  classical
  simp [anchorSet, Finset.mem_map]

private theorem anchorSet_subset {C : Finset (Word k n)} {x y : Word k n}
    {j : ℕ} (hx : x ∈ C) (hy : y ∈ C) (t : Fin j ↪ anchorWords C x y) :
    anchorSet t ⊆ C := by
  intro z hz
  rcases (mem_anchorSet t).mp hz with rfl | rfl | ⟨l,rfl⟩
  · exact hx
  · exact hy
  · exact (mem_anchorWords.mp (t l).property).2.2

private theorem anchorSet_card {C : Finset (Word k n)} {x y : Word k n} {j : ℕ}
    (hxy : x ≠ y) (t : Fin j ↪ anchorWords C x y) : (anchorSet t).card = j+2 := by
  classical
  let U := Finset.univ.map (t.trans (Function.Embedding.subtype _))
  have hy : y ∉ U := by
    intro h
    obtain ⟨l,_,he⟩ := Finset.mem_map.mp h
    exact (mem_anchorWords.mp (t l).property).1 he
  have hx : x ∉ insert y U := by
    intro h
    rcases Finset.mem_insert.mp h with hh | hh
    · exact hxy hh
    · obtain ⟨l,_,he⟩ := Finset.mem_map.mp hh
      exact (mem_anchorWords.mp (t l).property).2.1 he
  change (insert x (insert y U)).card = _
  rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy]
  simp [U]

private theorem anchor_pattern_iff {C : Finset (Word k n)} {x y : Word k n} {j : ℕ}
    (hxy : x ≠ y) (t : Fin j ↪ anchorWords C x y) (i : Fin n) :
    Set.InjOn (fun w : Fin n → Fin k => w i) ↑(anchorSet t) ↔
      x i ≠ y i ∧ (∀ l, (t l).val i ≠ x i ∧ (t l).val i ≠ y i) ∧
      Function.Injective (fun l => (t l).val i) := by
  have hx : x ∈ anchorSet t := (mem_anchorSet t).mpr (Or.inl rfl)
  have hy : y ∈ anchorSet t := (mem_anchorSet t).mpr (Or.inr (Or.inl rfl))
  have ht (l : Fin j) : (t l).val ∈ anchorSet t :=
    (mem_anchorSet t).mpr (Or.inr (Or.inr ⟨l,rfl⟩))
  have htx (l : Fin j) : (t l).val ≠ x := (mem_anchorWords.mp (t l).property).2.1
  have hty (l : Fin j) : (t l).val ≠ y := (mem_anchorWords.mp (t l).property).1
  constructor
  · intro h
    exact ⟨fun hh => hxy (h hx hy hh),
      fun l => ⟨fun hh => htx l (h (ht l) hx hh),fun hh => hty l (h (ht l) hy hh)⟩,
      fun l l' hh => t.injective (Subtype.ext (h (ht l) (ht l') hh))⟩
  · rintro ⟨hxy',hex,hinj⟩ u hu v hv he
    rcases (mem_anchorSet t).mp hu with rfl | rfl | ⟨l,rfl⟩ <;>
      rcases (mem_anchorSet t).mp hv with rfl | rfl | ⟨l',rfl⟩
    · rfl
    · exact (hxy' he).elim
    · exact ((hex l').1 he.symm).elim
    · exact (hxy' he.symm).elim
    · rfl
    · exact ((hex l').2 he.symm).elim
    · exact ((hex l).1 he).elim
    · exact ((hex l).2 he).elim
    · cases hinj he
      rfl

private abbrev symbolRemainder (a b : Fin k) : Finset (Fin k) :=
  (Finset.univ.erase a).erase b

private abbrev symbolFibre (C : Finset (Word k n)) (i : Fin n) (a : Fin k) :=
  C.filter fun w => w i = a

private noncomputable def anchorPatternEquiv {C : Finset (Word k n)} {x y : Word k n}
    {j : ℕ} (i : Fin n) (hxy : x ≠ y) (hxi : x i ≠ y i) :
    {t : Fin j ↪ anchorWords C x y // Set.InjOn (fun w : Fin n → Fin k => w i) ↑(anchorSet t)} ≃
      Σ t : Fin j ↪ symbolRemainder (x i) (y i), ∀ l : Fin j, ↥(symbolFibre C i (t l).val) := by
  classical
  let project (t : {t : Fin j ↪ anchorWords C x y //
      Set.InjOn (fun w : Fin n → Fin k => w i) ↑(anchorSet t)}) : Fin j ↪ symbolRemainder (x i) (y i) :=
    ⟨fun l => ⟨(t.val l).val i, by
        have h := (anchor_pattern_iff hxy t.val i).mp t.property
        simp [(h.2.1 l).1,(h.2.1 l).2]⟩,
      fun _ _ he => ((anchor_pattern_iff hxy t.val i).mp t.property).2.2
        (congrArg Subtype.val he)⟩
  let reconstruct (t : Fin j ↪ symbolRemainder (x i) (y i))
      (z : ∀ l : Fin j, ↥(symbolFibre C i (t l).val)) : Fin j ↪ anchorWords C x y :=
    ⟨fun l => ⟨(z l).val, mem_anchorWords.mpr (by
      have ht : (t l).val ≠ y i ∧ (t l).val ≠ x i := by
        simpa only [symbolRemainder,Finset.mem_erase,Finset.mem_univ,and_true] using (t l).property
      obtain ⟨hc,he⟩ := Finset.mem_filter.mp (z l).property
      exact ⟨fun h => ht.1 (he.symm.trans (congrFun h i)),
        fun h => ht.2 (he.symm.trans (congrFun h i)),hc⟩)⟩,
      fun l l' he => t.injective (Subtype.ext (by
        rw [← (Finset.mem_filter.mp (z l).property).2, ← (Finset.mem_filter.mp (z l').property).2]
        exact congrFun (congrArg Subtype.val he) i))⟩
  let rebuild (t : Fin j ↪ symbolRemainder (x i) (y i))
      (z : ∀ l : Fin j, ↥(symbolFibre C i (t l).val)) :
      {t : Fin j ↪ anchorWords C x y // Set.InjOn (fun w : Fin n → Fin k => w i) ↑(anchorSet t)} :=
    ⟨reconstruct t z,(anchor_pattern_iff hxy _ i).mpr (by
      have ht (l : Fin j) : (t l).val ≠ y i ∧ (t l).val ≠ x i := by
        simpa only [symbolRemainder,Finset.mem_erase,Finset.mem_univ,and_true] using (t l).property
      have hz (l : Fin j) : (reconstruct t z l).val i = (t l).val :=
        (Finset.mem_filter.mp (z l).property).2
      exact ⟨hxi,fun l => ⟨(hz l).trans_ne (ht l).2,(hz l).trans_ne (ht l).1⟩,
        fun l l' he => t.injective (Subtype.ext ((hz l).symm.trans (he.trans (hz l'))))⟩)⟩
  refine ⟨fun t => ⟨project t,fun l => ⟨(t.val l).val,Finset.mem_filter.mpr
      ⟨(mem_anchorWords.mp (t.val l).property).2.2,rfl⟩⟩⟩,
    fun z => rebuild z.1 z.2, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    exact DFunLike.ext _ _ fun l => Subtype.ext rfl
  · rintro ⟨t,z⟩
    have hproject : project (rebuild t z) = t := DFunLike.ext _ _ fun l =>
      Subtype.ext (Finset.mem_filter.mp (z l).property).2
    apply Sigma.ext hproject
    -- The transport changes the proof of fibre membership, leaving the word unchanged.
    have transport (u v : Fin j ↪ symbolRemainder (x i) (y i)) (h : u = v)
        (p : ∀ l : Fin j, ↥(symbolFibre C i (u l).val)) (q : ∀ l : Fin j, ↥(symbolFibre C i (v l).val))
        (he : ∀ l, (p l).val = (q l).val) : HEq p q := by
      subst v
      exact heq_of_eq (funext fun l => Subtype.ext (he l))
    apply transport _ _ hproject
    intro l
    rfl

private theorem anchorContribution_pattern {C : Finset (Word k n)} {x y : Word k n} {j : ℕ}
    (hC : C.Nonempty) (hxy : x ≠ y) (t : Fin j ↪ anchorWords C x y) (i : Fin n)
    (h : Set.InjOn (fun w : Fin n → Fin k => w i) ↑(anchorSet t)) :
    anchorContribution C (anchorSet t) i =
      1-symbolMass C i (x i)-symbolMass C i (y i)-∑ l, symbolMass C i ((t l).val i) := by
  classical
  let e : Fin j ↪ Fin k := ⟨fun l => (t l).val i,((anchor_pattern_iff hxy t i).mp h).2.2⟩
  let R := Finset.univ.map e
  have hR : (anchorSet t).image (fun w => w i) = insert (x i) (insert (y i) R) := by
    ext a
    constructor
    · intro ha
      obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp ha
      rcases (mem_anchorSet t).mp hw with rfl | rfl | ⟨l,rfl⟩
      · simp
      · simp
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_map.mpr ⟨l,Finset.mem_univ _,rfl⟩))
    · intro ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_image.mpr ⟨x,(mem_anchorSet t).mpr (Or.inl rfl),rfl⟩
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_image.mpr ⟨y,(mem_anchorSet t).mpr (Or.inr (Or.inl rfl)),rfl⟩
      obtain ⟨l,_,rfl⟩ := Finset.mem_map.mp ha
      exact Finset.mem_image.mpr ⟨(t l).val,(mem_anchorSet t).mpr (Or.inr (Or.inr ⟨l,rfl⟩)),rfl⟩
  have hy : y i ∉ R := by
    intro hh
    obtain ⟨l,_,hh⟩ := Finset.mem_map.mp hh
    exact (((anchor_pattern_iff hxy t i).mp h).2.1 l).2 hh
  have hx : x i ∉ insert (y i) R := by
    intro hh
    rcases Finset.mem_insert.mp hh with hh | hh
    · exact ((anchor_pattern_iff hxy t i).mp h).1 hh
    · obtain ⟨l,_,hh⟩ := Finset.mem_map.mp hh
      exact (((anchor_pattern_iff hxy t i).mp h).2.1 l).1 hh
  rw [anchorContribution_eq hC i h, hR, Finset.sum_insert hx, Finset.sum_insert hy]
  change _ - (_ + (_ + ∑ a ∈ Finset.univ.map e, symbolMass C i a)) = _
  rw [Finset.sum_map]
  dsimp only [e,Function.Embedding.coeFn_mk]
  ring

private theorem sum_anchorContribution {C : Finset (Word k n)} {x y : Word k n} {j : ℕ}
    (hC : C.Nonempty) (hxy : x ≠ y) (i : Fin n) (hj : j+4 = k) :
    (∑ t : Fin j ↪ anchorWords C x y, anchorContribution C (anchorSet t) i) =
      (C.card : ℝ)^j * pairWeight k (symbolMass C i) (x i) (y i) := by
  classical
  by_cases hi : x i = y i
  · have hz (t : Fin j ↪ anchorWords C x y) : anchorContribution C (anchorSet t) i = 0 :=
      by rw [anchorContribution, if_neg (fun h => ((anchor_pattern_iff hxy t i).mp h).1 hi)]
    simp [pairWeight,hi,hz]
  let f := symbolMass C i
  let p (t : Fin j ↪ symbolRemainder (x i) (y i)) :=
    1-f (x i)-f (y i)-∑ l, f (t l).val
  have hgood :
      (∑ t : Fin j ↪ anchorWords C x y, anchorContribution C (anchorSet t) i) =
        ∑ t : {t : Fin j ↪ anchorWords C x y // Set.InjOn (fun w : Fin n → Fin k => w i) ↑(anchorSet t)},
          anchorContribution C (anchorSet t.val) i := by
    let P (t : Fin j ↪ anchorWords C x y) :=
      Set.InjOn (fun w : Fin n → Fin k => w i) ↑(anchorSet t)
    let v (t : Fin j ↪ anchorWords C x y) := anchorContribution C (anchorSet t) i
    have he := Finset.sum_subtype_eq_sum_filter (s:=Finset.univ) (p:=P) v
    rw [Finset.subtype_univ,Finset.sum_filter] at he
    calc
      _ = ∑ t, if P t then v t else 0 := Finset.sum_congr rfl fun t _ => by
        by_cases h : P t
        · simp [v,h]
        · rw [if_neg h]
          change anchorContribution C (anchorSet t) i = 0
          rw [anchorContribution,if_neg h]
      _ = _ := he.symm
  let e := anchorPatternEquiv (C:=C) i hxy hi (j:=j)
  have hcomp (t : {t : Fin j ↪ anchorWords C x y // Set.InjOn (fun w : Fin n → Fin k => w i) ↑(anchorSet t)}) :
      anchorContribution C (anchorSet t.val) i = p (e t).1 :=
    anchorContribution_pattern hC hxy t.val i t.property
  simp_rw [hgood,hcomp]
  rw [e.sum_comp (fun z => p z.1),Fintype.sum_sigma]
  have hcount (t : Fin j ↪ symbolRemainder (x i) (y i)) :
      (∑ _ : (∀ l : Fin j, ↥(symbolFibre C i (t l).val)), p t) =
        (C.card : ℝ)^j * ((∏ l, f (t l).val) * p t) := by
    have hCp : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_ne_zero
    have hf (l : Fin j) : ((symbolFibre C i (t l).val).card : ℝ) =
        (C.card : ℝ) * f (t l).val := by
      dsimp [f,symbolMass,symbolFibre]
      field_simp
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_pi,Fintype.card_coe,
      Nat.cast_prod,hf,Finset.prod_mul_distrib,Finset.prod_const,Fintype.card_fin]
    ring
  simp_rw [hcount]
  rw [← Finset.mul_sum]
  have hdegree : k-3 = j+1 := by omega
  simp only [pairWeight, if_neg hi, hdegree]
  have hh := ordered_anchor_hessian hi j f (sum_symbolMass_univ hC i)
  rw [elementary_hessian hi (j+1) f] at hh
  rw [← hh]

/-- Weighted Hansel distance for every pair in every perfect k-hash code. -/
theorem weighted_hansel_distance (hk : 4 ≤ k) {C : Finset (Word k n)} (hC : IsPerfectHashCode k n C)
    (hM : k ≤ C.card) {x y : Word k n} (hx : x ∈ C) (hy : y ∈ C) (hxy : x ≠ y) :
    (1-(k-2 : ℕ)/(C.card : ℝ))^(k-3) * log2 ((C.card-(k-2) : ℕ) : ℝ) ≤
      ∑ i, pairWeight k (symbolMass C i) (x i) (y i) := by
  classical
  let j := k-4
  let A := Fin j ↪ anchorWords C x y
  let M : ℝ := C.card
  let N : ℝ := (C.card-(k-2) : ℕ)
  let G := ∑ i, pairWeight k (symbolMass C i) (x i) (y i)
  have hCp : (0 : ℝ) < M := by
    dsimp [M]
    exact_mod_cast (show 0 < C.card by omega)
  have hN : 1 ≤ N := by
    dsimp [N]
    exact_mod_cast (show 1 ≤ C.card-(k-2) by omega)
  have hNlog : 0 ≤ log2 N := by
    unfold log2
    exact div_nonneg (Real.log_nonneg hN) (Real.log_nonneg (by norm_num))
  have hNpos : 0 < N := by linarith
  have hAc : (N^j : ℝ) ≤ Fintype.card A := by
    have hy' : y ∈ C.erase x := Finset.mem_erase.mpr ⟨hxy.symm,hy⟩
    have hc : (anchorWords C x y).card = C.card-2 := by
      rw [anchorWords,Finset.card_erase_of_mem hy',Finset.card_erase_of_mem hx]
      omega
    have h := Nat.pow_sub_le_descFactorial (C.card-2) j
    have hbase : C.card-(k-2) ≤ (C.card-2)+1-j := by dsimp [j]; omega
    change ((C.card-(k-2) : ℕ) : ℝ)^j ≤ (Fintype.card A : ℝ)
    norm_cast
    rw [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe,hc]
    exact (Nat.pow_le_pow_left hbase j).trans h
  have hcard (t : A) : (anchorSet t).card = k-2 := by
    rw [anchorSet_card hxy]
    dsimp [j]
    omega
  have hsum : (Fintype.card A : ℝ) * (N/M * log2 N) ≤ M^j * G := by
    calc
      _ = ∑ _ : A, N/M * log2 N := by simp [nsmul_eq_mul]
      _ ≤ ∑ t : A, ∑ i, anchorContribution C (anchorSet t) i := by
        apply Finset.sum_le_sum
        intro t _
        exact fixed_anchor_hansel (by omega) hC hM (anchorSet_subset hx hy t) (hcard t)
      _ = _ := by
        rw [Finset.sum_comm]
        unfold G
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ =>
          sum_anchorContribution (C:=C) (x:=x) (y:=y) (j:=j) ⟨x,hx⟩ hxy i (by dsimp [j]; omega)
  have hmain := (mul_le_mul_of_nonneg_right hAc (mul_nonneg (div_nonneg hNpos.le hCp.le) hNlog)).trans hsum
  have hMcast : 1-(k-2 : ℕ)/(C.card : ℝ) = N/M := by
    dsimp [N,M]
    rw [Nat.cast_sub (show k-2 ≤ C.card by omega)]
    field_simp [show (C.card : ℝ) ≠ 0 from hCp.ne'] <;> ring
  rw [hMcast, show k-3 = j+1 by dsimp [j]; omega]
  apply (mul_le_mul_iff_right₀ (pow_pos hCp j)).mp
  convert hmain using 1
  · rw [div_pow,pow_succ N j,pow_succ M j]
    field_simp <;> ring

run_cmd do
  for result in #[``sum_symbolMass_univ, ``anchorContribution_eq, ``anchorSet_subset,
      ``anchorSet_card, ``anchor_pattern_iff, ``weighted_hansel_distance] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
