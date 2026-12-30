import InfoTheory.Known.ZeroError
import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.Affine
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi

/-!
# Pentagon lower bound for the binary adder MAC

An independent set in a strong power of the collision graph gives a uniquely
decodable partner for the corresponding plain power of the first codebook.
-/

open scoped BigOperators
open Filter InfoTheory
open scoped Topology

namespace InfoTheory.PaperProofs.ZeroErrorMacAdder

/-- Flatten a finite family of block words into an ordinary codebook. -/
def flattenCodebook {m d : ℕ} (C : Finset (Fin m → Fin d → Fin 2)) :
    Finset (Fin (m * d) → Fin 2) :=
  C.map ⟨flattenWord, flattenWord_injective m d⟩

@[simp] theorem flattenCodebook_card {m d : ℕ} (C : Finset (Fin m → Fin d → Fin 2)) :
    (flattenCodebook C).card = C.card := by
  simp [flattenCodebook]

/-- Concatenation of all `m` first-user codewords from the same codebook. -/
def adderBlockPower {d : ℕ} (A : Finset (Fin d → Fin 2)) (m : ℕ) :
    Finset (Fin (m * d) → Fin 2) :=
  flattenCodebook (Fintype.piFinset (fun _ : Fin m => A))

theorem adderBlockPower_card {d : ℕ} (A : Finset (Fin d → Fin 2)) (m : ℕ) :
    (adderBlockPower A m).card = A.card ^ m := by
  simp [adderBlockPower, flattenCodebook, Fintype.card_piFinset]

/-- Independence of the partner in the collision graph power excludes every
collision between different concatenated second-user words. -/
theorem isAdderMACCode_of_indep_strongPower {d m : ℕ} (A : Finset (Fin d → Fin 2))
    (B : Finset (Fin m → Fin d → Fin 2))
    (hB : IsIndepSet (strongPower (collisionGraph A) m) B) :
    IsAdderMACCode (m * d) (adderBlockPower A m) (flattenCodebook B) := by
  intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ h
  obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_map.mp ha₁
  obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_map.mp ha₂
  obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_map.mp hb₁
  obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_map.mp hb₂
  have hsum := (flattenWord_sum_iff u₁ u₂ v₁ v₂).mp h
  have hv : v₁ = v₂ := by
    by_contra hne
    apply hB v₁ hv₁ v₂ hv₂
    refine ⟨hne, fun j => ?_⟩
    by_cases hj : v₁ j = v₂ j
    · exact Or.inl hj
    · exact Or.inr ⟨hj, u₁ j, Fintype.mem_piFinset.mp hu₁ j,
        u₂ j, Fintype.mem_piFinset.mp hu₂ j, hsum j⟩
  subst v₂
  have hu : u₁ = u₂ := by
    funext j i
    exact Fin.ext (Nat.add_right_cancel (hsum j i))
  exact ⟨congrArg flattenWord hu, rfl⟩

/-- The exact size of the selected pentagon code of length `j`. -/
def pentagonPowerSize (j : ℕ) : ℕ :=
  5 ^ (j / 2) * 2 ^ (j % 2)

theorem pentagonPowerSize_pos (j : ℕ) : 0 < pentagonPowerSize j := by
  unfold pentagonPowerSize
  positivity

/-- A pentagon power contains an independent set of exactly the desired size.
This uses the independent pair and Shannon's five-word square construction. -/
theorem exists_pentagonPower_indep (j : ℕ) :
    ∃ I : Finset (Fin j → ZMod 5),
      IsIndepSet (strongPower (cycleGraph 5) j) I ∧ I.card = pentagonPowerSize j := by
  classical
  have hEven (n : ℕ) : 5 ^ n ≤ indepNumber (strongPower (cycleGraph 5) (2 * n)) := by
    induction n with
    | zero => simp [Known.indepNumber_strongPower_zero]
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_succ]
      exact (Nat.mul_le_mul ih Known.indepNumber_strongPower_cycle5_two_ge).trans
        (Known.indepNumber_strongPower_add_ge _ _ _)
  have hOne : 2 ≤ indepNumber (strongPower (cycleGraph 5) 1) := by
    simpa only [Known.indepNumber_cycle5] using
      Known.indepNumber_le_indepNumber_strongPower_one (cycleGraph 5)
  have hBound : pentagonPowerSize j ≤ indepNumber (strongPower (cycleGraph 5) j) := by
    have hsplit : j = 2 * (j / 2) + j % 2 := by omega
    have hrem : j % 2 = 0 ∨ j % 2 = 1 := by omega
    rcases hrem with h0 | h1
    · rw [pentagonPowerSize, h0, pow_zero, mul_one]
      have hj : 2 * (j / 2) = j := by omega
      exact (hEven (j / 2)).trans
        (congrArg (fun n => indepNumber (strongPower (cycleGraph 5) n)) hj).le
    · rw [pentagonPowerSize, h1, pow_one]
      have h := (Nat.mul_le_mul (hEven (j / 2)) hOne).trans
        (Known.indepNumber_strongPower_add_ge (cycleGraph 5) (2 * (j / 2)) 1)
      rwa [← h1, ← hsplit] at h
  obtain ⟨J, hJ, hcard⟩ := Known.exists_indepSet_card_eq_indepNumber (strongPower (cycleGraph 5) j)
  rw [← hcard] at hBound
  obtain ⟨I, hIJ, hI⟩ := Finset.exists_subset_card_eq hBound
  exact ⟨I, fun u hu v hv => hJ u (hIJ hu) v (hIJ hv), hI⟩

section IsolatedPentagon

variable {V : Type*} {m : ℕ}

/-- Place a pentagon word at the positions in the mask, and an isolated word
at the remaining positions. -/
private noncomputable def pentagonFill (p : ZMod 5 ↪ V) (S : Finset (Fin m))
    (w : (Fin S.card → ZMod 5) × ((Sᶜ : Finset (Fin m)) → V)) (i : Fin m) : V :=
  if hi : i ∈ S then p (w.1 (S.equivFin ⟨i, hi⟩))
  else w.2 ⟨i, Finset.mem_compl.mpr hi⟩

private theorem pentagonFill_injective (p : ZMod 5 ↪ V) (S : Finset (Fin m)) :
    Function.Injective (pentagonFill p S) := by
  intro u v heq
  apply Prod.ext
  · funext j
    let i := S.equivFin.symm j
    have h := congrFun heq (i : Fin m)
    have hij : S.equivFin i = j := S.equivFin.apply_symm_apply j
    exact p.injective (by simpa only [pentagonFill, dite_eq_left i.property, hij] using h)
  · funext i
    have h := congrFun heq (i : Fin m)
    simpa only [pentagonFill, dite_eq_right (Finset.mem_compl.mp i.property)] using h

private noncomputable def pentagonSlice (p : ZMod 5 ↪ V) (K : Finset V)
    (I : ∀ j : ℕ, Finset (Fin j → ZMod 5)) (S : Finset (Fin m)) : Finset (Fin m → V) :=
  (I S.card ×ˢ Fintype.piFinset (fun _ : (Sᶜ : Finset (Fin m)) => K)).map
    ⟨pentagonFill p S, pentagonFill_injective p S⟩

private theorem pentagonFill_isolated (p : ZMod 5 ↪ V) (K : Finset V)
    {S : Finset (Fin m)} {w : (Fin S.card → ZMod 5) × ((Sᶜ : Finset (Fin m)) → V)}
    (hw : w.2 ∈ Fintype.piFinset (fun _ => K)) {i : Fin m} (hi : i ∉ S) :
    pentagonFill p S w i ∈ K := by
  rw [pentagonFill, dite_eq_right hi]
  exact Fintype.mem_piFinset.mp hw ⟨i, Finset.mem_compl.mpr hi⟩

private theorem pentagonFill_cycle_iff (p : ZMod 5 ↪ V) (K : Finset V)
    (hKP : Disjoint K (Finset.univ.map p))
    {S : Finset (Fin m)} {w : (Fin S.card → ZMod 5) × ((Sᶜ : Finset (Fin m)) → V)}
    (hw : w.2 ∈ Fintype.piFinset (fun _ => K)) (i : Fin m) :
    pentagonFill p S w i ∈ Finset.univ.map p ↔ i ∈ S := by
  constructor
  · intro hi
    by_contra hnot
    exact Finset.disjoint_left.mp hKP (pentagonFill_isolated p K hw hnot) hi
  · intro hi
    rw [pentagonFill, dite_eq_left hi]
    exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩

private theorem pentagonSlice_disjoint (p : ZMod 5 ↪ V) (K : Finset V)
    (hKP : Disjoint K (Finset.univ.map p))
    (I : ∀ j : ℕ, Finset (Fin j → ZMod 5)) {S T : Finset (Fin m)} (hne : S ≠ T) :
    Disjoint (pentagonSlice p K I S) (pentagonSlice p K I T) := by
  apply Finset.disjoint_left.mpr
  intro b hb hb'
  obtain ⟨u, hu, hueq⟩ := Finset.mem_map.mp hb
  obtain ⟨v, hv, hveq⟩ := Finset.mem_map.mp hb'
  apply hne
  ext i
  exact (pentagonFill_cycle_iff p K hKP (Finset.mem_product.mp hu).2 i).symm.trans
    (by rw [show pentagonFill p S u = pentagonFill p T v from hueq.trans hveq.symm]
        exact pentagonFill_cycle_iff p K hKP (Finset.mem_product.mp hv).2 i)

variable [DecidableEq V]

/-- The exact binomial count for independent words formed by inserting copies
of the pentagon codes among isolated symbols. -/
theorem exists_pentagon_isolated_indep (G : SimpleGraph V) (K : Finset V) (p : ZMod 5 ↪ V)
    (hKP : Disjoint K (Finset.univ.map p))
    (hIso : ∀ x ∈ K, ∀ y ∈ K ∪ Finset.univ.map p, ¬ G.Adj x y)
    (hCycle : ∀ x y, G.Adj (p x) (p y) ↔ (cycleGraph 5).Adj x y) (m : ℕ) :
    ∃ B : Finset (Fin m → V), IsIndepSet (strongPower G m) B ∧
      B.card = ∑ j ∈ Finset.range (m + 1), m.choose j * K.card ^ (m - j) * pentagonPowerSize j := by
  classical
  choose I hI hIcard using exists_pentagonPower_indep
  let L := (Finset.univ : Finset (Fin m)).powerset
  have hL : (L : Set (Finset (Fin m))).PairwiseDisjoint (pentagonSlice p K I) :=
    fun _ _ _ _ h => pentagonSlice_disjoint p K hKP I h
  let B := L.disjiUnion (pentagonSlice p K I) hL
  refine ⟨B, ?_, ?_⟩
  · intro b hb b' hb' ⟨hne, hadj⟩
    obtain ⟨S, _, hbS⟩ := Finset.mem_disjiUnion.mp hb
    obtain ⟨T, _, hb'T⟩ := Finset.mem_disjiUnion.mp hb'
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hbS
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hb'T
    have hu' := (Finset.mem_product.mp hu).2
    have hv' := (Finset.mem_product.mp hv).2
    have hmem (X : Finset (Fin m))
        (w : (Fin X.card → ZMod 5) × ((Xᶜ : Finset (Fin m)) → V))
        (hw : w.2 ∈ Fintype.piFinset (fun _ => K)) (i : Fin m) :
        pentagonFill p X w i ∈ K ∪ Finset.univ.map p := by
      by_cases hi : i ∈ X
      · exact Finset.mem_union_right _ ((pentagonFill_cycle_iff p K hKP hw i).mpr hi)
      · exact Finset.mem_union_left _ (pentagonFill_isolated p K hw hi)
    have hmask : S = T := by
      ext i
      rw [← pentagonFill_cycle_iff p K hKP hu' i, ← pentagonFill_cycle_iff p K hKP hv' i]
      rcases hadj i with heq | ha
      · exact Iff.of_eq (congrArg (fun x => x ∈ Finset.univ.map p) heq)
      · have hno := fun hk => hIso _ hk _ (hmem T v hv' i) ha
        have hno' := fun hk => hIso _ hk _ (hmem S u hu' i) ((G.adj_comm _ _).mp ha)
        exact iff_of_true ((Finset.mem_union.mp (hmem S u hu' i)).resolve_left hno)
          ((Finset.mem_union.mp (hmem T v hv' i)).resolve_left hno')
    subst T
    change pentagonFill p S u ≠ pentagonFill p S v at hne
    change ∀ i, pentagonFill p S u i = pentagonFill p S v i ∨
      G.Adj (pentagonFill p S u i) (pentagonFill p S v i) at hadj
    have heq : u.1 = v.1 := by
      by_contra hne'
      apply hI S.card u.1 (Finset.mem_product.mp hu).1 v.1 (Finset.mem_product.mp hv).1
      refine ⟨hne', fun j => ?_⟩
      let i := S.equivFin.symm j
      have hi : (i : Fin m) ∈ S := i.property
      have hij : S.equivFin i = j := S.equivFin.apply_symm_apply j
      rcases hadj i with he | ha
      · exact Or.inl (p.injective (by simpa only [pentagonFill, dite_eq_left hi, hij] using he))
      · exact Or.inr ((hCycle _ _).mp (by simpa only [pentagonFill, dite_eq_left hi, hij] using ha))
    apply hne
    funext i
    by_cases hi : i ∈ S
    · simp only [pentagonFill, dite_eq_left hi, heq]
    · exact (hadj i).resolve_right
        (hIso _ (pentagonFill_isolated p K hu' hi) _ (hmem S v hv' i))
  · have hcard (S : Finset (Fin m)) :
        (pentagonSlice p K I S).card = pentagonPowerSize S.card * K.card ^ (m - S.card) := by
      rw [pentagonSlice, Finset.card_map, Finset.card_product, hIcard]
      simp [Fintype.card_piFinset, Finset.card_compl]
    calc
      B.card = ∑ S ∈ L, (pentagonSlice p K I S).card :=
        Finset.card_disjiUnion L (pentagonSlice p K I) hL
      _ = _ := by
        simp_rw [hcard]
        unfold L
        rw [Finset.sum_powerset]
        simp only [Finset.card_univ, Fintype.card_fin]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc
          _ = (Finset.univ : Finset (Fin m)).card.choose j •
                (pentagonPowerSize j * K.card ^ (m - j)) :=
            Finset.sum_powersetCard j Finset.univ
              (fun n => pentagonPowerSize n * K.card ^ (m - n))
          _ = _ := by
            simp only [Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
            ac_rfl

end IsolatedPentagon

private theorem log2_mul_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2
  rw [Real.log_mul hx.ne' hy.ne', add_div]

private theorem log2_natPow (x : ℝ) (n : ℕ) :
    log2 (x ^ n) = (n : ℝ) * log2 x := by
  unfold log2
  rw [Real.log_pow, mul_div_assoc]

private theorem log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos one_lt_two).le

private theorem log2_lt_log2 {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    log2 x < log2 y :=
  div_lt_div_of_pos_right (Real.log_lt_log hx hxy) (Real.log_pos one_lt_two)

/-- A graph-power partner gives an operational lower bound on the sum capacity. -/
theorem strongPower_indep_rate_le {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (A : Finset (Fin d → Fin 2)) (hA : A.Nonempty)
    (B : Finset (Fin m → Fin d → Fin 2)) (hB : B.Nonempty)
    (hI : IsIndepSet (strongPower (collisionGraph A) m) B) :
    (log2 (A.card : ℝ) + log2 (B.card : ℝ) / (m : ℝ)) / (d : ℝ) ≤
      zeroErrorAdderMACSumCapacity := by
  have hAp : (adderBlockPower A m).Nonempty := by
    apply Finset.card_pos.mp
    rw [adderBlockPower_card]
    exact pow_pos hA.card_pos _
  have hBp : (flattenCodebook B).Nonempty := Finset.card_pos.mp (by simpa [flattenCodebook] using hB.card_pos)
  have hrate : (log2 ((adderBlockPower A m).card : ℝ) + log2 ((flattenCodebook B).card : ℝ)) /
      ((m * d : ℕ) : ℝ) ≤ zeroErrorAdderMACSumCapacity :=
    le_csSup Known.zeroErrorAdderMAC_set_bddAbove
      ⟨m * d, adderBlockPower A m, flattenCodebook B, Nat.mul_pos hm hd, hAp, hBp,
        isAdderMACCode_of_indep_strongPower A B hI, rfl⟩
  rw [adderBlockPower_card, flattenCodebook_card, Nat.cast_pow, log2_natPow, Nat.cast_mul] at hrate
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  calc
    _ = (((m : ℝ) * log2 (A.card : ℝ)) + log2 (B.card : ℝ)) / ((m : ℝ) * d) := by
      field_simp [hm']
    _ ≤ _ := hrate

private theorem pentagonPowerSize_real_lower (j : ℕ) :
    (2 / Real.sqrt 5 : ℝ) * (Real.sqrt 5) ^ j ≤ (pentagonPowerSize j : ℝ) := by
  have hs : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have htwo : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hdecomp : (Real.sqrt 5) ^ j =
      (5 : ℝ) ^ (j / 2) * (Real.sqrt 5) ^ (j % 2) := by
    calc
      _ = (Real.sqrt 5) ^ (2 * (j / 2) + j % 2) := by congr 1; omega
      _ = ((Real.sqrt 5) ^ 2) ^ (j / 2) * (Real.sqrt 5) ^ (j % 2) := by
        rw [pow_add, pow_mul]
      _ = _ := by rw [hs2]
  rw [hdecomp]
  simp only [pentagonPowerSize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  obtain h | h : j % 2 = 0 ∨ j % 2 = 1 := by omega
  · simp only [h, pow_zero, mul_one]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hs).mpr htwo)
  · rw [h, pow_one, pow_one]
    apply le_of_eq
    field_simp [hs.ne']

private theorem pentagonCount_real_lower (k m : ℕ) :
    (2 / Real.sqrt 5 : ℝ) * ((k : ℝ) + Real.sqrt 5) ^ m ≤
      ((∑ j ∈ Finset.range (m + 1), m.choose j * k ^ (m - j) * pentagonPowerSize j : ℕ) : ℝ) := by
  rw [add_comm, add_pow, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Nat.cast_mul, Nat.cast_pow]
  calc
    _ = ((m.choose j : ℝ) * (k : ℝ) ^ (m - j)) *
        ((2 / Real.sqrt 5 : ℝ) * (Real.sqrt 5) ^ j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pentagonPowerSize_real_lower j) (by positivity)

/-- The exact finite-length count and analytic lower bound in Theorem 1. -/
theorem pentagon_ud_count {d : ℕ} (A K : Finset (Fin d → Fin 2))
    (p : ZMod 5 ↪ (Fin d → Fin 2))
    (hKP : Disjoint K (Finset.univ.map p))
    (hIso : ∀ x ∈ K, ∀ y ∈ K ∪ Finset.univ.map p, ¬ (collisionGraph A).Adj x y)
    (hCycle : ∀ x y, (collisionGraph A).Adj (p x) (p y) ↔ (cycleGraph 5).Adj x y)
    (m : ℕ) :
    ∃ B : Finset (Fin (m * d) → Fin 2),
      IsAdderMACCode (m * d) (adderBlockPower A m) B ∧
      B.card = (∑ j ∈ Finset.range (m + 1),
        m.choose j * K.card ^ (m - j) * (5 ^ (j / 2) * 2 ^ (j % 2))) ∧
      (2 / Real.sqrt 5 : ℝ) * ((K.card : ℝ) + Real.sqrt 5) ^ m ≤ (B.card : ℝ) := by
  obtain ⟨B₀, hB, hc⟩ := exists_pentagon_isolated_indep (collisionGraph A) K p hKP hIso hCycle m
  let B : Finset (Fin m → Fin d → Fin 2) := B₀
  have hcard : B.card = _ := hc
  refine ⟨flattenCodebook B, isAdderMACCode_of_indep_strongPower A B hB, ?_, ?_⟩
  · exact (flattenCodebook_card B).trans hcard
  · rw [flattenCodebook_card, hcard]
    exact pentagonCount_real_lower K.card m

/-- The general asymptotic bound of Theorem 1. The embedded cycle enumerates
the induced pentagon `P`, and `hIso` isolates `K` inside `K ∪ P`. -/
theorem pentagon_sum_capacity_lower {d : ℕ} (hd : 0 < d) (A K : Finset (Fin d → Fin 2))
    (hA : A.Nonempty) (p : ZMod 5 ↪ (Fin d → Fin 2))
    (hKP : Disjoint K (Finset.univ.map p))
    (hIso : ∀ x ∈ K, ∀ y ∈ K ∪ Finset.univ.map p, ¬ (collisionGraph A).Adj x y)
    (hCycle : ∀ x y, (collisionGraph A).Adj (p x) (p y) ↔ (cycleGraph 5).Adj x y) :
    log2 ((A.card : ℝ) * ((K.card : ℝ) + Real.sqrt 5)) / (d : ℝ) ≤
      zeroErrorAdderMACSumCapacity := by
  let c : ℝ := 2 / Real.sqrt 5
  let s : ℝ := (K.card : ℝ) + Real.sqrt 5
  have hc : 0 < c := by dsimp [c]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hBound (m : ℕ) (hm : 0 < m) :
      (log2 ((A.card : ℝ) * s) + log2 c / (m : ℝ)) / (d : ℝ) ≤
        zeroErrorAdderMACSumCapacity := by
    obtain ⟨B, hB, hcard⟩ := exists_pentagon_isolated_indep (collisionGraph A) K p hKP hIso hCycle m
    have hcount : c * s ^ m ≤ B.card := hcard.symm ▸ pentagonCount_real_lower K.card m
    have hpos : 0 < c * s ^ m := mul_pos hc (pow_pos hs _)
    have hBpos : B.Nonempty := Finset.card_pos.mp (by exact_mod_cast (hpos.trans_le hcount))
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    have hlog := log2_le_log2 hpos hcount
    calc
      _ = (log2 (A.card : ℝ) + log2 (c * s ^ m) / (m : ℝ)) / (d : ℝ) := by
        rw [log2_mul_pos hAc hs, log2_mul_pos hc (pow_pos hs _), log2_natPow]
        field_simp [hm'.ne']
        ring
      _ ≤ (log2 (A.card : ℝ) + log2 (B.card : ℝ) / (m : ℝ)) / (d : ℝ) :=
        div_le_div_of_nonneg_right (add_le_add le_rfl (div_le_div_of_nonneg_right hlog hm'.le)) hd'.le
      _ ≤ _ := strongPower_indep_rate_le hd hm A hA B hBpos hB
  have hinv : Tendsto (fun m : ℕ => log2 c / (m : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (log2 c)
  have hlim := ((tendsto_const_nhds (x := log2 ((A.card : ℝ) * s))).add hinv).div_const (d : ℝ)
  simp only [add_zero] at hlim
  exact le_of_tendsto hlim (eventually_atTop.2 ⟨1, fun m hm => hBound m hm⟩)

/-- The Shannon-capacity obstruction in Corollary 1. -/
theorem rate_lt_capacity_of_collision_shannon {d : ℕ} (hd : 0 < d)
    {A B : Finset (Fin d → Fin 2)} (hA : A.Nonempty) (hB : B.Nonempty)
    (_hUD : IsAdderMACCode d A B) (h : (B.card : ℝ) < shannonCapacity (collisionGraph A)) :
    (log2 (A.card : ℝ) + log2 (B.card : ℝ)) / (d : ℝ) < zeroErrorAdderMACSumCapacity := by
  have hex : ∃ m : ℕ, 0 < m ∧
      (B.card : ℝ) < (indepNumber (strongPower (collisionGraph A) m) : ℝ) ^ (1 / (m : ℝ)) := by
    by_contra! hn
    exact h.not_ge (Known.shannonCapacity_le_iff _ |>.mpr hn)
  obtain ⟨m, hm, hmB⟩ := hex
  obtain ⟨B', hI, hcard⟩ := Known.exists_indepSet_card_eq_indepNumber (strongPower (collisionGraph A) m)
  rw [← hcard] at hmB
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hBp : B'.Nonempty := by
    by_contra hnot
    rw [Finset.not_nonempty_iff_eq_empty.mp hnot, Finset.card_empty, Nat.cast_zero,
      Real.zero_rpow (one_div_ne_zero hm'.ne')] at hmB
    linarith
  have hlog := log2_lt_log2 hBc hmB
  have hBpc : (0 : ℝ) < B'.card := by exact_mod_cast hBp.card_pos
  have hstep : log2 ((B'.card : ℝ) ^ (1 / (m : ℝ))) = log2 (B'.card : ℝ) / (m : ℝ) := by
    unfold log2
    rw [Real.log_rpow hBpc]
    ring
  rw [hstep] at hlog
  exact (div_lt_div_of_pos_right (add_lt_add_of_le_of_lt le_rfl hlog) hd').trans_le
    (strongPower_indep_rate_le hd hm A hA B' hBp hI)

/-- The pentagon-plus-isolated criterion for nonattainment in Corollary 1. -/
theorem rate_lt_capacity_of_isolated_pentagon {d : ℕ} (hd : 0 < d)
    {A B K : Finset (Fin d → Fin 2)} (hA : A.Nonempty) (hB : B.Nonempty)
    (_hUD : IsAdderMACCode d A B) (p : ZMod 5 ↪ (Fin d → Fin 2))
    (hKP : Disjoint K (Finset.univ.map p))
    (hIso : ∀ x ∈ K, ∀ y ∈ K ∪ Finset.univ.map p, ¬ (collisionGraph A).Adj x y)
    (hCycle : ∀ x y, (collisionGraph A).Adj (p x) (p y) ↔ (cycleGraph 5).Adj x y)
    (h : (B.card : ℝ) < (K.card : ℝ) + Real.sqrt 5) :
    (log2 (A.card : ℝ) + log2 (B.card : ℝ)) / (d : ℝ) < zeroErrorAdderMACSumCapacity := by
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hp := pentagon_sum_capacity_lower hd A K hA p hKP hIso hCycle
  rw [log2_mul_pos hAc (hBc.trans h)] at hp
  exact (div_lt_div_of_pos_right (add_lt_add_of_le_of_lt le_rfl (log2_lt_log2 hBc h)) hd').trans_le hp

end InfoTheory.PaperProofs.ZeroErrorMacAdder
