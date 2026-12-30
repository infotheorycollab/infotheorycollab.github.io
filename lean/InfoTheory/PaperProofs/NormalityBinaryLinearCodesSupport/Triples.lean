import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.Distance2
import InfoTheory.PaperProofs.NormalityBinaryLinearCodesSupport.ClassCount

/-!
# Proposition 2, part 1: the triple structure at `R = 4`

At `R = 4` the leaders of Theorem 4(b) are `m` disjoint triples partitioning `[n] \ {i}`.
We index them by `Fin m`, order each triple by `Fin 3`, and record the facts used later.
-/

namespace InfoTheory.PaperProofs.NormalityBinaryLinearCodes

open InfoTheory InfoTheory.Problems.NormalityBinaryLinearCodes
open InfoTheory.Known.Certificates.NormalityBinaryLinearCodes
open InfoTheory.PaperProofs.NormalityConstantBlock InfoTheory.PaperProofs.NormalityHalfFlip

variable {n : ℕ}

/-- Triple data for an unacceptable coordinate `i` at `R = 4`. -/
structure TripleData (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (i : Fin n) where
  m : ℕ
  ldr : Fin m → Fin n → ZMod 2
  q : Fin m → Fin 3 → Fin n
  ldr_val : ∀ r s j, ldr r (q s j) = if r = s then 1 else 0
  ldr_i : ∀ r, ldr r i = 0
  q_inj : ∀ r j s l, q r j = q s l → r = s ∧ j = l
  q_ne : ∀ r j, q r j ≠ i
  cover : ∀ k, k ≠ i → ∃ r j, q r j = k
  even_mem : ∀ F : Finset (Fin m), Even F.card → (∑ r ∈ F, ldr r) ∈ C
  far : ∀ r, ∀ c ∈ C, c i = 1 → 6 ≤ hammingDistVec (ind {i} + ldr r) c
  card_eq : 3 * m + 1 = n
  four_le : 4 ≤ m

theorem exists_tripleData (C : Submodule (ZMod 2) (Fin n → ZMod 2)) (hC : FullSupport C)
    (hR : coveringRadius C = 4) (hd : ∀ c ∈ C, c ≠ 0 → 2 * coveringRadius C ≤ weight c + 2)
    (hno : ∀ c ∈ C, weight c + 1 ≠ 2 * coveringRadius C) (i : Fin n) (hi : ¬ Acceptable C i) :
    Nonempty (TripleData C i) := by
  classical
  obtain ⟨D⟩ := exists_leaderData C hC hd hno i hi
  let ldr : Fin D.E.card → Fin n → ZMod 2 := fun r => (D.E.equivFin.symm r : Fin n → ZMod 2)
  have ldr_mem : ∀ r, ldr r ∈ D.E := fun r => (D.E.equivFin.symm r).2
  have ldr_inj : Function.Injective ldr := fun r s h =>
    D.E.equivFin.symm.injective (Subtype.ext h)
  have hcard : ∀ r, (supp (ldr r)).card = 3 := by
    intro r; rw [card_supp]; have := D.weight_eq _ (ldr_mem r); omega
  let qe : ∀ r, Fin 3 ≃ (supp (ldr r)) := fun r => (Finset.equivFinOfCardEq (hcard r)).symm
  let q : Fin D.E.card → Fin 3 → Fin n := fun r j => (qe r j : Fin n)
  have hq_mem : ∀ r j, ldr r (q r j) ≠ 0 := fun r j => mem_supp.1 (qe r j).2
  have hldr_val : ∀ r s j, ldr r (q s j) = if r = s then 1 else 0 := by
    intro r s j
    split_ifs with h
    · subst h; exact zmod2_eq_one_of_ne_zero (hq_mem r j)
    · by_contra hne
      exact h (ldr_inj (D.disj_pt (ldr_mem r) (ldr_mem s) hne (hq_mem s j)))
  have hldr_i : ∀ r, ldr r i = 0 := fun r => D.at_i _ (ldr_mem r)
  refine ⟨{
    m := D.E.card
    ldr := ldr
    q := q
    ldr_val := hldr_val
    ldr_i := hldr_i
    q_inj := ?_
    q_ne := ?_
    cover := ?_
    even_mem := ?_
    far := ?_
    card_eq := ?_
    four_le := D.four_le hC (by omega) hd }⟩
  · intro r j s l h
    have h1 := hldr_val r s l
    rw [← h, hldr_val r r j, if_pos rfl] at h1
    have hrs : r = s := by
      by_contra hne; rw [if_neg hne] at h1; exact one_ne_zero h1
    subst hrs
    exact ⟨rfl, (qe r).injective (Subtype.ext h)⟩
  · intro r j h
    have := hq_mem r j
    rw [h, hldr_i] at this
    exact this rfl
  · intro k hk
    obtain ⟨e, he, hek⟩ := D.cover k hk
    set r := D.E.equivFin ⟨e, he⟩
    have hr : ldr r = e := by simp [ldr, r]
    have hk' : k ∈ supp (ldr r) := by rw [mem_supp, hr]; exact hek
    refine ⟨r, (qe r).symm ⟨k, hk'⟩, ?_⟩
    simp [q]
  · intro F hF
    have := D.sum_mem (F.map ⟨ldr, ldr_inj⟩) (by
      intro e he
      obtain ⟨r, -, rfl⟩ := Finset.mem_map.1 he
      exact ldr_mem r)
    rw [Finset.card_map, if_pos hF, add_zero, Finset.sum_map] at this
    exact this
  · intro r c hc hci
    have := D.far _ (ldr_mem r) c hc hci
    omega
  · have := D.card_mul
    rw [hR] at this
    have : 1 ≤ n := Fin.pos i
    omega

namespace TripleData

variable {C : Submodule (ZMod 2) (Fin n → ZMod 2)} {i : Fin n} (T : TripleData C i)

/-- Sum of the leaders indexed by `F`. -/
noncomputable def S (F : Finset (Fin T.m)) : Fin n → ZMod 2 := ∑ r ∈ F, T.ldr r

theorem S_q (F : Finset (Fin T.m)) (s : Fin T.m) (j : Fin 3) :
    T.S F (T.q s j) = if s ∈ F then 1 else 0 := by
  classical
  unfold S
  rw [Finset.sum_apply]
  simp_rw [T.ldr_val]
  rw [Finset.sum_ite_eq']

theorem S_i (F : Finset (Fin T.m)) : T.S F i = 0 := by
  unfold S
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun r _ => T.ldr_i r

/-- The coordinate map `Option (Fin m × Fin 3) → Fin n`. -/
def Q : Option (Fin T.m × Fin 3) → Fin n
  | none => i
  | some p => T.q p.1 p.2

theorem Q_bij : Function.Bijective T.Q := by
  constructor
  · intro a b h
    match a, b with
    | none, none => rfl
    | none, some p => exact absurd h.symm (T.q_ne p.1 p.2)
    | some p, none => exact absurd h (T.q_ne p.1 p.2)
    | some p, some p' =>
      obtain ⟨h1, h2⟩ := T.q_inj p.1 p.2 p'.1 p'.2 h
      rw [Prod.ext h1 h2]
  · intro k
    by_cases hk : k = i
    · exact ⟨none, hk.symm⟩
    · obtain ⟨r, j, h⟩ := T.cover k hk
      exact ⟨some (r, j), h⟩

noncomputable def Qe : Option (Fin T.m × Fin 3) ≃ Fin n := Equiv.ofBijective T.Q T.Q_bij

theorem sum_split (f : Fin n → ℕ) :
    ∑ k, f k = f i + ∑ r, ∑ j, f (T.q r j) := by
  rw [← Equiv.sum_comp T.Qe f, Fintype.sum_option, Fintype.sum_prod_type]
  rfl

theorem weight_split (z : Fin n → ZMod 2) :
    weight z = nz (z i) + ∑ r, ∑ j, nz (z (T.q r j)) := by
  rw [weight_eq_sum, T.sum_split]

/-- The class of `x` on triple `r`: `x` modulo constants, in `𝔽₂²`. -/
def cls (x : Fin n → ZMod 2) : Fin T.m → Cls :=
  fun r => (x (T.q r 0) + x (T.q r 1), x (T.q r 0) + x (T.q r 2))

theorem cls_add (x y : Fin n → ZMod 2) : T.cls (x + y) = T.cls x + T.cls y := by
  funext r
  simp only [cls, Pi.add_apply, Prod.mk_add_mk]
  congr 1 <;> abel

theorem cls_add_eq_zero (a b : Cls) : a + b = 0 ↔ a = b := by revert a b; decide

theorem cls_ind_i : T.cls (ind {i}) = 0 := by
  funext r
  simp [cls, ind, T.q_ne]

theorem cls_S (F : Finset (Fin T.m)) : T.cls (T.S F) = 0 := by
  funext r
  simp only [cls, T.S_q, Pi.zero_apply]
  split_ifs <;> decide

theorem cls_ldr (r : Fin T.m) : T.cls (T.ldr r) = 0 := by
  have : T.ldr r = T.S {r} := by simp [S]
  rw [this, cls_S]

/-- Number of nonconstant triples. -/
def h (x : Fin n → ZMod 2) : ℕ := hammingDistVec (T.cls x) 0

theorem hamming_add_zero {m : ℕ} (u v : Fin m → Cls) :
    hammingDistVec (u + v) 0 = hammingDistVec u v := by
  unfold hammingDistVec
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply, Pi.zero_apply, ne_eq]
  rw [cls_add_eq_zero]

theorem hamming_le_length {m : ℕ} (u v : Fin m → Cls) : hammingDistVec u v ≤ m := by
  unfold hammingDistVec
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem hamming_le_pred {m : ℕ} (u : Fin m → Cls) (r : Fin m) (hr : u r = 0) :
    hammingDistVec u 0 ≤ m - 1 := by
  unfold hammingDistVec
  have : (Finset.univ.filter fun s => u s ≠ (0 : Fin m → Cls) s) ⊆ Finset.univ.erase r := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.zero_apply] at hs
    exact Finset.mem_erase.2 ⟨fun h => hs (h ▸ hr), Finset.mem_univ _⟩
  refine (Finset.card_le_card this).trans ?_
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

theorem tri_lb (a b c : ZMod 2) (h : ((a + b, a + c) : Cls) ≠ 0) : 1 ≤ nz a + nz b + nz c := by
  revert a b c; decide

theorem h_le_weight (z : Fin n → ZMod 2) : nz (z i) + T.h z ≤ weight z := by
  classical
  rw [T.weight_split, h, hammingDistVec, Finset.card_filter]
  refine Nat.add_le_add_left (Finset.sum_le_sum fun r _ => ?_) _
  split_ifs with hr
  · rw [Fin.sum_univ_three]
    exact tri_lb _ _ _ hr
  · exact Nat.zero_le _

theorem nz_add (a b : ZMod 2) : nz (a + b) = if a = b then 0 else 1 := by
  revert a b; decide

/-- **Lower bound.**  `d(x, y) ≥ [x_i ≠ y_i] + #{triples where the classes differ}`. -/
theorem dist_ge (x y : Fin n → ZMod 2) :
    (if x i = y i then 0 else 1) + hammingDistVec (T.cls x) (T.cls y) ≤ hammingDistVec x y := by
  have := T.h_le_weight (x + y)
  rw [h, T.cls_add, hamming_add_zero, Pi.add_apply, nz_add] at this
  rw [dist_eq_weight]; exact this

theorem weight_S (F : Finset (Fin T.m)) : weight (T.S F) = 3 * F.card := by
  classical
  rw [T.weight_split, T.S_i]
  simp_rw [T.S_q]
  have e : ∀ r : Fin T.m, ∑ j : Fin 3, nz (if r ∈ F then (1 : ZMod 2) else 0) =
      if r ∈ F then 3 else 0 := by
    intro r; rw [Fin.sum_univ_three]; split_ifs <;> rfl
  simp only [e]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
  have : nz (0 : ZMod 2) = 0 := by simp [nz]
  rw [this, zero_add]

end TripleData

end InfoTheory.PaperProofs.NormalityBinaryLinearCodes
