import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Constants

/-!
# Fibre classes of a pair of active coordinates

For a closed support `S` and two distinct active coordinates `i, j`, the fibre of `{i,j}` at `x` is
the set of patterns `ab` with `upd2 x i j a b ∈ S`; it is an up-set (upward closure). We compute the
masses needed in Lemma 1:

* testing one member of a marked pair (`pair_member_masses`);
* testing a singleton (`single_masses`);
* testing two coordinates outside marked pairs (`two_masses`).
-/

namespace InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting

open Finset

variable {n : ℕ}

lemma negS_singleton (S : Finset (Word n)) (i : Fin n) :
    negS S {i} = S.filter fun x => x i = false := by
  unfold negS; congr 1; ext x; simp

lemma posS_singleton (S : Finset (Word n)) (i : Fin n) :
    posS S {i} = S.filter fun x => x i = true := by
  unfold posS; congr 1; ext x; simp

lemma negS_pair (S : Finset (Word n)) (i j : Fin n) :
    negS S {i, j} = S.filter fun x => x i = false ∧ x j = false := by
  unfold negS; congr 1; ext x; simp

lemma posS_pair (S : Finset (Word n)) (i j : Fin n) :
    posS S {i, j} = S.filter fun x => x i = true ∨ x j = true := by
  unfold posS; congr 1; ext x; simp

/-- Mass of a filter split by a second predicate. -/
lemma W_filter_split (p : ℝ) (S : Finset (Word n)) (P Q : Word n → Prop) [DecidablePred P]
    [DecidablePred Q] :
    W p (S.filter P) = W p (S.filter fun x => P x ∧ Q x) + W p (S.filter fun x => P x ∧ ¬ Q x) := by
  rw [← W_filter_add p (S.filter P) Q, filter_filter, filter_filter]

lemma W_congr_filter (p : ℝ) (S : Finset (Word n)) {P Q : Word n → Prop} [DecidablePred P]
    [DecidablePred Q] (h : ∀ x ∈ S, P x ↔ Q x) : W p (S.filter P) = W p (S.filter Q) := by
  congr 1; exact Finset.filter_congr h

section single
variable {p : ℝ} {S : Finset (Word n)} {i : Fin n}

/-- Testing a marked singleton: `y = q (1 - e)`. -/
lemma single_masses (hp0 : 0 < p) (hp1 : p < 1) (hS : Closed S) (hi : i ∈ act S) :
    W p (negS S {i}) = (1 - p) * (W p S - eS p S i) := by
  rw [negS_singleton]
  have hF : W p S - eS p S i = W p (S.filter (fullS S i)) := by
    have := W_filter_add p S (fullS S i); unfold eS; linarith
  rw [hF]
  -- negative words have full fibres
  have h0 : W p (S.filter fun x => x i = false)
      = W p (S.filter fun x => fullS S i x ∧ x i = false) := by
    refine W_congr_filter p S fun x hx => ⟨fun h => ⟨⟨?_, hS x hx i hi⟩, h⟩, fun h => h.2⟩
    rw [← h, Function.update_eq_self]; exact hx
  have hr := W_flip_ratio p S i (fullS S i) (fullS_indep S i) false true
    (fun x _ h => h.2) (fun x _ h => h.1)
  have hsplit := W_filter_split p S (fullS S i) (fun x => x i = false)
  have e1 : W p (S.filter fun x => fullS S i x ∧ ¬ x i = false)
      = W p (S.filter fun x => fullS S i x ∧ x i = true) :=
    W_congr_filter p S fun x _ => by simp
  rw [h0]; rw [e1] at hsplit
  simp only [bf] at hr; simp at hr
  rw [hsplit]; nlinarith

end single

section pair
variable {p : ℝ} {S : Finset (Word n)} {i j : Fin n}

/-- The four fibre-class predicates of a pair (by membership of the patterns `01` and `10`). -/
def m01 (S : Finset (Word n)) (i j : Fin n) (x : Word n) : Prop := upd2 x i j false true ∈ S
def m10 (S : Finset (Word n)) (i j : Fin n) (x : Word n) : Prop := upd2 x i j true false ∈ S
def m11 (S : Finset (Word n)) (i j : Fin n) (x : Word n) : Prop := upd2 x i j true true ∈ S
def m00 (S : Finset (Word n)) (i j : Fin n) (x : Word n) : Prop := upd2 x i j false false ∈ S

instance : DecidablePred (m01 S i j) := fun _ => by unfold m01; infer_instance
instance : DecidablePred (m10 S i j) := fun _ => by unfold m10; infer_instance
instance : DecidablePred (m11 S i j) := fun _ => by unfold m11; infer_instance
instance : DecidablePred (m00 S i j) := fun _ => by unfold m00; infer_instance

lemma m_indep (hij : i ≠ j) (a b : Bool) :
    IndepOf2 (fun x => upd2 x i j a b ∈ S) i j := by
  intro x a' b'; simp [upd2_upd2 hij]

/-- Upward closure inside the fibre. -/
lemma raise_i (hS : Closed S) (hij : i ≠ j) (hi : i ∈ act S) {x : Word n} (b : Bool)
    (h : upd2 x i j false b ∈ S) : upd2 x i j true b ∈ S := by
  have := hS _ h i hi
  have e : Function.update (upd2 x i j false b) i true = upd2 x i j true b := by
    rw [upd2_swap hij, upd2_swap hij]; simp [upd2]
  rwa [e] at this

lemma raise_j (hS : Closed S) (hij : i ≠ j) (hj : j ∈ act S) {x : Word n} (a : Bool)
    (h : upd2 x i j a false ∈ S) : upd2 x i j a true ∈ S := by
  have := hS _ h j hj
  have e : Function.update (upd2 x i j a false) j true = upd2 x i j a true := by simp [upd2]
  rwa [e] at this

lemma pat_mem (hij : i ≠ j) {x : Word n} (hx : x ∈ S) {a b : Bool} (ha : x i = a) (hb : x j = b) :
    upd2 x i j a b ∈ S := by
  rw [← ha, ← hb, upd2_self hij]; exact hx

/-- Pattern decomposition of a filtered mass. -/
lemma W_four (p : ℝ) (S : Finset (Word n)) (P : Word n → Prop) [DecidablePred P] (i j : Fin n) :
    W p (S.filter P) = W p (S.filter fun x => P x ∧ x i = false ∧ x j = false)
      + W p (S.filter fun x => P x ∧ x i = false ∧ x j = true)
      + W p (S.filter fun x => P x ∧ x i = true ∧ x j = false)
      + W p (S.filter fun x => P x ∧ x i = true ∧ x j = true) := by
  rw [W_filter_split p S P (fun x => x i = false),
    W_filter_split p S (fun x => P x ∧ x i = false) (fun x => x j = false),
    W_filter_split p S (fun x => P x ∧ ¬ x i = false) (fun x => x j = false)]
  rw [W_congr_filter p S (P := fun x => (P x ∧ x i = false) ∧ x j = false)
      (Q := fun x => P x ∧ x i = false ∧ x j = false) (fun x _ => by simp [and_assoc]),
    W_congr_filter p S (P := fun x => (P x ∧ x i = false) ∧ ¬ x j = false)
      (Q := fun x => P x ∧ x i = false ∧ x j = true) (fun x _ => by simp [and_assoc]),
    W_congr_filter p S (P := fun x => (P x ∧ ¬ x i = false) ∧ x j = false)
      (Q := fun x => P x ∧ x i = true ∧ x j = false) (fun x _ => by simp [and_assoc]),
    W_congr_filter p S (P := fun x => (P x ∧ ¬ x i = false) ∧ ¬ x j = false)
      (Q := fun x => P x ∧ x i = true ∧ x j = true) (fun x _ => by simp [and_assoc])]
  ring

/-- Masses for testing member `i` of a marked positive pair `{i,j}`:
with `α, β, γ` the masses of the classes `{10,11}`, `{01,11}`, `{11}` and `F` the full class,
`y W = u F + q β`, `e = α + β + γ`, and the partner's new penalty mass is `p β + γ`. -/
lemma pair_member_masses (hp0 : 0 < p) (hp1 : p < 1) (hS : Closed S) (hij : i ≠ j)
    (hi : i ∈ act S) (hj : j ∈ act S) (hpos : ∀ x ∈ S, x i = true ∨ x j = true) :
    ∃ F α β γ : ℝ, 0 ≤ F ∧ 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧
      W p S = F + α + β + γ ∧
      W p (negS S {i}) = uu p * F + (1 - p) * β ∧
      eP p S i j = α + β + γ ∧
      eS p (posS S {i}) j = p * β + γ := by
  have hq : 0 < 1 - p := by linarith
  have h0 := fun x => W_nonneg (n := n) hp0.le hp1.le x
  set F := W p (S.filter fun x => m01 S i j x ∧ m10 S i j x)
  set α := W p (S.filter fun x => ¬ m01 S i j x ∧ m10 S i j x)
  set β := W p (S.filter fun x => m01 S i j x ∧ ¬ m10 S i j x)
  set γ := W p (S.filter fun x => ¬ m01 S i j x ∧ ¬ m10 S i j x)
  -- no `00` pattern
  have no00 : ∀ (P : Word n → Prop) [DecidablePred P],
      W p (S.filter fun x => P x ∧ x i = false ∧ x j = false) = 0 := by
    intro P _
    rw [show (S.filter fun x => P x ∧ x i = false ∧ x j = false) = ∅ from ?_, W_empty]
    ext x; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hx _ hi0 hj0
    rcases hpos x hx with h | h <;> simp_all
  have hW : W p S = F + α + β + γ := by
    have h1 := W_filter_add p S (m01 S i j)
    have h2 := W_filter_split p S (m01 S i j) (m10 S i j)
    have h3 := W_filter_split p S (fun x => ¬ m01 S i j x) (m10 S i j)
    simp only [F, α, β, γ]; linarith
  -- full class
  have hFi : ∀ x ∈ S, (m01 S i j x ∧ m10 S i j x) → upd2 x i j true true ∈ S :=
    fun x _ h => raise_i hS hij hi true h.1
  have hΦF : IndepOf2 (fun x => m01 S i j x ∧ m10 S i j x) i j := by
    intro x a b; simp only [m01, m10, upd2_upd2 hij]
  have rF1 := W_patch_ratio p hij S (fun x => m01 S i j x ∧ m10 S i j x) hΦF false true true true
    (fun x hx h => hFi x hx h) (fun x _ h => h.1)
  have rF2 := W_patch_ratio p hij S (fun x => m01 S i j x ∧ m10 S i j x) hΦF false true true false
    (fun x _ h => h.2) (fun x _ h => h.1)
  have hF4 := W_four p S (fun x => m01 S i j x ∧ m10 S i j x) i j
  rw [no00] at hF4
  -- class β = {01, 11}
  have hΦβ : IndepOf2 (fun x => m01 S i j x ∧ ¬ m10 S i j x) i j := by
    intro x a b; simp only [m01, m10, upd2_upd2 hij]
  have rβ := W_patch_ratio p hij S (fun x => m01 S i j x ∧ ¬ m10 S i j x) hΦβ false true true true
    (fun x _ h => raise_i hS hij hi true h.1) (fun x _ h => h.1)
  have hβ4 := W_four p S (fun x => m01 S i j x ∧ ¬ m10 S i j x) i j
  rw [no00] at hβ4
  have hβ10 : W p (S.filter fun x => (m01 S i j x ∧ ¬ m10 S i j x) ∧ x i = true ∧ x j = false) = 0 := by
    rw [show (S.filter fun x => (m01 S i j x ∧ ¬ m10 S i j x) ∧ x i = true ∧ x j = false) = ∅ from ?_,
      W_empty]
    ext x; simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hx hm hxi hxj; exact hm.2 (pat_mem hij hx hxi hxj)
  rw [hβ10] at hβ4
  simp only [bf, if_true, if_false, Bool.false_eq_true] at rF1 rF2 rβ
  refine ⟨F, α, β, γ, h0 _, h0 _, h0 _, h0 _, hW, ?_, ?_, ?_⟩
  · -- negative mass
    rw [negS_singleton]
    have e0 : W p (S.filter fun x => x i = false)
        = W p (S.filter fun x => (m01 S i j x ∧ m10 S i j x) ∧ x i = false ∧ x j = true)
          + W p (S.filter fun x => (m01 S i j x ∧ ¬ m10 S i j x) ∧ x i = false ∧ x j = true) := by
      rw [← W_union]
      · congr 1; ext x
        simp only [mem_filter, mem_union]
        constructor
        · rintro ⟨hx, hxi⟩
          have hxj : x j = true := by rcases hpos x hx with h | h <;> simp_all
          have h01 : m01 S i j x := pat_mem hij hx hxi hxj
          by_cases h10 : m10 S i j x
          · exact Or.inl ⟨hx, ⟨h01, h10⟩, hxi, hxj⟩
          · exact Or.inr ⟨hx, ⟨h01, h10⟩, hxi, hxj⟩
        · rintro (⟨hx, _, hxi, _⟩ | ⟨hx, _, hxi, _⟩) <;> exact ⟨hx, hxi⟩
      · rw [Finset.disjoint_left]; intro x h1 h2
        exact (mem_filter.1 h2).2.1.2 (mem_filter.1 h1).2.1.2
    set a01 := W p (S.filter fun x => (m01 S i j x ∧ m10 S i j x) ∧ x i = false ∧ x j = true)
    set a10 := W p (S.filter fun x => (m01 S i j x ∧ m10 S i j x) ∧ x i = true ∧ x j = false)
    set a11 := W p (S.filter fun x => (m01 S i j x ∧ m10 S i j x) ∧ x i = true ∧ x j = true)
    set b01 := W p (S.filter fun x => (m01 S i j x ∧ ¬ m10 S i j x) ∧ x i = false ∧ x j = true)
    set b11 := W p (S.filter fun x => (m01 S i j x ∧ ¬ m10 S i j x) ∧ x i = true ∧ x j = true)
    have r1 : a01 * p = a11 * (1 - p) := by
      have := rF1; field_simp at this ⊢; nlinarith [this]
    have r2 : a01 = a10 := by
      have h := rF2
      have hpq : 0 < p * (1 - p) := mul_pos hp0 hq
      nlinarith [h]
    have r3 : b01 * p = b11 * (1 - p) := by
      have := rβ; field_simp at this ⊢; nlinarith [this]
    have hF' : F = a01 + a10 + a11 := by simp only [F]; linarith [hF4]
    have hβ' : β = b01 + b11 := by simp only [β]; linarith [hβ4]
    have hu : uu p * F = a01 := by
      unfold uu
      rw [div_mul_eq_mul_div, div_eq_iff (by linarith)]
      rw [hF']; linear_combination (1 - p) * r2.symm - r1
    have hb : (1 - p) * β = b01 := by rw [hβ']; linear_combination -r3
    rw [e0, hu, hb]
  · -- penalty of the pair
    unfold eP
    have e1 : W p (S.filter fun x => ¬ fullP S i j x)
        = W p (S.filter fun x => ¬ (m01 S i j x ∧ m10 S i j x)) := by
      refine W_congr_filter p S fun x _ => ?_
      simp only [fullP, m01, m10]
      constructor
      · intro h h'; exact h ⟨h'.1, h'.2, raise_i hS hij hi true h'.1⟩
      · intro h h'; exact h ⟨h'.1, h'.2.1⟩
    rw [e1, W_filter_split p S (fun x => ¬ (m01 S i j x ∧ m10 S i j x)) (m01 S i j)]
    rw [W_congr_filter p S (P := fun x => ¬ (m01 S i j x ∧ m10 S i j x) ∧ m01 S i j x)
        (Q := fun x => m01 S i j x ∧ ¬ m10 S i j x) (fun x _ => by tauto),
      W_filter_split p S (fun x => ¬ (m01 S i j x ∧ m10 S i j x) ∧ ¬ m01 S i j x) (m10 S i j)]
    rw [W_congr_filter p S (P := fun x => (¬ (m01 S i j x ∧ m10 S i j x) ∧ ¬ m01 S i j x) ∧ m10 S i j x)
        (Q := fun x => ¬ m01 S i j x ∧ m10 S i j x) (fun x _ => by tauto),
      W_congr_filter p S (P := fun x => (¬ (m01 S i j x ∧ m10 S i j x) ∧ ¬ m01 S i j x) ∧ ¬ m10 S i j x)
        (Q := fun x => ¬ m01 S i j x ∧ ¬ m10 S i j x) (fun x _ => by tauto)]
    ring
  · -- partner's penalty after a positive answer
    unfold eS
    rw [posS_singleton]
    have e1 : (S.filter fun x => x i = true).filter (fun x => ¬ fullS (S.filter fun x => x i = true) j x)
        = S.filter fun x => x i = true ∧ ¬ m10 S i j x := by
      ext x
      rw [mem_filter, mem_filter, mem_filter]
      unfold fullS m10
      have eF : ∀ b, x i = true → Function.update x j b = upd2 x i j true b := by
        intro b hxi; rw [← hxi]; unfold upd2; rw [Function.update_eq_self]
      constructor
      · rintro ⟨⟨hx, hxi⟩, hf⟩
        refine ⟨hx, hxi, fun h10 => hf ⟨mem_filter.2 ⟨?_, ?_⟩, mem_filter.2 ⟨?_, ?_⟩⟩⟩
        · rw [eF false hxi]; exact h10
        · rw [Function.update_of_ne hij]; exact hxi
        · rw [eF true hxi]; exact raise_j hS hij hj true h10
        · rw [Function.update_of_ne hij]; exact hxi
      · rintro ⟨hx, hxi, h10⟩
        refine ⟨⟨hx, hxi⟩, fun hf => h10 ?_⟩
        rw [← eF false hxi]; exact (mem_filter.1 hf.1).1
    rw [e1]
    rw [W_filter_split p S (fun x => x i = true ∧ ¬ m10 S i j x) (m01 S i j)]
    have e2 : W p (S.filter fun x => (x i = true ∧ ¬ m10 S i j x) ∧ m01 S i j x)
        = W p (S.filter fun x => (m01 S i j x ∧ ¬ m10 S i j x) ∧ x i = true ∧ x j = true) := by
      refine W_congr_filter p S fun x hx => ?_
      constructor
      · rintro ⟨⟨hxi, h10⟩, h01⟩
        refine ⟨⟨h01, h10⟩, hxi, ?_⟩
        by_contra hxj; simp only [Bool.not_eq_true] at hxj
        exact h10 (pat_mem hij hx hxi hxj)
      · rintro ⟨⟨h01, h10⟩, hxi, _⟩; exact ⟨⟨hxi, h10⟩, h01⟩
    have e3 : W p (S.filter fun x => (x i = true ∧ ¬ m10 S i j x) ∧ ¬ m01 S i j x) = γ := by
      refine W_congr_filter p S fun x hx => ?_
      constructor
      · rintro ⟨⟨_, h10⟩, h01⟩; exact ⟨h01, h10⟩
      · rintro ⟨h01, h10⟩
        refine ⟨⟨?_, h10⟩, h01⟩
        by_contra hxi; simp only [Bool.not_eq_true] at hxi
        rcases hpos x hx with h | h
        · simp_all
        · exact h01 (pat_mem hij hx hxi h)
    rw [e2, e3]
    have r3 : W p (S.filter fun x => (m01 S i j x ∧ ¬ m10 S i j x) ∧ x i = false ∧ x j = true) * p
        = W p (S.filter fun x => (m01 S i j x ∧ ¬ m10 S i j x) ∧ x i = true ∧ x j = true) * (1 - p) := by
      have := rβ; field_simp at this ⊢; nlinarith [this]
    simp only [β]
    linear_combination -p * hβ4 - r3

end pair

end InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting
