import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Defs
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.Gibbs
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.K23Cert
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.KTwoM
import InfoTheory.PaperProofs.HeraldedNetworkCodingSupport.BetheCausal
import Mathlib.Order.PiLex
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Nondeterministic codes and linear nondeterministic codes
(Proposition 4 and Corollary 1)

1. **Proposition 4(1):** Bijection between unambiguous nondeterministic codes and 0/1 heralded
   restrictions with `r = 1`; constant ambiguity `N₀ ≥ 1` gives a heralded restriction with `r = 1`.
2. **Proposition 4(2):** Regardless of ambiguity, lexicographic transcript selection yields
   `13 log q ≤ 11 log D` on `E₀₁ ⊗ K₃` and `(3m - 2) log q ≤ 2m log D` on `Q_m` (`m ≥ 3`).
3. **Corollary 1:** Linear nondeterministic codes (affine subspace acceptance relations over a
   finite field) have constant ambiguity and yield coset restrictions, hence cannot beat routing
   on `E₀₁ ⊗ K₃`, `Q_m`, `H_m`, or `C_3`.
-/

open scoped BigOperators Classical
open Finset InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HeraldedNetworkCoding.Nondet

open InfoTheory.PaperProofs.HeraldedNetworkCoding
open InfoTheory.PaperProofs.HeraldedNetworkCoding.Gibbs
open InfoTheory.PaperProofs.HeraldedNetworkCoding.BetheCausal

/-- A nondeterministic network code on `N` with message alphabet `Fin q` and wire alphabet `Fin D`. -/
structure NondetCode (N : Net) (q D : ℕ) where
  A : ∀ v : Fin N.nv, N.Out q v → (N.Inc v → Fin D) → Prop
  correct : ∀ μ : Fin N.a → Fin q, ∃ t : Fin N.b → Fin D, ∀ v, A v (N.restrictMsg μ v) (N.localIn t v)
  sound : ∀ (x : ∀ v, N.Out q v) (t : Fin N.b → Fin D),
    (∀ v, A v (x v) (N.localIn t v)) → N.Consistent q x

/-- Number of wire configurations accepted by all vertices for message tuple `μ`. -/
noncomputable def NondetCode.acceptCount {N : Net} {q D : ℕ} (C : NondetCode N q D)
    (μ : Fin N.a → Fin q) : ℕ :=
  (univ.filter fun t : Fin N.b → Fin D => ∀ v, C.A v (N.restrictMsg μ v) (N.localIn t v)).card

/-- A nondeterministic code is unambiguous if every message tuple has a unique accepting transcript. -/
def NondetCode.Unambiguous {N : Net} {q D : ℕ} (C : NondetCode N q D) : Prop :=
  ∀ μ, C.acceptCount μ = 1

/-- A nondeterministic code has constant ambiguity `N₀` if every message tuple has `N₀` accepting transcripts. -/
def NondetCode.ConstAmbiguity {N : Net} {q D : ℕ} (C : NondetCode N q D) (N₀ : ℕ) : Prop :=
  ∀ μ, C.acceptCount μ = N₀

/-! ### Proposition 4(1): Unambiguous codes ↔ 0/1 heralded restrictions, and constant ambiguity -/

section Prop4Part1

/-- Convert an unambiguous nondeterministic code to a 0/1 heralded restriction with `r = 1`. -/
noncomputable def NondetCode.toZeroOneHeralded {N : Net} {q D : ℕ} (C : NondetCode N q D)
    (hcov : ∀ i, (N.sees i).Nonempty) (hunamb : C.Unambiguous) :
    {H : N.Heralded q D 1 // N.ZeroOneHeralded H} := by
  classical
  refine ⟨{
    M := fun v x τ _ => if C.A v x τ then 1 else 0
    nonneg := fun v x τ _ => by split_ifs <;> norm_num
    eq := fun x => by
      simp only [Fin.sum_univ_one]
      have hprod : ∀ t : Fin N.b → Fin D,
          (∏ v : Fin N.nv, if C.A v (x v) (N.localIn t v) then (1 : ℝ) else 0) =
            if (∀ v, C.A v (x v) (N.localIn t v)) then 1 else 0 := fun t => by
        rw [Finset.prod_boole]; simp
      simp_rw [hprod, Finset.sum_boole]
      unfold Net.demand
      by_cases hc : N.Consistent q x
      · rw [if_pos hc]
        obtain ⟨μ, hμ⟩ := hc
        have hx : ∀ v, x v = N.restrictMsg μ v := fun v => funext fun i => hμ v i
        have hcnt := hunamb μ
        unfold NondetCode.acceptCount at hcnt
        have hfilt : (univ.filter fun t : Fin N.b → Fin D => ∀ v, C.A v (x v) (N.localIn t v)) =
            (univ.filter fun t : Fin N.b → Fin D => ∀ v, C.A v (N.restrictMsg μ v) (N.localIn t v)) := by
          ext t; simp [hx]
        rw [hfilt, hcnt]; norm_num
      · rw [if_neg hc]
        have hempty : (univ.filter fun t : Fin N.b → Fin D => ∀ v, C.A v (x v) (N.localIn t v)) = ∅ := by
          rw [filter_eq_empty_iff]
          intro t _ hall
          exact hc (C.sound x t hall)
        rw [hempty, card_empty]; norm_num
  }, fun v x τ _ => by dsimp only; split_ifs <;> simp⟩

/-- Convert a 0/1 heralded restriction with `r = 1` to an unambiguous nondeterministic code. -/
def NondetCode.ofZeroOneHeralded {N : Net} {q D : ℕ} (H : N.Heralded q D 1)
    (h01 : N.ZeroOneHeralded H) :
    {C : NondetCode N q D // C.Unambiguous} := by
  classical
  have hM_ite : ∀ v x τ, H.M v x τ 0 = if H.M v x τ 0 = 1 then 1 else 0 := fun v x τ => by
    rcases h01 v x τ 0 with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have hcnt_eq : ∀ x : (∀ v, N.Out q v),
      ((univ.filter fun t : Fin N.b → Fin D => ∀ v, H.M v (x v) (N.localIn t v) 0 = 1).card : ℝ) =
        N.demand q x := fun x => by
    have heq := H.eq x
    simp only [Fin.sum_univ_one] at heq
    rw [heq]
    have hprod : ∀ t : Fin N.b → Fin D,
        (∏ v : Fin N.nv, H.M v (x v) (N.localIn t v) 0) =
          if (∀ v, H.M v (x v) (N.localIn t v) 0 = 1) then 1 else 0 := fun t => by
      by_cases hall : ∀ v, H.M v (x v) (N.localIn t v) 0 = 1
      · rw [if_pos hall]; exact Finset.prod_eq_one fun v _ => hall v
      · rw [if_neg hall]
        obtain ⟨v, hv⟩ := Classical.not_forall.1 hall
        refine Finset.prod_eq_zero (mem_univ v) ?_
        rcases h01 v (x v) (N.localIn t v) 0 with h0 | h1
        · exact h0
        · exact absurd h1 hv
    simp_rw [hprod, Finset.sum_boole]
  let C : NondetCode N q D :=
    { A := fun v x τ => H.M v x τ 0 = 1
      correct := fun μ => by
        have h := hcnt_eq (fun v => N.restrictMsg μ v)
        have hcons : N.Consistent q (fun v => N.restrictMsg μ v) := ⟨μ, fun _ _ => rfl⟩
        simp only [Net.demand, hcons, ↓reduceIte] at h
        have hcard : (univ.filter fun t : Fin N.b → Fin D => ∀ v, H.M v (N.restrictMsg μ v) (N.localIn t v) 0 = 1).card = 1 := by
          exact_mod_cast h
        obtain ⟨t, ht⟩ := card_pos.1 (by omega : 0 < (univ.filter fun t : Fin N.b → Fin D => ∀ v, H.M v (N.restrictMsg μ v) (N.localIn t v) 0 = 1).card)
        exact ⟨t, (mem_filter.1 ht).2⟩
      sound := fun x t hall => by
        by_contra hnc
        have h := hcnt_eq x
        simp only [Net.demand, hnc, ↓reduceIte] at h
        have hcard0 : (univ.filter fun t : Fin N.b → Fin D => ∀ v, H.M v (x v) (N.localIn t v) 0 = 1).card = 0 := by
          exact_mod_cast h
        have hpos : 0 < (univ.filter fun t : Fin N.b → Fin D => ∀ v, H.M v (x v) (N.localIn t v) 0 = 1).card :=
          card_pos.2 ⟨t, mem_filter.2 ⟨mem_univ _, hall⟩⟩
        omega }
  refine ⟨C, fun μ => ?_⟩
  have h := hcnt_eq (fun v => N.restrictMsg μ v)
  have hcons : N.Consistent q (fun v => N.restrictMsg μ v) := ⟨μ, fun _ _ => rfl⟩
  simp only [Net.demand, hcons, ↓reduceIte] at h
  exact_mod_cast h

/-- **Proposition 4(1a):** Explicit bijection between unambiguous nondeterministic codes and
0/1 heralded restrictions `U_q ≤ W_G(D, 1)`. -/
noncomputable def unambiguousEquivZeroOneHeralded {N : Net} {q D : ℕ}
    (hcov : ∀ i, (N.sees i).Nonempty) :
    {C : NondetCode N q D // C.Unambiguous} ≃ {H : N.Heralded q D 1 // N.ZeroOneHeralded H} where
  toFun C := C.1.toZeroOneHeralded hcov C.2
  invFun H := NondetCode.ofZeroOneHeralded H.1 H.2
  left_inv C := by
    apply Subtype.ext
    cases C with | mk C hC =>
    dsimp [NondetCode.toZeroOneHeralded, NondetCode.ofZeroOneHeralded]
    cases C with | mk A cor snd =>
    congr 1; funext v x τ
    apply propext; by_cases h : A v x τ <;> simp [h]
  right_inv H := by
    apply Subtype.ext
    cases H with | mk H hH =>
    dsimp [NondetCode.toZeroOneHeralded, NondetCode.ofZeroOneHeralded]
    cases H with | mk M nonneg eq =>
    congr 1; funext v x τ s
    rw [Fin.eq_zero s]
    dsimp only
    rcases hH v x τ 0 with h0 | h1
    · dsimp only at h0; split_ifs with h <;> linarith
    · dsimp only at h1; split_ifs with h <;> linarith

/-- **Proposition 4(1b):** A nondeterministic code with constant ambiguity `N₀ ≥ 1` gives a
heralded restriction with `r = 1` by dividing one vertex's map by `N₀`. -/
noncomputable def NondetCode.toHeraldedOfConstAmbiguity {N : Net} {q D N₀ : ℕ}
    (C : NondetCode N q D) (hnv : 0 < N.nv) (hN0 : 0 < N₀) (hconst : C.ConstAmbiguity N₀) :
    N.Heralded q D 1 where
  M v x τ _ := if v.val = 0 then (if C.A v x τ then (1 : ℝ) / (N₀ : ℝ) else 0)
               else (if C.A v x τ then 1 else 0)
  nonneg v x τ _ := by split_ifs <;> positivity
  eq x := by
    simp only [Fin.sum_univ_one]
    have hprod : ∀ t : Fin N.b → Fin D,
        (∏ v : Fin N.nv, if v.val = 0 then (if C.A v (x v) (N.localIn t v) then (1 : ℝ) / (N₀ : ℝ) else 0)
          else (if C.A v (x v) (N.localIn t v) then 1 else 0)) =
        (if (∀ v, C.A v (x v) (N.localIn t v)) then (1 : ℝ) / (N₀ : ℝ) else 0) := fun t => by
      by_cases hall : ∀ v, C.A v (x v) (N.localIn t v)
      · rw [if_pos hall]
        have h0mem : (⟨0, hnv⟩ : Fin N.nv) ∈ (univ : Finset (Fin N.nv)) := mem_univ _
        rw [← Finset.mul_prod_erase _ _ h0mem]
        have h0 : (if (⟨0, hnv⟩ : Fin N.nv).val = 0 then (if C.A ⟨0, hnv⟩ (x ⟨0, hnv⟩) (N.localIn t ⟨0, hnv⟩) then (1 : ℝ) / (N₀ : ℝ) else 0)
            else (if C.A ⟨0, hnv⟩ (x ⟨0, hnv⟩) (N.localIn t ⟨0, hnv⟩) then 1 else 0)) = (1 : ℝ) / (N₀ : ℝ) := by
          simp [hall]
        have hrest : ∏ v ∈ univ.erase ⟨0, hnv⟩,
            (if v.val = 0 then (if C.A v (x v) (N.localIn t v) then (1 : ℝ) / (N₀ : ℝ) else 0)
             else (if C.A v (x v) (N.localIn t v) then 1 else 0)) = 1 :=
          Finset.prod_eq_one fun v hv => by
            have hne : v.val ≠ 0 := fun h => (mem_erase.1 hv).1 (Fin.ext h)
            simp [hne, hall v]
        rw [h0, hrest, mul_one]
      · rw [if_neg hall]
        push_neg at hall
        obtain ⟨v, hv⟩ := hall
        refine Finset.prod_eq_zero (mem_univ v) ?_
        split_ifs <;> simp [hv]
    simp_rw [hprod]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    unfold Net.demand
    by_cases hc : N.Consistent q x
    · rw [if_pos hc]
      obtain ⟨μ, hμ⟩ := hc
      have hx : ∀ v, x v = N.restrictMsg μ v := fun v => funext fun i => hμ v i
      have hcnt := hconst μ
      unfold NondetCode.acceptCount at hcnt
      have hfilt : (univ.filter fun t : Fin N.b → Fin D => ∀ v, C.A v (x v) (N.localIn t v)) =
          (univ.filter fun t : Fin N.b → Fin D => ∀ v, C.A v (N.restrictMsg μ v) (N.localIn t v)) := by
        ext t; simp [hx]
      rw [hfilt, hcnt]
      have hN0R : (N₀ : ℝ) ≠ 0 := by exact_mod_cast hN0.ne'
      field_simp [hN0R]
    · rw [if_neg hc]
      have hempty : (univ.filter fun t : Fin N.b → Fin D => ∀ v, C.A v (x v) (N.localIn t v)) = ∅ := by
        rw [filter_eq_empty_iff]
        intro t _ hall
        exact hc (C.sound x t hall)
      rw [hempty, card_empty]; norm_num

end Prop4Part1

/-! ### Proposition 4(2): Lexicographic selection and ambiguity-free converses -/

section Prop4Part2

/-- The lexicographically least accepting wire configuration `T(μ)` for a nondeterministic code. -/
noncomputable def NondetCode.lexMin {N : Net} {q D : ℕ} (C : NondetCode N q D)
    (μ : Fin N.a → Fin q) : Fin N.b → Fin D :=
  let S : Finset (Lex (Fin N.b → Fin D)) :=
    (univ.filter fun t : Fin N.b → Fin D => ∀ v, C.A v (N.restrictMsg μ v) (N.localIn t v)).image toLex
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := C.correct μ
    exact ⟨toLex t, mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩, rfl⟩⟩
  ofLex (S.min' hne)

lemma NondetCode.lexMin_acc {N : Net} {q D : ℕ} (C : NondetCode N q D) (μ : Fin N.a → Fin q) :
    ∀ v, C.A v (N.restrictMsg μ v) (N.localIn (C.lexMin μ) v) := by
  unfold NondetCode.lexMin
  set S : Finset (Lex (Fin N.b → Fin D)) :=
    (univ.filter fun t : Fin N.b → Fin D => ∀ v, C.A v (N.restrictMsg μ v) (N.localIn t v)).image toLex
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := C.correct μ
    exact ⟨toLex t, mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩, rfl⟩⟩
  have hmem := Finset.min'_mem S hne
  obtain ⟨t, ht, hteq⟩ := mem_image.1 hmem
  have : ofLex (S.min' hne) = t := by rw [← hteq]; rfl
  rw [this]
  exact (mem_filter.1 ht).2

lemma NondetCode.lexMin_le {N : Net} {q D : ℕ} (C : NondetCode N q D) (μ : Fin N.a → Fin q)
    (t : Fin N.b → Fin D) (ht : ∀ v, C.A v (N.restrictMsg μ v) (N.localIn t v)) :
    toLex (C.lexMin μ) ≤ toLex t := by
  unfold NondetCode.lexMin
  exact Finset.min'_le _ (toLex t) (mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, ht⟩, rfl⟩)

/-- Cut-determinacy: if `(μ, t)` and `(μ', t')` are accepted and `t, t'` agree on the cut wires
of `V₁`, then `μ` and `μ'` agree on every crossing message. -/
lemma NondetCode.cut_det {N : Net} {q D : ℕ} (C : NondetCode N q D)
    (V₁ : Finset (Fin N.nv)) (μ μ' : Fin N.a → Fin q) (t t' : Fin N.b → Fin D)
    (ht : ∀ v, C.A v (N.restrictMsg μ v) (N.localIn t v))
    (ht' : ∀ v, C.A v (N.restrictMsg μ' v) (N.localIn t' v))
    (hcut : ∀ e : Fin N.b, ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁) → t e = t' e) :
    ∀ i : Fin N.a, (∃ v ∈ V₁, v ∈ N.sees i) → (∃ w ∉ V₁, w ∈ N.sees i) → μ i = μ' i := by
  intro i ⟨v, hv1, hvi⟩ ⟨w, hw2, hwi⟩
  -- Splice t on edges touching V₁ and t' on edges internal to V₁ᶜ
  let ts : Fin N.b → Fin D := fun e => if N.src e ∈ V₁ ∨ N.dst e ∈ V₁ then t e else t' e
  let xs : ∀ u, N.Out q u := fun u => if u ∈ V₁ then N.restrictMsg μ u else N.restrictMsg μ' u
  have hacc : ∀ u, C.A u (xs u) (N.localIn ts u) := by
    intro u
    by_cases hu : u ∈ V₁
    · simp only [xs, hu, ↓reduceIte]
      have hloc : N.localIn ts u = N.localIn t u := by
        funext ⟨e, he⟩
        have hor : N.src e ∈ V₁ ∨ N.dst e ∈ V₁ := by rcases he with h | h <;> simp [h, hu]
        simp [Net.localIn, ts, hor]
      rw [hloc]; exact ht u
    · simp only [xs, hu, ↓reduceIte]
      have hloc : N.localIn ts u = N.localIn t' u := by
        funext ⟨e, he⟩
        simp only [Net.localIn, ts]
        split_ifs with hor
        · -- e touches V₁ and u ∉ V₁, so e crosses the cut!
          have hcross : ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁) := by
            rcases he with h | h <;> rcases hor with h1 | h1 <;> rw [h] at * <;> tauto
          exact hcut e hcross
        · rfl
      rw [hloc]; exact ht' u
  obtain ⟨μs, hμs⟩ := C.sound xs ts hacc
  have h1 := hμs v ⟨i, hvi⟩
  have h2 := hμs w ⟨i, hwi⟩
  simp only [xs, hv1, hw2, ↓reduceIte, Net.restrictMsg] at h1 h2
  exact h1.trans h2.symm

/-- When every message seen in `V₁ᶜ` crosses the cut, `T(μ)|_{L(V₁ᶜ)}` is a deterministic function
of `T(μ)|_{cutSet V₁}` for the lexicographically least transcript `T = C.lexMin`. -/
lemma NondetCode.lexMin_side2_det {N : Net} {q D : ℕ} (C : NondetCode N q D)
    (V₁ : Finset (Fin N.nv))
    (hcross : ∀ w ∉ V₁, ∀ i : Fin N.a, w ∈ N.sees i → ∃ v ∈ V₁, v ∈ N.sees i)
    (μ μ' : Fin N.a → Fin q)
    (hcut : ∀ e : Fin N.b, ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁) → C.lexMin μ e = C.lexMin μ' e) :
    (∀ w ∉ V₁, ∀ i : Fin N.a, w ∈ N.sees i → μ i = μ' i) ∧
    (∀ e : Fin N.b, N.src e ∉ V₁ → N.dst e ∉ V₁ → C.lexMin μ e = C.lexMin μ' e) := by
  have hmsg : ∀ w ∉ V₁, ∀ i : Fin N.a, w ∈ N.sees i → μ i = μ' i := fun w hw i hwi =>
    C.cut_det V₁ μ μ' (C.lexMin μ) (C.lexMin μ') (C.lexMin_acc μ) (C.lexMin_acc μ') hcut i
      (hcross w hw i hwi) ⟨w, hw, hwi⟩
  refine ⟨hmsg, ?_⟩
  -- Splice T(μ) outside E(V₁ᶜ) with T(μ') inside E(V₁ᶜ) and vice versa
  let t1 : Fin N.b → Fin D := fun e => if N.src e ∉ V₁ ∧ N.dst e ∉ V₁ then C.lexMin μ' e else C.lexMin μ e
  let t2 : Fin N.b → Fin D := fun e => if N.src e ∉ V₁ ∧ N.dst e ∉ V₁ then C.lexMin μ e else C.lexMin μ' e
  have ht1 : ∀ u, C.A u (N.restrictMsg μ u) (N.localIn t1 u) := by
    intro u
    by_cases hu : u ∈ V₁
    · have hloc : N.localIn t1 u = N.localIn (C.lexMin μ) u := by
        funext ⟨e, he⟩
        have hnot : ¬ (N.src e ∉ V₁ ∧ N.dst e ∉ V₁) := by rcases he with h | h <;> rw [h] <;> tauto
        simp [Net.localIn, t1, hnot]
      rw [hloc]; exact C.lexMin_acc μ u
    · have hloc : N.localIn t1 u = N.localIn (C.lexMin μ') u := by
        funext ⟨e, he⟩
        simp only [Net.localIn, t1]
        split_ifs with hboth
        · rfl
        · have hcr : ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁) := by
            rcases he with h | h
            · rw [h] at hboth ⊢; tauto
            · rw [h] at hboth ⊢; tauto
          exact hcut e hcr
      have hrm : N.restrictMsg μ u = N.restrictMsg μ' u := funext fun ⟨i, hi⟩ => hmsg u hu i hi
      rw [hloc, hrm]; exact C.lexMin_acc μ' u
  have ht2 : ∀ u, C.A u (N.restrictMsg μ' u) (N.localIn t2 u) := by
    intro u
    by_cases hu : u ∈ V₁
    · have hloc : N.localIn t2 u = N.localIn (C.lexMin μ') u := by
        funext ⟨e, he⟩
        have hnot : ¬ (N.src e ∉ V₁ ∧ N.dst e ∉ V₁) := by rcases he with h | h <;> rw [h] <;> tauto
        simp [Net.localIn, t2, hnot]
      rw [hloc]; exact C.lexMin_acc μ' u
    · have hloc : N.localIn t2 u = N.localIn (C.lexMin μ) u := by
        funext ⟨e, he⟩
        simp only [Net.localIn, t2]
        split_ifs with hboth
        · rfl
        · have hcr : ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁) := by
            rcases he with h | h
            · rw [h] at hboth ⊢; tauto
            · rw [h] at hboth ⊢; tauto
          exact (hcut e hcr).symm
      have hrm : N.restrictMsg μ' u = N.restrictMsg μ u := funext fun ⟨i, hi⟩ => (hmsg u hu i hi).symm
      rw [hloc, hrm]; exact C.lexMin_acc μ u
  have hle1 : toLex (C.lexMin μ) ≤ toLex t1 := C.lexMin_le μ t1 ht1
  have hle2 : toLex (C.lexMin μ') ≤ toLex t2 := C.lexMin_le μ' t2 ht2
  -- By contradiction, if they differ on some internal edge of V₁ᶜ, take the least such edge e₀
  by_contra hdiff
  push_neg at hdiff
  let diffE : Finset (Fin N.b) := univ.filter fun e => (N.src e ∉ V₁ ∧ N.dst e ∉ V₁) ∧ C.lexMin μ e ≠ C.lexMin μ' e
  have hne : diffE.Nonempty := by
    obtain ⟨e, hs, hd, hne'⟩ := hdiff
    exact ⟨e, mem_filter.2 ⟨mem_univ _, ⟨hs, hd⟩, hne'⟩⟩
  let e₀ := diffE.min' hne
  have he₀_mem : e₀ ∈ diffE := Finset.min'_mem diffE hne
  have he₀_in : N.src e₀ ∉ V₁ ∧ N.dst e₀ ∉ V₁ := (mem_filter.1 he₀_mem).2.1
  have he₀_ne : C.lexMin μ e₀ ≠ C.lexMin μ' e₀ := (mem_filter.1 he₀_mem).2.2
  have hprev : ∀ e : Fin N.b, e < e₀ → (N.src e ∉ V₁ ∧ N.dst e ∉ V₁) → C.lexMin μ e = C.lexMin μ' e := by
    intro e he hboth
    by_contra hne'
    have hmem : e ∈ diffE := mem_filter.2 ⟨mem_univ _, hboth, hne'⟩
    have hge : e₀ ≤ e := Finset.min'_le diffE e hmem
    exact not_lt_of_ge hge he
  rcases lt_or_gt_of_ne he₀_ne with hlt | hgt
  · -- C.lexMin μ e₀ < C.lexMin μ' e₀ => toLex t2 < toLex (C.lexMin μ'), contradicting hle2
    have hlt2 : toLex t2 < toLex (C.lexMin μ') := by
      show ∃ e₀, (∀ e < e₀, t2 e = C.lexMin μ' e) ∧ t2 e₀ < C.lexMin μ' e₀
      refine ⟨e₀, fun e he => ?_, ?_⟩
      · dsimp only [t2]
        split_ifs with hboth
        · exact hprev e he hboth
        · rfl
      · dsimp only [t2]
        rw [if_pos he₀_in]
        exact hlt
    exact not_lt_of_ge hle2 hlt2
  · -- C.lexMin μ' e₀ < C.lexMin μ e₀ => toLex t1 < toLex (C.lexMin μ), contradicting hle1
    have hlt1 : toLex t1 < toLex (C.lexMin μ) := by
      show ∃ e₀, (∀ e < e₀, t1 e = C.lexMin μ e) ∧ t1 e₀ < C.lexMin μ e₀
      refine ⟨e₀, fun e he => ?_, ?_⟩
      · dsimp only [t1]
        split_ifs with hboth
        · exact (hprev e he hboth).symm
        · rfl
      · dsimp only [t1]
        rw [if_pos he₀_in]
        exact hgt
    exact not_lt_of_ge hle1 hlt1

private lemma idx_cases' (N : Net) (k : Fin (N.a + N.b)) :
    (∃ i : Fin N.a, k = N.msgIdx i) ∨ (∃ e : Fin N.b, k = N.edgeIdx e) := by
  by_cases h : k.val < N.a
  · left; exact ⟨⟨k.val, h⟩, Fin.ext rfl⟩
  · right; exact ⟨⟨k.val - N.a, by have := k.isLt; omega⟩, Fin.ext (by simp [Net.edgeIdx]; omega)⟩

private lemma msgIdx_inj' (N : Net) {i i' : Fin N.a} (h : N.msgIdx i = N.msgIdx i') : i = i' :=
  Fin.ext (by simpa [Net.msgIdx] using congrArg Fin.val h)

private lemma edgeIdx_inj' (N : Net) {e e' : Fin N.b} (h : N.edgeIdx e = N.edgeIdx e') : e = e' :=
  Fin.ext (by have := congrArg Fin.val h; dsimp [Net.edgeIdx] at this; omega)

private lemma msgIdx_ne_edgeIdx' (N : Net) (i : Fin N.a) (e : Fin N.b) : N.msgIdx i ≠ N.edgeIdx e := by
  intro h; have := congrArg Fin.val h; dsimp [Net.msgIdx, Net.edgeIdx] at this; omega

/-- Entropy profile `h(X)` of the uniform message law paired with `T = C.lexMin`. -/
noncomputable def NondetCode.lexDist {N : Net} {q D : ℕ} (C : NondetCode N q D) (hq : 0 < q) :
    ProbDist (Fin (N.a + N.b) → Fin (max q D + 1)) := by
  classical
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let unif : ProbDist (Fin N.a → Fin q) :=
    { pmf := fun _ => 1 / (q : ℝ) ^ N.a
      nonneg := fun _ => by positivity
      sum_one := by
        simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        have hqR : ((q : ℝ) ^ N.a) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
        rw [one_div, mul_inv_cancel₀ hqR] }
  exact unif.map fun μ k =>
    Fin.addCases (fun i => ⟨(μ i).val, by have := (μ i).isLt; omega⟩)
      (fun e => ⟨(C.lexMin μ e).val, by have := (C.lexMin μ e).isLt; omega⟩) k

/-- Helper: in `lexDist`, if `X` is a deterministic function of `Y` on `μ`, then `h(X ∪ Y) = h(Y)`. -/
private lemma lexProfile_fn {N : Net} {q D : ℕ} (C : NondetCode N q D) (hq : 0 < q)
    (X Y : Finset (Fin (N.a + N.b)))
    (hdet : ∀ μ μ' : Fin N.a → Fin q,
      (∀ i, N.msgIdx i ∈ Y → μ i = μ' i) →
      (∀ e, N.edgeIdx e ∈ Y → C.lexMin μ e = C.lexMin μ' e) →
      (∀ i, N.msgIdx i ∈ X → μ i = μ' i) ∧
      (∀ e, N.edgeIdx e ∈ X → C.lexMin μ e = C.lexMin μ' e)) :
    subsetEntropyVec (C.lexDist hq) (X ∪ Y) = subsetEntropyVec (C.lexDist hq) Y := by
  classical
  unfold subsetEntropyVec NondetCode.lexDist
  rw [map_comp_eq, map_comp_eq]
  refine ent_eq_of_ker _ _ _ fun μ μ' => ?_
  constructor
  · intro h; funext ⟨k, hk⟩; exact congrFun h ⟨k, mem_union_right X hk⟩
  · intro h
    have hY_msg : ∀ i, N.msgIdx i ∈ Y → μ i = μ' i := fun i hi => by
      have hv := congrArg (fun f => (f ⟨N.msgIdx i, hi⟩).val) h
      exact Fin.ext (by simpa [Net.msgIdx, Fin.addCases_left] using hv)
    have hY_edge : ∀ e, N.edgeIdx e ∈ Y → C.lexMin μ e = C.lexMin μ' e := fun e he => by
      have hv := congrArg (fun f => (f ⟨N.edgeIdx e, he⟩).val) h
      exact Fin.ext (by simpa [Net.edgeIdx, Fin.addCases_right] using hv)
    obtain ⟨hX_msg, hX_edge⟩ := hdet μ μ' hY_msg hY_edge
    funext ⟨k, hk⟩
    rcases mem_union.1 hk with hx | hy
    · rcases idx_cases' N k with ⟨i, rfl⟩ | ⟨e, rfl⟩
      · exact Fin.ext (by simp [Net.msgIdx, Fin.addCases_left, hX_msg i hx])
      · exact Fin.ext (by simp [Net.edgeIdx, Fin.addCases_right, hX_edge e hx])
    · exact congrFun h ⟨k, hy⟩

/-- Basic profile properties of `subsetEntropyVec (C.lexDist hq)`. -/
private lemma lexProfile_basics {N : Net} {q D : ℕ} (C : NondetCode N q D) (hq : 0 < q) :
    IsPolymatroid (N.a + N.b) (subsetEntropyVec (C.lexDist hq)) ∧
    (∀ e : Fin N.b, subsetEntropyVec (C.lexDist hq) {N.edgeIdx e} ≤ log2 D) ∧
    (∀ i : Fin N.a, subsetEntropyVec (C.lexDist hq) {N.msgIdx i} ≤ log2 q) ∧
    (N.a : ℝ) * log2 q ≤ subsetEntropyVec (C.lexDist hq) N.allMsgs := by
  classical
  let unif : ProbDist (Fin N.a → Fin q) :=
    { pmf := fun _ => 1 / (q : ℝ) ^ N.a
      nonneg := fun _ => by positivity
      sum_one := by
        simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        have hqR : ((q : ℝ) ^ N.a) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq.ne')
        rw [one_div, mul_inv_cancel₀ hqR] }
  refine ⟨InfoTheory.Known.entropic_isPolymatroid ⟨_, C.lexDist hq, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · intro e
    unfold subsetEntropyVec NondetCode.lexDist
    rw [map_comp_eq]
    have hker : shannonEntropy (unif.map ((fun (x : Fin (N.a + N.b) → Fin (max q D + 1)) (k : ({N.edgeIdx e} : Finset _)) => x k.1) ∘
        fun μ k => Fin.addCases (fun i => (⟨(μ i).val, by have := (μ i).isLt; omega⟩ : Fin (max q D + 1)))
          (fun e' => ⟨(C.lexMin μ e').val, by have := (C.lexMin μ e').isLt; omega⟩) k)) =
        shannonEntropy (unif.map fun μ => C.lexMin μ e) := by
      refine ent_eq_of_ker unif _ _ fun μ μ' => ?_
      constructor
      · intro h; exact Fin.ext (by simpa [Function.comp, Net.edgeIdx, Fin.addCases_right] using congrArg (fun f => (f ⟨N.edgeIdx e, mem_singleton_self _⟩).val) h)
      · intro h; funext ⟨k, hk⟩; rcases mem_singleton.1 hk with rfl; exact Fin.ext (by simp [Function.comp, Net.edgeIdx, Fin.addCases_right, h])
    rw [hker]
    haveI : Nonempty (Fin D) := by
      obtain ⟨t, _⟩ := C.correct (fun _ => ⟨0, hq⟩)
      exact ⟨t e⟩
    have hle := shannonEntropy_le_log2_card (unif.map fun μ => C.lexMin μ e)
    simpa [Fintype.card_fin] using hle
  · intro i
    unfold subsetEntropyVec NondetCode.lexDist
    rw [map_comp_eq]
    have hker : shannonEntropy (unif.map ((fun (x : Fin (N.a + N.b) → Fin (max q D + 1)) (k : ({N.msgIdx i} : Finset _)) => x k.1) ∘
        fun μ k => Fin.addCases (fun i' => (⟨(μ i').val, by have := (μ i').isLt; omega⟩ : Fin (max q D + 1)))
          (fun e' => ⟨(C.lexMin μ e').val, by have := (C.lexMin μ e').isLt; omega⟩) k)) =
        shannonEntropy (unif.map fun μ => μ i) := by
      refine ent_eq_of_ker unif _ _ fun μ μ' => ?_
      constructor
      · intro h; exact Fin.ext (by simpa [Function.comp, Net.msgIdx, Fin.addCases_left] using congrArg (fun f => (f ⟨N.msgIdx i, mem_singleton_self _⟩).val) h)
      · intro h; funext ⟨k, hk⟩; rcases mem_singleton.1 hk with rfl; exact Fin.ext (by simp [Function.comp, Net.msgIdx, Fin.addCases_left, h])
    rw [hker]
    haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    have hle := shannonEntropy_le_log2_card (unif.map fun μ => μ i)
    simpa [Fintype.card_fin] using hle
  · unfold subsetEntropyVec NondetCode.lexDist
    rw [map_comp_eq]
    have hker : shannonEntropy (unif.map ((fun (x : Fin (N.a + N.b) → Fin (max q D + 1)) (k : N.allMsgs) => x k.1) ∘
        fun μ k => Fin.addCases (fun i' => (⟨(μ i').val, by have := (μ i').isLt; omega⟩ : Fin (max q D + 1)))
          (fun e' => ⟨(C.lexMin μ e').val, by have := (C.lexMin μ e').isLt; omega⟩) k)) =
        shannonEntropy (unif.map id) := by
      refine ent_eq_of_ker unif _ _ fun μ μ' => ?_
      constructor
      · intro h; funext i
        have hi : N.msgIdx i ∈ N.allMsgs := mem_image_of_mem _ (mem_univ i)
        exact Fin.ext (by simpa [Function.comp, Net.msgIdx, Fin.addCases_left] using congrArg (fun f => (f ⟨N.msgIdx i, hi⟩).val) h)
      · intro h; subst h; rfl
    have hid : unif.map id = unif := by
      apply probDist_ext; intro μ; rw [map_pmf]
      rw [Finset.sum_eq_single μ]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (mem_univ μ) h
    have hunif : shannonEntropy unif = (N.a : ℝ) * log2 q := by
      have h1 := ent_of_const_on unif univ (1 / (q : ℝ) ^ N.a) (fun _ _ => rfl) (fun _ h => absurd (mem_univ _) h)
      rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
      rw [h1]; unfold log2; push_cast; rw [Real.log_pow]; ring
    rw [hker, hid, hunif]

/-- Markov equality for `lexDist` on any cut `V₁` where every message seen in `V₁ᶜ` crosses the cut. -/
private lemma lexProfile_markov_of_cross {N : Net} {q D : ℕ} (C : NondetCode N q D) (hq : 0 < q)
    (hcov : ∀ i, (N.sees i).Nonempty) (V₁ : Finset (Fin N.nv))
    (hcross : ∀ w ∉ V₁, ∀ i : Fin N.a, w ∈ N.sees i → ∃ v ∈ V₁, v ∈ N.sees i) :
    subsetEntropyVec (C.lexDist hq) (N.sideSet V₁ ∪ N.cutSet V₁) +
      subsetEntropyVec (C.lexDist hq) (N.sideSet V₁ᶜ ∪ N.cutSet V₁) =
      subsetEntropyVec (C.lexDist hq) univ +
      subsetEntropyVec (C.lexDist hq) (N.cutSet V₁) := by
  have h1 : subsetEntropyVec (C.lexDist hq) (N.sideSet V₁ᶜ ∪ N.cutSet V₁) =
      subsetEntropyVec (C.lexDist hq) (N.cutSet V₁) := by
    refine lexProfile_fn C hq (N.sideSet V₁ᶜ) (N.cutSet V₁) fun μ μ' _ hcutY => ?_
    have hcut : ∀ e : Fin N.b, ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁) → C.lexMin μ e = C.lexMin μ' e := fun e he =>
      hcutY e (mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩)
    obtain ⟨hmsg, hedge⟩ := C.lexMin_side2_det V₁ hcross μ μ' hcut
    refine ⟨fun i hi => ?_, fun e he => ?_⟩
    · simp only [Net.sideSet, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_compl] at hi
      rcases hi with ⟨i', ⟨w, hw, hwi⟩, heq⟩ | ⟨e, _, heq⟩
      · have : i' = i := msgIdx_inj' N heq
        subst this; exact hmsg w hw i' hwi
      · exact absurd heq.symm (msgIdx_ne_edgeIdx' N i e)
    · simp only [Net.sideSet, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_compl] at he
      rcases he with ⟨i, _, heq⟩ | ⟨e', ⟨hs, hd⟩, heq⟩
      · exact absurd heq (msgIdx_ne_edgeIdx' N i e)
      · have : e' = e := edgeIdx_inj' N heq
        subst this; exact hedge e' hs hd
  have h2 : subsetEntropyVec (C.lexDist hq) univ =
      subsetEntropyVec (C.lexDist hq) (N.sideSet V₁ ∪ N.cutSet V₁) := by
    have huniv : (univ : Finset (Fin (N.a + N.b))) = N.sideSet V₁ᶜ ∪ (N.sideSet V₁ ∪ N.cutSet V₁) := by
      ext k; simp only [mem_univ, true_iff, Net.sideSet, Net.cutSet, mem_union, mem_image, mem_filter, true_and, mem_compl]
      rcases idx_cases' N k with ⟨i, rfl⟩ | ⟨e, rfl⟩
      · by_cases hex : ∃ w ∉ V₁, w ∈ N.sees i
        · exact Or.inl (Or.inl ⟨i, hex, rfl⟩)
        · push Not at hex
          obtain ⟨v, hv⟩ := hcov i
          have hv1 : v ∈ V₁ := by by_contra h; exact hex v h hv
          exact Or.inr (Or.inl (Or.inl ⟨i, ⟨v, hv1, hv⟩, rfl⟩))
      · by_cases hs : N.src e ∈ V₁
        · by_cases hd : N.dst e ∈ V₁
          · exact Or.inr (Or.inl (Or.inr ⟨e, ⟨hs, hd⟩, rfl⟩))
          · exact Or.inr (Or.inr ⟨e, by tauto, rfl⟩)
        · by_cases hd : N.dst e ∈ V₁
          · exact Or.inr (Or.inr ⟨e, by tauto, rfl⟩)
          · exact Or.inl (Or.inr ⟨e, ⟨hs, hd⟩, rfl⟩)
    rw [huniv]
    refine lexProfile_fn C hq (N.sideSet V₁ᶜ) (N.sideSet V₁ ∪ N.cutSet V₁) fun μ μ' _ hY => ?_
    have hcut : ∀ e : Fin N.b, ¬ (N.src e ∈ V₁ ↔ N.dst e ∈ V₁) → C.lexMin μ e = C.lexMin μ' e := fun e he =>
      hY e (mem_union_right _ (mem_image.2 ⟨e, mem_filter.2 ⟨mem_univ _, he⟩, rfl⟩))
    obtain ⟨hmsg, hedge⟩ := C.lexMin_side2_det V₁ hcross μ μ' hcut
    refine ⟨fun i hi => ?_, fun e he => ?_⟩
    · simp only [Net.sideSet, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_compl] at hi
      rcases hi with ⟨i', ⟨w, hw, hwi⟩, heq⟩ | ⟨e, _, heq⟩
      · have : i' = i := msgIdx_inj' N heq
        subst this; exact hmsg w hw i' hwi
      · exact absurd heq.symm (msgIdx_ne_edgeIdx' N i e)
    · simp only [Net.sideSet, mem_union, mem_image, mem_filter, mem_univ, true_and, mem_compl] at he
      rcases he with ⟨i, _, heq⟩ | ⟨e', ⟨hs, hd⟩, heq⟩
      · exact absurd heq (msgIdx_ne_edgeIdx' N i e)
      · have : e' = e := edgeIdx_inj' N heq
        subst this; exact hedge e' hs hd
  linarith

/-- **Proposition 4(2a):** Regardless of ambiguity, every nondeterministic code for `E₀₁ ⊗ K₃`
on `K_{2,3}` satisfies `13 log q ≤ 11 log D`. -/
theorem nondet_k23 {q D : ℕ} (C : NondetCode K23 q D) (hq : 0 < q) :
    13 * log2 q ≤ 11 * log2 D := by
  obtain ⟨hp, hE, hM, hJ⟩ := lexProfile_basics C hq
  let h := subsetEntropyVec (C.lexDist hq)
  have hcovK : ∀ i : Fin K23.a, (K23.sees i).Nonempty := by
    intro i; fin_cases i
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨3, by decide⟩
  have hmk : ∀ V₁ : Finset (Fin K23.nv),
      (∀ w ∉ V₁, ∀ i : Fin K23.a, w ∈ K23.sees i → ∃ v ∈ V₁, v ∈ K23.sees i) →
      h (K23.sideSet V₁ ∪ K23.cutSet V₁) + h (K23.sideSet V₁ᶜ ∪ K23.cutSet V₁) =
      h univ + h (K23.cutSet V₁) := fun V₁ hc =>
    lexProfile_markov_of_cross C hq hcovK V₁ hc
  have h13 := K23Cert.profile_1113 h (log2 q) (log2 D) 0 hp
    (hE 0) (hE 1) (hE 2) (hE 3) (hE 4) (hE 5)
    (hM 0) (hM 1) (hM 2) (hM 3)
    (by have : K23.allMsgs = ({0, 1, 2, 3} : Finset (Fin 10)) := by decide
        rw [← this]; dsimp [K23] at hJ; linarith)
    (by have := hmk {0, 2, 3} (by decide)
        rw [show K23.sideSet {0, 2, 3} ∪ K23.cutSet {0, 2, 3} = ({0, 1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 10)) by decide,
            show K23.sideSet ({0, 2, 3}ᶜ) ∪ K23.cutSet {0, 2, 3} = ({0, 2, 3, 6, 7, 8, 9} : Finset (Fin 10)) by decide,
            show (univ : Finset (Fin 10)) = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) by decide,
            show K23.cutSet {0, 2, 3} = ({6, 7, 8} : Finset (Fin 10)) by decide] at this; exact this)
    (by have := hmk {0, 2, 4} (by decide)
        rw [show K23.sideSet {0, 2, 4} ∪ K23.cutSet {0, 2, 4} = ({0, 1, 2, 3, 4, 5, 6, 7, 9} : Finset (Fin 10)) by decide,
            show K23.sideSet ({0, 2, 4}ᶜ) ∪ K23.cutSet {0, 2, 4} = ({0, 1, 3, 5, 7, 8, 9} : Finset (Fin 10)) by decide,
            show (univ : Finset (Fin 10)) = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) by decide,
            show K23.cutSet {0, 2, 4} = ({5, 7, 9} : Finset (Fin 10)) by decide] at this; exact this)
    (by have := hmk {0, 3, 4} (by decide)
        rw [show K23.sideSet {0, 3, 4} ∪ K23.cutSet {0, 3, 4} = ({0, 1, 2, 3, 4, 5, 6, 8, 9} : Finset (Fin 10)) by decide,
            show K23.sideSet ({0, 3, 4}ᶜ) ∪ K23.cutSet {0, 3, 4} = ({0, 1, 2, 4, 7, 8, 9} : Finset (Fin 10)) by decide,
            show (univ : Finset (Fin 10)) = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) by decide,
            show K23.cutSet {0, 3, 4} = ({4, 8, 9} : Finset (Fin 10)) by decide] at this; exact this)
    (by have := hmk {0, 1, 3, 4} (by decide)
        rw [show K23.sideSet {0, 1, 3, 4} ∪ K23.cutSet {0, 1, 3, 4} = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) by decide,
            show K23.sideSet ({0, 1, 3, 4}ᶜ) ∪ K23.cutSet {0, 1, 3, 4} = ({1, 2, 4, 7} : Finset (Fin 10)) by decide,
            show (univ : Finset (Fin 10)) = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) by decide,
            show K23.cutSet {0, 1, 3, 4} = ({4, 7} : Finset (Fin 10)) by decide] at this; linarith)
    (by have := hmk {0, 1, 2, 4} (by decide)
        rw [show K23.sideSet {0, 1, 2, 4} ∪ K23.cutSet {0, 1, 2, 4} = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) by decide,
            show K23.sideSet ({0, 1, 2, 4}ᶜ) ∪ K23.cutSet {0, 1, 2, 4} = ({1, 3, 5, 8} : Finset (Fin 10)) by decide,
            show (univ : Finset (Fin 10)) = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10)) by decide,
            show K23.cutSet {0, 1, 2, 4} = ({5, 8} : Finset (Fin 10)) by decide] at this; linarith)
  linarith

/-- **Proposition 4(2b):** Regardless of ambiguity, every nondeterministic code for `Q_m`
on `K_{2,m}` (`m ≥ 3`) satisfies `(3m - 2) log q ≤ 2m log D`. -/
theorem nondet_qm {m q D : ℕ} (hm : 3 ≤ m) (C : NondetCode (QNet m) q D) (hq : 0 < q) :
    (3 * (m : ℝ) - 2) * log2 q ≤ 2 * (m : ℝ) * log2 D := by
  obtain ⟨hp, hE, hM, hJ⟩ := lexProfile_basics C hq
  let h := subsetEntropyVec (C.lexDist hq)
  -- Middle keys B = {m-2, m-1} are a function of each middle star T_j
  have hfnB : ∀ j : Fin m, KTwoM.Fn h ((KTwoM.qB m).image (QNet m).msgIdx) ((QNet m).star j.succ.succ) := by
    intro j
    unfold KTwoM.Fn
    have heq := lexProfile_fn C hq ((KTwoM.qB m).image (QNet m).msgIdx) ((QNet m).star j.succ.succ)
      (fun μ μ' _ hstar => by
        have hcut : ∀ e : Fin (QNet m).b, ¬ ((QNet m).src e ∈ ({j.succ.succ} : Finset _) ↔ (QNet m).dst e ∈ ({j.succ.succ} : Finset _)) →
            C.lexMin μ e = C.lexMin μ' e := fun e he => by
          apply hstar e
          simp only [Net.star, mem_image, mem_filter, mem_univ, true_and]
          refine ⟨e, ?_, rfl⟩
          have hnl := KTwoM.noloop (m := m) e
          simp only [mem_singleton] at he
          tauto
        refine ⟨fun i hi => ?_, fun e he => by
          simp only [mem_image] at he
          obtain ⟨i, _, heq⟩ := he
          exact absurd heq (msgIdx_ne_edgeIdx' _ i e)⟩
        have hiB : i ∈ KTwoM.qB m := by
          simp only [mem_image] at hi
          obtain ⟨i', hi', heq⟩ := hi
          rwa [← msgIdx_inj' _ heq]
        have hinot : ¬ (i.val + 2 < m) := by simpa [KTwoM.qB] using hiB
        refine C.cut_det {j.succ.succ} μ μ' (C.lexMin μ) (C.lexMin μ') (C.lexMin_acc μ) (C.lexMin_acc μ') hcut i
          ⟨j.succ.succ, mem_singleton_self _, by simp [QNet, hinot]⟩
          ⟨⟨if j.val = 0 then 3 else 2, by dsimp [QNet]; split <;> omega⟩, ?_, ?_⟩
        · simp only [mem_singleton, Fin.ext_iff, Fin.val_succ]; split <;> omega
        · simp only [QNet, hinot, ite_false, mem_filter, mem_univ, true_and]; split <;> omega)
    linarith
  -- All messages are a function of allEdges
  have hfnAll : KTwoM.Fn h (QNet m).allMsgs (QNet m).allEdges := by
    unfold KTwoM.Fn
    have heq := lexProfile_fn C hq (QNet m).allMsgs (QNet m).allEdges
      (fun μ μ' _ hall => by
        refine ⟨fun i _ => ?_, fun e he => by
          simp only [Net.allMsgs, mem_image] at he
          obtain ⟨i, _, heq⟩ := he
          exact absurd heq (msgIdx_ne_edgeIdx' _ i e)⟩
        have hcut : ∀ V₁ : Finset (Fin (QNet m).nv), ∀ e : Fin (QNet m).b,
            ¬ ((QNet m).src e ∈ V₁ ↔ (QNet m).dst e ∈ V₁) → C.lexMin μ e = C.lexMin μ' e :=
          fun _ e _ => hall e (mem_image_of_mem _ (mem_univ e))
        by_cases hi : i.val + 2 < m
        · exact C.cut_det {0} μ μ' (C.lexMin μ) (C.lexMin μ') (C.lexMin_acc μ) (C.lexMin_acc μ') (hcut {0}) i
            ⟨0, mem_singleton_self _, by simp [QNet, hi]⟩
            ⟨1, by simp [Fin.ext_iff], by simp [QNet, hi]⟩
        · exact C.cut_det {⟨2, by dsimp [QNet]; omega⟩} μ μ' (C.lexMin μ) (C.lexMin μ') (C.lexMin_acc μ) (C.lexMin_acc μ')
            (hcut _) i
            ⟨⟨2, by dsimp [QNet]; omega⟩, mem_singleton_self _, by simp [QNet, hi]⟩
            ⟨⟨3, by dsimp [QNet]; omega⟩, by simp [Fin.ext_iff], by simp [QNet, hi]⟩)
    linarith
  -- Combine via submodularity on middle stars and edgeCap
  have hB : 2 * log2 q ≤ h ((KTwoM.qB m).image (QNet m).msgIdx) := by
    have hA : h ((KTwoM.qB m)ᶜ.image (QNet m).msgIdx) ≤ ((m : ℝ) - 2) * log2 q := by
      have h1 := KTwoM.pm_subadd_biUnion hp ((KTwoM.qB m)ᶜ) (fun i => {(QNet m).msgIdx i})
      have hbi : ((KTwoM.qB m)ᶜ.biUnion fun i => {(QNet m).msgIdx i}) = (KTwoM.qB m)ᶜ.image (QNet m).msgIdx := by
        ext x; simp [eq_comm]
      rw [hbi] at h1
      have h2 : ∑ i ∈ (KTwoM.qB m)ᶜ, h {(QNet m).msgIdx i} ≤ ∑ _i ∈ (KTwoM.qB m)ᶜ, log2 q :=
        Finset.sum_le_sum fun i _ => hM i
      have hcard_compl : (KTwoM.qB m)ᶜ.card = m - 2 := by
        have hBcard : (KTwoM.qB m).card = 2 := by
          have : KTwoM.qB m = {⟨m - 2, by omega⟩, ⟨m - 1, by omega⟩} := by
            ext i; simp only [KTwoM.qB, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
            have := i.isLt; omega
          rw [this, card_pair]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega
        have hc := card_compl (KTwoM.qB m)
        rw [hBcard] at hc
        simpa [QNet] using hc
      rw [Finset.sum_const, nsmul_eq_mul, hcard_compl, Nat.cast_sub (by omega)] at h2
      push_cast at h2; linarith
    have hunion : (QNet m).allMsgs ⊆ (KTwoM.qB m).image (QNet m).msgIdx ∪ (KTwoM.qB m)ᶜ.image (QNet m).msgIdx := by
      intro x hx; simp only [Net.allMsgs, mem_image, mem_univ, true_and] at hx
      obtain ⟨i, rfl⟩ := hx
      rw [mem_union]; by_cases hi : i ∈ KTwoM.qB m
      · exact Or.inl (mem_image_of_mem _ hi)
      · exact Or.inr (mem_image_of_mem _ (mem_compl.2 hi))
    have hsub := KTwoM.pm_subadd hp ((KTwoM.qB m).image (QNet m).msgIdx) ((KTwoM.qB m)ᶜ.image (QNet m).msgIdx)
    have hmo := KTwoM.pm_mono hp hunion
    dsimp [QNet] at hJ
    linarith
  have hmid : h (QNet m).allEdges + ((m : ℝ) - 1) * h ((KTwoM.qB m).image (QNet m).msgIdx) ≤
      ∑ j : Fin m, h ((QNet m).star j.succ.succ) := by
    have hU : univ.biUnion (fun j : Fin m => (QNet m).star j.succ.succ) = (QNet m).allEdges := by
      ext x; simp only [mem_biUnion, mem_univ, true_and, Net.star, Net.allEdges, mem_image, mem_filter]
      constructor
      · rintro ⟨j, e, _, rfl⟩; exact ⟨e, rfl⟩
      · rintro ⟨e, rfl⟩
        refine ⟨⟨e.val % m, Nat.mod_lt _ (by omega)⟩, e, Or.inr (Fin.ext ?_), rfl⟩
        simp [QNet, k2mDst]
    have hgen : ∀ (k : ℕ) (hk : 1 ≤ k) (A : Fin k → Finset (Fin ((QNet m).a + (QNet m).b))),
        (∀ j, KTwoM.Fn h ((KTwoM.qB m).image (QNet m).msgIdx) (A j)) →
        h (univ.biUnion A) + ((k - 1 : ℕ) : ℝ) * h ((KTwoM.qB m).image (QNet m).msgIdx) ≤ ∑ j, h (A j) := by
      intro k; induction k with
      | zero => intro hk; omega
      | succ k ih =>
        intro _ A hA
        rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
        · simp [Fin.sum_univ_one]
        · have ih' := ih hk (fun j : Fin k => A j.castSucc) (fun j => hA j.castSucc)
          have hU' : univ.biUnion A = univ.biUnion (fun j : Fin k => A j.castSucc) ∪ A (Fin.last k) := by
            ext x; simp only [mem_biUnion, mem_univ, true_and, mem_union]
            constructor
            · rintro ⟨j, hj⟩; exact Fin.lastCases (fun h => Or.inr h) (fun j' h => Or.inl ⟨j', h⟩) j hj
            · rintro (⟨j', hj'⟩ | hj)
              · exact ⟨j'.castSucc, hj'⟩
              · exact ⟨Fin.last k, hj⟩
          let Y := (KTwoM.qB m).image (QNet m).msgIdx
          have hfnU : KTwoM.Fn h Y (univ.biUnion (fun j : Fin k => A j.castSucc)) :=
            KTwoM.fn_mono hp (hA (⟨0, hk⟩ : Fin k).castSucc)
              (subset_biUnion_of_mem (fun j : Fin k => A j.castSucc) (mem_univ (⟨0, hk⟩ : Fin k)))
          have hsm := KTwoM.pm_submod hp (Y ∪ univ.biUnion (fun j : Fin k => A j.castSucc)) (Y ∪ A (Fin.last k))
          have hU2 : (Y ∪ univ.biUnion (fun j : Fin k => A j.castSucc)) ∪ (Y ∪ A (Fin.last k)) = Y ∪ univ.biUnion A := by
            rw [hU']; ext x; simp only [mem_union]; tauto
          rw [hU2] at hsm
          have hYle : h Y ≤ h ((Y ∪ univ.biUnion (fun j : Fin k => A j.castSucc)) ∩ (Y ∪ A (Fin.last k))) :=
            KTwoM.pm_mono hp (subset_inter subset_union_left subset_union_left)
          have hUle : h (univ.biUnion A) ≤ h (Y ∪ univ.biUnion A) := KTwoM.pm_mono hp subset_union_right
          have hfn1 : h (Y ∪ univ.biUnion (fun j : Fin k => A j.castSucc)) ≤ h (univ.biUnion (fun j : Fin k => A j.castSucc)) := hfnU
          have hfn2 : h (Y ∪ A (Fin.last k)) ≤ h (A (Fin.last k)) := hA (Fin.last k)
          rw [Fin.sum_univ_castSucc]
          have hcast : ((k + 1 - 1 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
            have : k + 1 - 1 = (k - 1) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hcast]; linarith
    have := hgen m (by omega) (fun j => (QNet m).star j.succ.succ) hfnB
    rw [hU, Nat.cast_sub (by omega)] at this
    simpa using this
  have hallE : h (QNet m).allMsgs ≤ h (QNet m).allEdges := KTwoM.fn_le hp hfnAll
  have hstars : ∑ j : Fin m, h ((QNet m).star j.succ.succ) ≤ 2 * (m : ℝ) * log2 D := by
    have h1 : ∀ j : Fin m, h ((QNet m).star j.succ.succ) ≤ 2 * log2 D := fun j => by
      have hsub : (QNet m).star j.succ.succ ⊆
          {(QNet m).edgeIdx ⟨j.val, by dsimp [QNet]; have := j.isLt; omega⟩} ∪
          {(QNet m).edgeIdx ⟨m + j.val, by dsimp [QNet]; have := j.isLt; omega⟩} := by
        intro x hx; simp only [Net.star, mem_image, mem_filter, mem_univ, true_and] at hx
        obtain ⟨e, he, rfl⟩ := hx
        rw [mem_union, mem_singleton, mem_singleton]
        rcases he with hs | hd
        · have hv := congrArg Fin.val hs; dsimp [QNet, k2mSrc] at hv; change _ = j.val + 2 at hv; split_ifs at hv <;> simp at hv
        · have hv := congrArg Fin.val hd; dsimp [QNet, k2mDst] at hv; change e.val % m + 2 = j.val + 2 at hv
          have heLt : e.val < 2 * m := e.isLt
          by_cases hlt : e.val < m
          · left; exact congrArg (QNet m).edgeIdx (Fin.ext (by rw [Nat.mod_eq_of_lt hlt] at hv; change e.val = j.val; omega))
          · right; exact congrArg (QNet m).edgeIdx (Fin.ext (by
              have : e.val % m = e.val - m := by
                have hsub' : e.val - m < m := by omega
                have hadd : e.val = (e.val - m) + m := by omega
                conv_lhs => rw [hadd]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub']
              rw [this] at hv; change e.val = m + j.val; omega))
      have h2 := KTwoM.pm_mono hp hsub
      have h3 := KTwoM.pm_subadd hp {(QNet m).edgeIdx ⟨j.val, by dsimp [QNet]; have := j.isLt; omega⟩}
        {(QNet m).edgeIdx ⟨m + j.val, by dsimp [QNet]; have := j.isLt; omega⟩}
      have h4 := hE ⟨j.val, by dsimp [QNet]; have := j.isLt; omega⟩
      have h5 := hE ⟨m + j.val, by dsimp [QNet]; have := j.isLt; omega⟩
      linarith
    calc ∑ j : Fin m, h ((QNet m).star j.succ.succ)
        ≤ ∑ _j : Fin m, (2 * log2 D) := Finset.sum_le_sum fun j _ => h1 j
      _ = 2 * (m : ℝ) * log2 D := by simp; ring
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  dsimp [QNet] at hJ
  nlinarith

end Prop4Part2

/-! ### Corollary 1: Linear nondeterministic codes have constant ambiguity and yield coset restrictions -/

section LinearNondet

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A linear nondeterministic code over a finite field `F` with message space `Fin dq → F`
and wire space `Fin dD → F`: each vertex's acceptance relation is an affine subspace. -/
structure LinearNondetCode (N : Net) (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (dq dD : ℕ) where
  A : ∀ v : Fin N.nv, AffineSubspace F ((N.Seen v → Fin dq → F) × (N.Inc v → Fin dD → F))
  correct : ∀ μ : Fin N.a → Fin dq → F,
    ∃ t : Fin N.b → Fin dD → F, ∀ v, ((fun i : N.Seen v => μ i.1), (fun e : N.Inc v => t e.1)) ∈ A v
  sound : ∀ (x : ∀ v, N.Seen v → Fin dq → F) (t : Fin N.b → Fin dD → F),
    (∀ v, (x v, fun e : N.Inc v => t e.1) ∈ A v) →
    ∃ μ : Fin N.a → Fin dq → F, ∀ v (i : N.Seen v), x v i = μ i.1

/-- Underlying `NondetCode` on `Fin (|F|^dq)` and `Fin (|F|^dD)` via `Fintype.equivFinOfCardEq`. -/
noncomputable def LinearNondetCode.toNondetCode {N : Net} {dq dD : ℕ}
    (L : LinearNondetCode N F dq dD) :
    NondetCode N (Fintype.card F ^ dq) (Fintype.card F ^ dD) := by
  let eQ : (Fin dq → F) ≃ Fin (Fintype.card F ^ dq) :=
    Fintype.equivFinOfCardEq (by simp)
  let eD : (Fin dD → F) ≃ Fin (Fintype.card F ^ dD) :=
    Fintype.equivFinOfCardEq (by simp)
  exact
    { A := fun v x τ => ((fun i => eQ.symm (x i)), (fun e => eD.symm (τ e))) ∈ L.A v
      correct := fun μ => by
        obtain ⟨t, ht⟩ := L.correct (fun i => eQ.symm (μ i))
        refine ⟨fun e => eD (t e), fun v => ?_⟩
        simpa [Net.restrictMsg, Net.localIn] using ht v
      sound := fun x t hall => by
        obtain ⟨μ, hμ⟩ := L.sound (fun v i => eQ.symm (x v i)) (fun e => eD.symm (t e)) hall
        refine ⟨fun i => eQ (μ i), fun v i => ?_⟩
        exact eQ.symm.injective (by simpa using hμ v i) }

/-- **Corollary 1 (Constant ambiguity + Coset restriction for linear nondeterministic codes).**
Every linear nondeterministic code over a finite field `F` has constant ambiguity `N₀ ≥ 1`, and
its associated heralded restriction `H : N.Heralded (|F|^dq) (|F|^dD) 1` is a coset restriction. -/
theorem linearNondet_constAmbiguity_and_coset {N : Net} {dq dD : ℕ}
    (L : LinearNondetCode N F dq dD) (hnv : 0 < N.nv) :
    ∃ (N₀ : ℕ) (hN0 : 0 < N₀) (hconst : L.toNondetCode.ConstAmbiguity N₀),
      N.CosetHeralded (L.toNondetCode.toHeraldedOfConstAmbiguity hnv hN0 hconst) := by
  classical
  let eQ : (Fin dq → F) ≃ Fin (Fintype.card F ^ dq) :=
    Fintype.equivFinOfCardEq (by simp)
  let eD : (Fin dD → F) ≃ Fin (Fintype.card F ^ dD) :=
    Fintype.equivFinOfCardEq (by simp)
  -- Global affine subspace S ⊆ (Fin N.a → Fin dq → F) × (Fin N.b → Fin dD → F)
  -- of pairs (μ, t) accepted by every vertex v
  let locMap (v : Fin N.nv) :
      ((Fin N.a → Fin dq → F) × (Fin N.b → Fin dD → F)) →ₗ[F]
      ((N.Seen v → Fin dq → F) × (N.Inc v → Fin dD → F)) :=
    { toFun := fun p => (fun i => p.1 i.1, fun e => p.2 e.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let S : AffineSubspace F ((Fin N.a → Fin dq → F) × (Fin N.b → Fin dD → F)) :=
    { carrier := {p | ∀ v, locMap v p ∈ L.A v}
      smul_vsub_vadd_mem' := fun c p₁ p₂ p₃ h1 h2 h3 v => by
        have hv := (L.A v).smul_vsub_vadd_mem c (h1 v) (h2 v) (h3 v)
        simpa [vsub_eq_sub, vadd_eq_add, map_add, map_sub, map_smul] using hv }
  have hS_mem : ∀ p, p ∈ S ↔ ∀ v, locMap v p ∈ L.A v := fun _ => Iff.rfl
  -- Pick a basepoint p₀ = (0, t₀) ∈ S using L.correct 0
  obtain ⟨t₀, ht₀⟩ := L.correct 0
  have hp0 : ((0 : Fin N.a → Fin dq → F), t₀) ∈ S := (hS_mem _).2 ht₀
  -- Kernel of projection S.direction → (Fin N.a → Fin dq → F): wire directions compatible with μ = 0
  let K0 : Submodule F (Fin N.b → Fin dD → F) :=
    { carrier := {dt | ((0 : Fin N.a → Fin dq → F), dt) ∈ S.direction}
      add_mem' := fun ha hb => by
        have := S.direction.add_mem ha hb
        simpa using this
      zero_mem' := S.direction.zero_mem
      smul_mem' := fun c _ ha => by
        have := S.direction.smul_mem c ha
        simpa using this }
  let N₀ := Fintype.card K0
  have hN0 : 0 < N₀ := Fintype.card_pos_iff.2 ⟨⟨0, K0.zero_mem⟩⟩
  -- Show acceptCount μ = N₀ for every μ
  have hconst : L.toNondetCode.ConstAmbiguity N₀ := by
    intro μ
    let μF : Fin N.a → Fin dq → F := fun i => eQ.symm (μ i)
    obtain ⟨tμ, htμ⟩ := L.correct μF
    have hpμ : (μF, tμ) ∈ S := (hS_mem _).2 htμ
    unfold NondetCode.acceptCount
    refine Finset.card_bij
      (fun t ht => (⟨(fun e => eD.symm (t e)) - tμ, by
        have hmem : (μF, fun e => eD.symm (t e)) ∈ S := (hS_mem _).2 (by
          intro v; exact (mem_filter.1 ht).2 v)
        have hsub : (μF, fun e => eD.symm (t e)) -ᵥ (μF, tμ) ∈ S.direction :=
          AffineSubspace.vsub_mem_direction hmem hpμ
        change ((0 : Fin N.a → Fin dq → F), (fun e => eD.symm (t e)) - tμ) ∈ S.direction
        simpa [vsub_eq_sub] using hsub⟩ : K0)) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro t₁ _ t₂ _ h
      have h1 : (fun e => eD.symm (t₁ e)) - tμ = (fun e => eD.symm (t₂ e)) - tμ := congrArg Subtype.val h
      have h2 := sub_left_inj.1 h1
      funext e; exact eD.symm.injective (congrFun h2 e)
    · intro ⟨dt, hdt⟩ _
      refine ⟨fun e => eD ((dt + tμ) e), mem_filter.2 ⟨mem_univ _, fun v => ?_⟩, ?_⟩
      · have hmem : ((0 : Fin N.a → Fin dq → F), dt) +ᵥ (μF, tμ) ∈ S :=
          AffineSubspace.vadd_mem_of_mem_direction hdt hpμ
        have hmem' : (μF, dt + tμ) ∈ S := by simpa [vadd_eq_add] using hmem
        have hv := (hS_mem _).1 hmem' v
        simpa [LinearNondetCode.toNondetCode, Net.restrictMsg, Net.localIn, locMap, μF, eQ, eD] using hv
      · apply Subtype.ext; funext e; simp
  refine ⟨N₀, hN0, hconst, ?_⟩
  -- Prove CosetHeralded with abelian group G = (Fin dD → F) and equiv φ = eD.symm
  refine ⟨Fin dD → F, inferInstance, inferInstance, inferInstance, eD.symm, ?_⟩
  -- Build K, g, c for each vertex v
  let πv (v : Fin N.nv) :
      ((N.Seen v → Fin dq → F) × (N.Inc v → Fin dD → F)) →ₗ[F] (N.Inc v → Fin dD → F) :=
    LinearMap.snd F _ _
  let Kv (v : Fin N.nv) : AddSubgroup (N.Inc v → Fin dD → F) := ((L.A v).direction.map (πv v)).toAddSubgroup
  let g₀ (v : Fin N.nv) : N.Inc v → Fin dD → F := fun e => t₀ e.1
  let Ker_v (v : Fin N.nv) : Submodule F (N.Seen v → Fin dq → F) :=
    { carrier := {dx | (dx, 0) ∈ (L.A v).direction}
      add_mem' := fun ha hb => by simpa using (L.A v).direction.add_mem ha hb
      zero_mem' := (L.A v).direction.zero_mem
      smul_mem' := fun c _ ha => by simpa using (L.A v).direction.smul_mem c ha }
  let scale (v : Fin N.nv) : ℝ := if v.val = 0 then (1 : ℝ) / (N₀ : ℝ) else 1
  intro v
  refine ⟨scale v * (Fintype.card (Ker_v v) : ℝ), Kv v, g₀ v, by positivity, fun τ => ?_⟩
  have hbase : (locMap v (0, t₀)) ∈ L.A v := ht₀ v
  let τF : N.Inc v → Fin dD → F := fun e => eD.symm (τ e)
  -- Sum over x : N.Out q v equals scale v * #{xF | (xF, τF) ∈ L.A v}
  have hsum : (∑ x : N.Out (Fintype.card F ^ dq) v,
      (L.toNondetCode.toHeraldedOfConstAmbiguity hnv hN0 hconst).M v x τ 0) =
      scale v * ((univ.filter fun xF : N.Seen v → Fin dq → F => (xF, τF) ∈ L.A v).card : ℝ) := by
    let eOut : (N.Seen v → Fin dq → F) ≃ N.Out (Fintype.card F ^ dq) v :=
      Equiv.piCongrRight fun _ => eQ
    rw [← Fintype.sum_equiv eOut _ _ (fun _ => rfl)]
    have hterm : ∀ xF : N.Seen v → Fin dq → F,
        (L.toNondetCode.toHeraldedOfConstAmbiguity hnv hN0 hconst).M v (eOut xF) τ 0 =
        if (xF, τF) ∈ L.A v then scale v else 0 := fun xF => by
      have hcond : L.toNondetCode.A v (eOut xF) τ ↔ (xF, τF) ∈ L.A v := by
        dsimp [LinearNondetCode.toNondetCode, eOut, τF]
        have h1 : (fun i => eQ.symm (Equiv.piCongrRight (fun _ => eQ) xF i)) = xF :=
          funext fun i => by simp [eQ]
        exact Iff.of_eq (congrArg (· ∈ L.A v) (Prod.ext h1 rfl))
      dsimp [NondetCode.toHeraldedOfConstAmbiguity, scale]
      by_cases h : (xF, τF) ∈ L.A v <;> simp [hcond, h]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_comm]
  rw [hsum]
  by_cases hmem : τF - g₀ v ∈ Kv v
  · rw [if_pos hmem, mul_one]
    -- Show fiber {xF | (xF, τF) ∈ L.A v} is nonempty and in bijection with Ker_v v
    obtain ⟨⟨dx₀, dτ₀⟩, hdmem, hdπ⟩ := hmem
    have hτeq : dτ₀ = τF - g₀ v := hdπ
    have hx₀ : (dx₀, τF) ∈ L.A v := by
      have h1 := AffineSubspace.vadd_mem_of_mem_direction hdmem hbase
      have h2 : (dx₀, dτ₀) +ᵥ locMap v (0, t₀) = (dx₀, τF) := by
        apply Prod.ext
        · funext i; simp [locMap]
        · funext e; simp [locMap, hτeq, g₀]
      rwa [h2] at h1
    have hcard : (univ.filter fun xF : N.Seen v → Fin dq → F => (xF, τF) ∈ L.A v).card = Fintype.card (Ker_v v) := by
      refine Finset.card_bij
        (fun xF hxF => (⟨xF - dx₀, by
          have hsub := AffineSubspace.vsub_mem_direction (mem_filter.1 hxF).2 hx₀
          change (xF - dx₀, 0) ∈ (L.A v).direction
          simpa [vsub_eq_sub] using hsub⟩ : Ker_v v)) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro x₁ _ x₂ _ h; exact sub_left_inj.1 (congrArg Subtype.val h)
      · intro ⟨dx, hdx⟩ _
        refine ⟨dx + dx₀, mem_filter.2 ⟨mem_univ _, ?_⟩, Subtype.ext (by simp)⟩
        have h1 := AffineSubspace.vadd_mem_of_mem_direction hdx hx₀
        simpa [vadd_eq_add] using h1
    rw [hcard]
  · rw [if_neg hmem, mul_zero]
    have hempty : (univ.filter fun xF : N.Seen v → Fin dq → F => (xF, τF) ∈ L.A v) = ∅ := by
      rw [filter_eq_empty_iff]
      intro xF _ hxF
      apply hmem
      have hsub := AffineSubspace.vsub_mem_direction hxF hbase
      exact ⟨(xF, τF) -ᵥ locMap v (0, t₀), hsub, by ext e; simp [πv, locMap, g₀]⟩
    rw [hempty, card_empty]; simp

end LinearNondet

end InfoTheory.PaperProofs.HeraldedNetworkCoding.Nondet
