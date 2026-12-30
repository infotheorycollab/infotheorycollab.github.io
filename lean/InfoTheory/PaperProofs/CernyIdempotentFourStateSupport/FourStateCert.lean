import InfoTheory.Problems.CernyConjecture
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Transversal Certificate for the Four-State Residual Universe `U` (Corollary 1)

Defines the 18-transformation universe `U = G_0 ∪ N_0` on `Fin 4`, proves the five
non-synchronizing algebraic obstructions `M_1, ..., M_5`, and certifies by a 252-leaf
kernel-checked decision tree (`decide`) that every synchronizing channel whose letter maps
lie in `U` has a reset sequence of length at most `9`.
-/

namespace InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.FourStateCert

open InfoTheory.Problems.CernyConjecture

/-- `G_0 = {π ∈ S_4 : π(0) ∈ {0, 1}}` (`|G_0| = 12`). -/
def isG0 (g : Fin 4 → Fin 4) : Prop :=
  Function.Bijective g ∧ (g 0 = 0 ∨ g 0 = 1)

/-- `N_0 = {y : Fin 4 → Fin 4 | y(0) = y(1), im(y) = {1, 2, 3}}` (`|N_0| = 6`). -/
def isN0 (g : Fin 4 → Fin 4) : Prop :=
  g 0 = g 1 ∧ Finset.univ.image g = {1, 2, 3}

/-- The 18-transformation residual universe `U = G_0 ∪ N_0`. -/
def isInU (g : Fin 4 → Fin 4) : Prop := isG0 g ∨ isN0 g

/-- Explicit enumeration of all 18 maps in `U = G_0 ∪ N_0`. -/
def uMap (i : Fin 18) : Fin 4 → Fin 4 :=
  match i.1 with
  | 0 => fun | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3
  | 1 => fun | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2
  | 2 => fun | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
  | 3 => fun | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1
  | 4 => fun | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2
  | 5 => fun | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1
  | 6 => fun | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3
  | 7 => fun | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2
  | 8 => fun | 0 => 1 | 1 => 2 | 2 => 0 | 3 => 3
  | 9 => fun | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0
  | 10 => fun | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 2
  | 11 => fun | 0 => 1 | 1 => 3 | 2 => 2 | 3 => 0
  | 12 => fun | 0 => 1 | 1 => 1 | 2 => 2 | 3 => 3
  | 13 => fun | 0 => 1 | 1 => 1 | 2 => 3 | 3 => 2
  | 14 => fun | 0 => 2 | 1 => 2 | 2 => 1 | 3 => 3
  | 15 => fun | 0 => 2 | 1 => 2 | 2 => 3 | 3 => 1
  | 16 => fun | 0 => 3 | 1 => 3 | 2 => 1 | 3 => 2
  | _ => fun | 0 => 3 | 1 => 3 | 2 => 2 | 3 => 1

/-- Boolean membership in `M_1, ..., M_5` indexed by `Fin 5`. -/
def inM (m : Fin 5) (i : Fin 18) : Bool :=
  let g := uMap i
  match m with
  | 0 => i.1 < 12
  | 1 => g 3 == 3 && g 0 != 3 && g 1 != 3 && g 2 != 3
  | 2 => g 2 == 2 && g 0 != 2 && g 1 != 2 && g 3 != 2
  | 3 => (i.1 < 12 && g 0 == 0) || (12 ≤ i.1)
  | 4 => (i.1 < 12 && (g 0 == 0 || g 0 == 1) && (g 1 == 0 || g 1 == 1)) || (12 ≤ i.1)

/-- Evaluate a word of `Fin 18` indices on a state `s : Fin 4`. -/
def evalU (w : List (Fin 18)) (s : Fin 4) : Fin 4 :=
  w.foldl (fun q i => uMap i q) s

/-- Boolean check that `w` resets all 4 states under `uMap`. -/
def isResetUBool (w : List (Fin 18)) : Bool :=
  let t0 := evalU w 0
  evalU w 1 == t0 && evalU w 2 == t0 && evalU w 3 == t0

lemma isResetUBool_sound (w : List (Fin 18)) (h : isResetUBool w = true) :
    ∀ s t : Fin 4, evalU w s = evalU w t := by
  simp only [isResetUBool, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hall : ∀ s : Fin 4, evalU w s = evalU w 0 := by
    intro s; fin_cases s <;> first | rfl | exact h1 | exact h2 | exact h3
  intro s t; rw [hall s, hall t]

/-- Decision tree certifying a reset word of length `≤ 9` for every subset hitting `U \ M_j`. -/
inductive CertTree where
  | leaf (w : List (Fin 18))
  | skip (m : Fin 5) (child : CertTree)
  | branch (m : Fin 5) (cases : List (Fin 18 × CertTree))

mutual
/-- Kernel-decidable validator for `CertTree` (structurally recursive via `validCases`). -/
def validTree (chosen : List (Fin 18)) : CertTree → Bool
  | .leaf w => decide (w.length ≤ 9) && w.all (· ∈ chosen) && isResetUBool w
  | .skip m child => chosen.any (fun i => !inM m i) && validTree chosen child
  | .branch m cases =>
      ((List.finRange 18).all fun i => inM m i || cases.any (fun p => p.1 == i)) &&
      validCases chosen cases

def validCases (chosen : List (Fin 18)) : List (Fin 18 × CertTree) → Bool
  | [] => true
  | (i, t) :: rest => validTree (i :: chosen) t && validCases chosen rest
end

lemma validCases_mem (chosen : List (Fin 18)) (cases : List (Fin 18 × CertTree))
    (h : validCases chosen cases = true) :
    ∀ p ∈ cases, validTree (p.1 :: chosen) p.2 = true := by
  induction cases with
  | nil => intro _ hp; cases hp
  | cons hd tl ih =>
    rcases hd with ⟨i, t⟩
    simp only [validCases, Bool.and_eq_true] at h
    intro p hp
    rw [List.mem_cons] at hp
    rcases hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

lemma mem_sizeOf_snd_lt {α β : Type*} [SizeOf α] [SizeOf β] {p : α × β} {l : List (α × β)}
    (h : p ∈ l) : sizeOf p.2 < sizeOf l := by
  induction l with
  | nil => cases h
  | cons hd tl ih =>
    rw [List.mem_cons] at h
    rcases h with rfl | h
    · cases p; simp_wf; omega
    · have := ih h; simp_wf; omega

lemma validTree_sound (P : Fin 18 → Prop)
    (hHit : ∀ m : Fin 5, ∃ i : Fin 18, P i ∧ inM m i = false)
    (chosen : List (Fin 18)) (hch : ∀ i ∈ chosen, P i)
    (t : CertTree) (hv : validTree chosen t = true) :
    ∃ w : List (Fin 18), w.length ≤ 9 ∧ (∀ i ∈ w, P i) ∧ isResetUBool w = true := by
  match t with
  | .leaf w =>
    simp only [validTree, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
    exact ⟨w, hv.1.1, fun i hi => hch i (hv.1.2 i hi), hv.2⟩
  | .skip m child =>
    simp only [validTree, Bool.and_eq_true] at hv
    exact validTree_sound P hHit chosen hch child hv.2
  | .branch m cases =>
    simp only [validTree, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, List.any_eq_true,
      beq_iff_eq] at hv
    obtain ⟨i, hPi, hMi⟩ := hHit m
    have hi := hv.1 i (List.mem_finRange i)
    rw [hMi] at hi
    rcases hi with hfalse | ⟨pair, hpair_mem, hpair_eq⟩
    · exact absurd hfalse (by decide)
    · have ht := validCases_mem chosen cases hv.2 pair hpair_mem
      rw [hpair_eq] at ht
      exact validTree_sound P hHit (i :: chosen)
        (fun j hj => by
          rw [List.mem_cons] at hj
          rcases hj with rfl | hj
          · exact hPi
          · exact hch j hj)
        pair.2 ht
termination_by sizeOf t
decreasing_by
  · simp_wf
  · have hlt := mem_sizeOf_snd_lt hpair_mem
    simp_wf
    omega

/-- The 252-leaf transversal certificate tree for `U`. -/
def theCertTree : CertTree :=
.branch 0 [
    (12, .branch 3 [
      (6, .branch 4 [
        (2, .branch 1 [
          (1, .skip 2 (.leaf [12, 6, 2, 12, 6, 1, 2, 12])),
          (3, .skip 2 (.leaf [12, 6, 2, 12, 6, 3, 12])),
          (4, .skip 2 (.leaf [12, 6, 4, 12, 6, 2, 12])),
          (5, .skip 2 (.leaf [12, 6, 2, 12, 6, 5, 12])),
          (7, .skip 2 (.leaf [12, 6, 2, 12, 7, 2, 12])),
          (9, .skip 2 (.leaf [12, 6, 2, 12, 6, 9, 12])),
          (10, .skip 2 (.leaf [12, 6, 10, 12, 6, 2, 12])),
          (11, .skip 2 (.leaf [12, 6, 2, 12, 6, 11, 12])),
          (13, .skip 2 (.leaf [12, 6, 2, 13, 6, 2, 12])),
          (15, .skip 2 (.leaf [12, 6, 2, 15, 6, 2, 12])),
          (16, .skip 2 (.leaf [12, 6, 2, 16, 16, 6, 2, 12])),
          (17, .skip 2 (.leaf [12, 6, 2, 12, 2, 17, 6, 2, 12]))
        ]),
        (3, .skip 1 (.skip 2 (.leaf [12, 6, 3, 12, 6, 3, 12]))),
        (4, .skip 1 (.skip 2 (.leaf [12, 6, 4, 12, 6, 4, 12]))),
        (5, .skip 1 (.branch 2 [
          (1, .leaf [12, 6, 5, 12, 6, 1, 5, 12]),
          (2, .leaf [12, 6, 5, 12, 6, 2, 12]),
          (3, .leaf [12, 6, 3, 12, 6, 5, 12]),
          (4, .leaf [12, 6, 5, 12, 6, 4, 12]),
          (7, .leaf [12, 6, 5, 12, 7, 5, 12]),
          (8, .leaf [12, 6, 5, 12, 6, 8, 12]),
          (9, .leaf [12, 6, 9, 12, 6, 5, 12]),
          (10, .leaf [12, 6, 5, 12, 6, 10, 12]),
          (13, .leaf [12, 6, 5, 13, 6, 5, 12]),
          (14, .leaf [12, 6, 5, 12, 5, 14, 6, 5, 12]),
          (15, .leaf [12, 6, 5, 15, 15, 6, 5, 12]),
          (16, .leaf [12, 6, 5, 16, 6, 5, 12])
        ])),
        (8, .branch 1 [
          (1, .skip 2 (.leaf [12, 6, 8, 12, 6, 1, 8, 12])),
          (3, .skip 2 (.leaf [12, 6, 8, 12, 6, 3, 12])),
          (4, .skip 2 (.leaf [12, 6, 4, 12, 6, 8, 12])),
          (5, .skip 2 (.leaf [12, 6, 8, 12, 6, 5, 12])),
          (7, .skip 2 (.leaf [12, 6, 8, 12, 7, 8, 12])),
          (9, .skip 2 (.leaf [12, 6, 8, 12, 6, 9, 12])),
          (10, .skip 2 (.leaf [12, 6, 10, 12, 6, 8, 12])),
          (11, .skip 2 (.leaf [12, 6, 8, 12, 6, 11, 12])),
          (13, .skip 2 (.leaf [12, 6, 8, 13, 6, 8, 12])),
          (15, .skip 2 (.leaf [12, 6, 8, 15, 6, 8, 12])),
          (16, .skip 2 (.leaf [12, 6, 8, 16, 16, 6, 8, 12])),
          (17, .skip 2 (.leaf [12, 6, 8, 12, 8, 17, 6, 8, 12]))
        ]),
        (9, .skip 1 (.skip 2 (.leaf [12, 6, 9, 12, 6, 9, 12]))),
        (10, .skip 1 (.skip 2 (.leaf [12, 6, 10, 12, 6, 10, 12]))),
        (11, .skip 1 (.branch 2 [
          (1, .leaf [12, 6, 11, 12, 6, 1, 11, 12]),
          (2, .leaf [12, 6, 11, 12, 6, 2, 12]),
          (3, .leaf [12, 6, 3, 12, 6, 11, 12]),
          (4, .leaf [12, 6, 11, 12, 6, 4, 12]),
          (7, .leaf [12, 6, 11, 12, 7, 11, 12]),
          (8, .leaf [12, 6, 11, 12, 6, 8, 12]),
          (9, .leaf [12, 6, 9, 12, 6, 11, 12]),
          (10, .leaf [12, 6, 11, 12, 6, 10, 12]),
          (13, .leaf [12, 6, 11, 13, 6, 11, 12]),
          (14, .leaf [12, 6, 11, 12, 11, 14, 6, 11, 12]),
          (15, .leaf [12, 6, 11, 15, 15, 6, 11, 12]),
          (16, .leaf [12, 6, 11, 16, 6, 11, 12])
        ]))
      ]),
      (7, .branch 4 [
        (2, .skip 1 (.skip 2 (.leaf [12, 7, 2, 12, 7, 2, 12]))),
        (3, .skip 1 (.skip 2 (.leaf [12, 7, 3, 12, 7, 3, 3, 12]))),
        (4, .skip 1 (.skip 2 (.leaf [12, 7, 4, 12, 7, 4, 4, 12]))),
        (5, .skip 1 (.skip 2 (.leaf [12, 7, 5, 12, 7, 5, 12]))),
        (8, .skip 1 (.skip 2 (.leaf [12, 7, 8, 12, 7, 8, 12]))),
        (9, .skip 1 (.skip 2 (.leaf [12, 7, 9, 7, 12, 7, 9, 12]))),
        (10, .skip 1 (.skip 2 (.leaf [12, 7, 10, 7, 12, 7, 10, 12]))),
        (11, .skip 1 (.skip 2 (.leaf [12, 7, 11, 12, 7, 11, 12])))
      ]),
      (8, .skip 4 (.branch 1 [
        (1, .skip 2 (.leaf [12, 8, 8, 12, 1, 8, 8, 12])),
        (3, .skip 2 (.leaf [12, 8, 8, 12, 8, 8, 3, 12])),
        (4, .skip 2 (.leaf [12, 8, 4, 12, 8, 8, 12])),
        (5, .skip 2 (.leaf [12, 8, 5, 12, 8, 8, 12])),
        (7, .skip 2 (.leaf [12, 8, 8, 12, 7, 8, 12])),
        (9, .skip 2 (.leaf [12, 8, 8, 12, 9, 8, 12])),
        (10, .skip 2 (.leaf [12, 8, 10, 12, 8, 8, 12])),
        (11, .skip 2 (.leaf [12, 8, 8, 12, 11, 11, 12])),
        (13, .skip 2 (.leaf [12, 8, 8, 13, 8, 8, 12])),
        (15, .skip 2 (.leaf [12, 8, 8, 15, 8, 8, 12])),
        (16, .skip 2 (.leaf [12, 8, 8, 16, 16, 8, 8, 12])),
        (17, .skip 2 (.leaf [12, 8, 8, 12, 8, 17, 8, 8, 12]))
      ])),
      (9, .skip 4 (.skip 1 (.skip 2 (.leaf [12, 9, 9, 9, 12, 9, 9, 9, 12])))),
      (10, .skip 4 (.skip 1 (.skip 2 (.leaf [12, 10, 10, 10, 12, 10, 10, 10, 12])))),
      (11, .skip 4 (.skip 1 (.branch 2 [
        (1, .leaf [12, 11, 11, 12, 1, 11, 11, 12]),
        (2, .leaf [12, 11, 2, 12, 11, 11, 12]),
        (3, .leaf [12, 11, 3, 12, 11, 11, 12]),
        (4, .leaf [12, 11, 11, 12, 11, 11, 4, 12]),
        (7, .leaf [12, 11, 11, 12, 7, 11, 12]),
        (8, .leaf [12, 11, 11, 12, 8, 8, 12]),
        (9, .leaf [12, 11, 9, 12, 11, 11, 12]),
        (10, .leaf [12, 11, 11, 12, 10, 11, 12]),
        (13, .leaf [12, 11, 11, 13, 11, 11, 12]),
        (14, .leaf [12, 11, 11, 12, 11, 14, 11, 11, 12]),
        (15, .leaf [12, 11, 11, 15, 15, 11, 11, 12]),
        (16, .leaf [12, 11, 11, 16, 11, 11, 12])
      ])))
    ]),
    (13, .branch 3 [
      (6, .branch 4 [
        (2, .skip 1 (.skip 2 (.leaf [13, 6, 2, 13, 6, 2, 13]))),
        (3, .skip 1 (.skip 2 (.leaf [13, 6, 3, 13, 13, 6, 3, 13]))),
        (4, .skip 1 (.skip 2 (.leaf [13, 6, 4, 13, 13, 6, 4, 13]))),
        (5, .skip 1 (.skip 2 (.leaf [13, 6, 5, 13, 6, 5, 13]))),
        (8, .skip 1 (.skip 2 (.leaf [13, 6, 8, 13, 6, 8, 13]))),
        (9, .skip 1 (.skip 2 (.leaf [13, 6, 9, 13, 13, 6, 9, 13]))),
        (10, .skip 1 (.skip 2 (.leaf [13, 6, 10, 13, 13, 6, 10, 13]))),
        (11, .skip 1 (.skip 2 (.leaf [13, 6, 11, 13, 6, 11, 13])))
      ]),
      (7, .branch 4 [
        (2, .skip 1 (.skip 2 (.leaf [13, 7, 2, 13, 13, 7, 2, 13]))),
        (3, .skip 1 (.skip 2 (.leaf [13, 7, 3, 13, 7, 3, 13]))),
        (4, .skip 1 (.skip 2 (.leaf [13, 7, 4, 13, 7, 4, 13]))),
        (5, .skip 1 (.skip 2 (.leaf [13, 7, 5, 13, 13, 7, 5, 13]))),
        (8, .skip 1 (.skip 2 (.leaf [13, 7, 8, 13, 8, 8, 13]))),
        (9, .skip 1 (.skip 2 (.leaf [13, 7, 9, 13, 7, 9, 13]))),
        (10, .skip 1 (.skip 2 (.leaf [13, 7, 10, 13, 7, 10, 13]))),
        (11, .skip 1 (.skip 2 (.leaf [13, 7, 11, 13, 11, 11, 13])))
      ]),
      (8, .skip 4 (.skip 1 (.skip 2 (.leaf [13, 8, 8, 13, 8, 8, 13])))),
      (9, .skip 4 (.skip 1 (.skip 2 (.leaf [13, 9, 9, 13, 9, 9, 9, 13])))),
      (10, .skip 4 (.skip 1 (.skip 2 (.leaf [13, 10, 10, 13, 10, 10, 10, 13])))),
      (11, .skip 4 (.skip 1 (.skip 2 (.leaf [13, 11, 11, 13, 11, 11, 13]))))
    ]),
    (14, .branch 3 [
      (6, .branch 4 [
        (2, .branch 1 [
          (1, .skip 2 (.leaf [14, 6, 2, 1, 14, 6, 2, 14])),
          (3, .skip 2 (.leaf [14, 6, 2, 14, 14, 6, 3, 14])),
          (4, .skip 2 (.leaf [14, 6, 4, 14, 6, 2, 14])),
          (5, .skip 2 (.leaf [14, 6, 5, 14, 6, 2, 14])),
          (7, .skip 2 (.leaf [14, 6, 2, 14, 14, 7, 2, 14])),
          (9, .skip 2 (.leaf [14, 6, 2, 14, 9, 9, 14])),
          (10, .skip 2 (.leaf [14, 6, 2, 14, 10, 2, 14])),
          (11, .skip 2 (.leaf [14, 6, 2, 14, 11, 2, 14])),
          (13, .skip 2 (.leaf [14, 6, 2, 13, 6, 2, 14])),
          (15, .skip 2 (.leaf [14, 6, 2, 15, 6, 2, 14])),
          (16, .skip 2 (.leaf [14, 6, 2, 14, 16, 6, 2, 14])),
          (17, .skip 2 (.leaf [14, 6, 2, 14, 17, 6, 2, 14]))
        ]),
        (3, .skip 1 (.skip 2 (.leaf [14, 6, 3, 14, 14, 6, 3, 14]))),
        (4, .skip 1 (.skip 2 (.leaf [14, 6, 4, 14, 6, 4, 14]))),
        (5, .skip 1 (.skip 2 (.leaf [14, 6, 5, 14, 5, 14, 6, 5, 14]))),
        (8, .branch 1 [
          (1, .skip 2 (.leaf [14, 6, 8, 14, 8, 1, 8, 14])),
          (3, .skip 2 (.leaf [14, 6, 8, 14, 8, 3, 14])),
          (4, .skip 2 (.leaf [14, 6, 4, 14, 6, 8, 14])),
          (5, .skip 2 (.leaf [14, 6, 8, 14, 8, 5, 14])),
          (7, .skip 2 (.leaf [14, 6, 8, 14, 14, 7, 8, 14])),
          (9, .skip 2 (.leaf [14, 6, 8, 14, 8, 9, 14])),
          (10, .skip 2 (.leaf [14, 6, 8, 14, 10, 8, 14])),
          (11, .skip 2 (.leaf [14, 6, 8, 14, 8, 11, 14])),
          (13, .skip 2 (.leaf [14, 6, 8, 13, 6, 8, 14])),
          (15, .skip 2 (.leaf [14, 6, 8, 15, 6, 8, 14])),
          (16, .skip 2 (.leaf [14, 6, 8, 14, 16, 6, 8, 14])),
          (17, .skip 2 (.leaf [14, 6, 8, 14, 17, 6, 8, 14]))
        ]),
        (9, .skip 1 (.skip 2 (.leaf [14, 6, 9, 14, 9, 9, 14]))),
        (10, .skip 1 (.skip 2 (.leaf [14, 6, 10, 14, 6, 10, 14]))),
        (11, .skip 1 (.skip 2 (.leaf [14, 6, 11, 14, 11, 14, 6, 11, 14])))
      ]),
      (7, .branch 4 [
        (2, .skip 1 (.skip 2 (.leaf [14, 7, 2, 14, 14, 7, 2, 14]))),
        (3, .skip 1 (.skip 2 (.leaf [14, 7, 3, 7, 14, 7, 3, 14]))),
        (4, .skip 1 (.skip 2 (.leaf [14, 7, 4, 14, 7, 4, 4, 14]))),
        (5, .skip 1 (.skip 2 (.leaf [14, 7, 5, 14, 7, 5, 14]))),
        (8, .skip 1 (.skip 2 (.leaf [14, 7, 8, 14, 14, 7, 8, 14]))),
        (9, .skip 1 (.skip 2 (.leaf [14, 7, 9, 14, 9, 9, 14]))),
        (10, .skip 1 (.skip 2 (.leaf [14, 7, 10, 7, 14, 10, 10, 14]))),
        (11, .skip 1 (.skip 2 (.leaf [14, 7, 11, 14, 7, 11, 14])))
      ]),
      (8, .skip 4 (.branch 1 [
        (1, .skip 2 (.leaf [14, 8, 8, 14, 8, 1, 8, 14])),
        (3, .skip 2 (.leaf [14, 8, 8, 14, 8, 3, 14])),
        (4, .skip 2 (.leaf [14, 8, 4, 14, 8, 8, 14])),
        (5, .skip 2 (.leaf [14, 8, 8, 14, 8, 5, 14])),
        (7, .skip 2 (.leaf [14, 8, 8, 14, 14, 7, 8, 14])),
        (9, .skip 2 (.leaf [14, 8, 8, 14, 8, 9, 14])),
        (10, .skip 2 (.leaf [14, 8, 8, 14, 10, 8, 14])),
        (11, .skip 2 (.leaf [14, 8, 8, 14, 8, 11, 14])),
        (13, .skip 2 (.leaf [14, 8, 8, 13, 8, 8, 14])),
        (15, .skip 2 (.leaf [14, 8, 8, 15, 8, 8, 14])),
        (16, .skip 2 (.leaf [14, 8, 8, 14, 16, 8, 8, 14])),
        (17, .skip 2 (.leaf [14, 8, 8, 14, 17, 8, 8, 14]))
      ])),
      (9, .skip 4 (.skip 1 (.skip 2 (.leaf [14, 9, 9, 14, 9, 9, 14])))),
      (10, .skip 4 (.skip 1 (.skip 2 (.leaf [14, 10, 10, 10, 14, 10, 10, 14])))),
      (11, .skip 4 (.skip 1 (.skip 2 (.leaf [14, 11, 11, 14, 11, 14, 11, 11, 14]))))
    ]),
    (15, .branch 3 [
      (6, .branch 4 [
        (2, .skip 1 (.skip 2 (.leaf [15, 6, 2, 15, 6, 2, 15]))),
        (3, .skip 1 (.skip 2 (.leaf [15, 6, 3, 15, 6, 3, 3, 15]))),
        (4, .skip 1 (.skip 2 (.leaf [15, 6, 4, 15, 4, 6, 4, 15]))),
        (5, .skip 1 (.skip 2 (.leaf [15, 6, 5, 15, 15, 6, 5, 15]))),
        (8, .skip 1 (.skip 2 (.leaf [15, 6, 8, 15, 6, 8, 15]))),
        (9, .skip 1 (.skip 2 (.leaf [15, 6, 9, 15, 15, 9, 9, 15]))),
        (10, .skip 1 (.skip 2 (.leaf [15, 6, 10, 15, 10, 10, 15]))),
        (11, .skip 1 (.skip 2 (.leaf [15, 6, 11, 15, 15, 6, 11, 15])))
      ]),
      (7, .branch 4 [
        (2, .skip 1 (.skip 2 (.leaf [15, 7, 2, 15, 15, 15, 7, 2, 15]))),
        (3, .skip 1 (.skip 2 (.leaf [15, 7, 3, 15, 7, 3, 15]))),
        (4, .skip 1 (.skip 2 (.leaf [15, 7, 4, 15, 15, 7, 4, 15]))),
        (5, .skip 1 (.skip 2 (.leaf [15, 7, 5, 15, 5, 7, 5, 15]))),
        (8, .skip 1 (.skip 2 (.leaf [15, 7, 8, 15, 8, 8, 15]))),
        (9, .skip 1 (.skip 2 (.leaf [15, 7, 9, 15, 7, 9, 15]))),
        (10, .skip 1 (.skip 2 (.leaf [15, 7, 10, 15, 10, 10, 15]))),
        (11, .skip 1 (.skip 2 (.leaf [15, 7, 11, 15, 15, 11, 11, 15])))
      ]),
      (8, .skip 4 (.skip 1 (.skip 2 (.leaf [15, 8, 8, 15, 8, 8, 15])))),
      (9, .skip 4 (.skip 1 (.skip 2 (.leaf [15, 9, 9, 15, 15, 9, 9, 15])))),
      (10, .skip 4 (.skip 1 (.skip 2 (.leaf [15, 10, 10, 15, 10, 10, 15])))),
      (11, .skip 4 (.skip 1 (.skip 2 (.leaf [15, 11, 11, 15, 15, 11, 11, 15]))))
    ]),
    (16, .branch 3 [
      (6, .branch 4 [
        (2, .skip 1 (.skip 2 (.leaf [16, 6, 2, 16, 16, 6, 2, 16]))),
        (3, .skip 1 (.skip 2 (.leaf [16, 6, 3, 16, 3, 6, 3, 16]))),
        (4, .skip 1 (.skip 2 (.leaf [16, 6, 4, 16, 6, 4, 4, 16]))),
        (5, .skip 1 (.skip 2 (.leaf [16, 6, 5, 16, 6, 5, 16]))),
        (8, .skip 1 (.skip 2 (.leaf [16, 6, 8, 16, 16, 6, 8, 16]))),
        (9, .skip 1 (.skip 2 (.leaf [16, 6, 9, 16, 9, 9, 16]))),
        (10, .skip 1 (.skip 2 (.leaf [16, 6, 10, 16, 16, 10, 10, 16]))),
        (11, .skip 1 (.skip 2 (.leaf [16, 6, 11, 16, 6, 11, 16])))
      ]),
      (7, .branch 4 [
        (2, .skip 1 (.skip 2 (.leaf [16, 7, 2, 16, 2, 7, 2, 16]))),
        (3, .skip 1 (.skip 2 (.leaf [16, 7, 3, 16, 16, 7, 3, 16]))),
        (4, .skip 1 (.skip 2 (.leaf [16, 7, 4, 16, 7, 4, 16]))),
        (5, .skip 1 (.skip 2 (.leaf [16, 7, 5, 16, 16, 16, 7, 5, 16]))),
        (8, .skip 1 (.skip 2 (.leaf [16, 7, 8, 16, 16, 8, 8, 16]))),
        (9, .skip 1 (.skip 2 (.leaf [16, 7, 9, 16, 9, 9, 16]))),
        (10, .skip 1 (.skip 2 (.leaf [16, 7, 10, 16, 7, 10, 16]))),
        (11, .skip 1 (.skip 2 (.leaf [16, 7, 11, 16, 11, 11, 16])))
      ]),
      (8, .skip 4 (.skip 1 (.skip 2 (.leaf [16, 8, 8, 16, 16, 8, 8, 16])))),
      (9, .skip 4 (.skip 1 (.skip 2 (.leaf [16, 9, 9, 16, 9, 9, 16])))),
      (10, .skip 4 (.skip 1 (.skip 2 (.leaf [16, 10, 10, 16, 16, 10, 10, 16])))),
      (11, .skip 4 (.skip 1 (.skip 2 (.leaf [16, 11, 11, 16, 11, 11, 16]))))
    ]),
    (17, .branch 3 [
      (6, .branch 4 [
        (2, .skip 1 (.skip 2 (.leaf [17, 6, 2, 17, 2, 17, 6, 2, 17]))),
        (3, .skip 1 (.skip 2 (.leaf [17, 6, 3, 17, 6, 3, 17]))),
        (4, .skip 1 (.skip 2 (.leaf [17, 6, 4, 17, 17, 6, 4, 17]))),
        (5, .skip 1 (.branch 2 [
          (1, .leaf [17, 6, 5, 1, 17, 6, 5, 17]),
          (2, .leaf [17, 6, 2, 17, 6, 5, 17]),
          (3, .leaf [17, 6, 3, 17, 6, 5, 17]),
          (4, .leaf [17, 6, 5, 17, 17, 6, 4, 17]),
          (7, .leaf [17, 6, 5, 17, 17, 7, 5, 17]),
          (8, .leaf [17, 6, 5, 17, 8, 5, 17]),
          (9, .leaf [17, 6, 5, 17, 9, 5, 17]),
          (10, .leaf [17, 6, 5, 17, 10, 10, 17]),
          (13, .leaf [17, 6, 5, 13, 6, 5, 17]),
          (14, .leaf [17, 6, 5, 17, 14, 6, 5, 17]),
          (15, .leaf [17, 6, 5, 17, 15, 6, 5, 17]),
          (16, .leaf [17, 6, 5, 16, 6, 5, 17])
        ])),
        (8, .skip 1 (.skip 2 (.leaf [17, 6, 8, 17, 8, 17, 6, 8, 17]))),
        (9, .skip 1 (.skip 2 (.leaf [17, 6, 9, 17, 6, 9, 17]))),
        (10, .skip 1 (.skip 2 (.leaf [17, 6, 10, 17, 10, 10, 17]))),
        (11, .skip 1 (.branch 2 [
          (1, .leaf [17, 6, 11, 17, 11, 1, 11, 17]),
          (2, .leaf [17, 6, 11, 17, 11, 2, 17]),
          (3, .leaf [17, 6, 3, 17, 6, 11, 17]),
          (4, .leaf [17, 6, 11, 17, 11, 4, 17]),
          (7, .leaf [17, 6, 11, 17, 17, 7, 11, 17]),
          (8, .leaf [17, 6, 11, 17, 11, 8, 17]),
          (9, .leaf [17, 6, 11, 17, 9, 11, 17]),
          (10, .leaf [17, 6, 11, 17, 11, 10, 17]),
          (13, .leaf [17, 6, 11, 13, 6, 11, 17]),
          (14, .leaf [17, 6, 11, 17, 14, 6, 11, 17]),
          (15, .leaf [17, 6, 11, 17, 15, 6, 11, 17]),
          (16, .leaf [17, 6, 11, 16, 6, 11, 17])
        ]))
      ]),
      (7, .branch 4 [
        (2, .skip 1 (.skip 2 (.leaf [17, 7, 2, 17, 7, 2, 17]))),
        (3, .skip 1 (.skip 2 (.leaf [17, 7, 3, 17, 7, 3, 3, 17]))),
        (4, .skip 1 (.skip 2 (.leaf [17, 7, 4, 7, 17, 7, 4, 17]))),
        (5, .skip 1 (.skip 2 (.leaf [17, 7, 5, 17, 17, 7, 5, 17]))),
        (8, .skip 1 (.skip 2 (.leaf [17, 7, 8, 17, 7, 8, 17]))),
        (9, .skip 1 (.skip 2 (.leaf [17, 7, 9, 7, 17, 9, 9, 17]))),
        (10, .skip 1 (.skip 2 (.leaf [17, 7, 10, 17, 10, 10, 17]))),
        (11, .skip 1 (.skip 2 (.leaf [17, 7, 11, 17, 17, 7, 11, 17])))
      ]),
      (8, .skip 4 (.skip 1 (.skip 2 (.leaf [17, 8, 8, 17, 8, 17, 8, 8, 17])))),
      (9, .skip 4 (.skip 1 (.skip 2 (.leaf [17, 9, 9, 9, 17, 9, 9, 17])))),
      (10, .skip 4 (.skip 1 (.skip 2 (.leaf [17, 10, 10, 17, 10, 10, 17])))),
      (11, .skip 4 (.skip 1 (.branch 2 [
        (1, .leaf [17, 11, 11, 17, 11, 1, 11, 17]),
        (2, .leaf [17, 11, 11, 17, 11, 2, 17]),
        (3, .leaf [17, 11, 3, 17, 11, 11, 17]),
        (4, .leaf [17, 11, 11, 17, 11, 4, 17]),
        (7, .leaf [17, 11, 11, 17, 17, 7, 11, 17]),
        (8, .leaf [17, 11, 11, 17, 11, 8, 17]),
        (9, .leaf [17, 11, 11, 17, 9, 11, 17]),
        (10, .leaf [17, 11, 11, 17, 11, 10, 17]),
        (13, .leaf [17, 11, 11, 13, 11, 11, 17]),
        (14, .leaf [17, 11, 11, 17, 14, 11, 11, 17]),
        (15, .leaf [17, 11, 11, 17, 15, 11, 11, 17]),
        (16, .leaf [17, 11, 11, 16, 11, 11, 17])
      ])))
    ])
  ]

theorem theCertTree_valid : validTree [] theCertTree = true := by decide

/-- Every map in `U = G_0 ∪ N_0` appears as `uMap i` for some `i : Fin 18`. -/
lemma mem_U_iff_exists_idx (g : Fin 4 → Fin 4) :
    isInU g ↔ ∃ i : Fin 18, uMap i = g := by
  -- Both sides depend only on the 4 values `(g 0, g 1, g 2, g 3)`
  have hdec : ∀ (a b c d : Fin 4),
      (isInU (fun | 0 => a | 1 => b | 2 => c | 3 => d)) ↔
      (∃ i : Fin 18, uMap i 0 = a ∧ uMap i 1 = b ∧ uMap i 2 = c ∧ uMap i 3 = d) := by
    intro a b c d
    let f : Fin 4 → Fin 4 := fun | 0 => a | 1 => b | 2 => c | 3 => d
    have hbij : Function.Bijective f ↔
        a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
      rw [Fintype.bijective_iff_injective_and_card]
      simp only [and_true, Function.Injective]
      constructor
      · intro hinj
        refine ⟨fun h => by have := hinj (a₁ := 0) (a₂ := 1) h; simp at this,
          fun h => by have := hinj (a₁ := 0) (a₂ := 2) h; simp at this,
          fun h => by have := hinj (a₁ := 0) (a₂ := 3) h; simp at this,
          fun h => by have := hinj (a₁ := 1) (a₂ := 2) h; simp at this,
          fun h => by have := hinj (a₁ := 1) (a₂ := 3) h; simp at this,
          fun h => by have := hinj (a₁ := 2) (a₂ := 3) h; simp at this⟩
      · rintro ⟨h01, h02, h03, h12, h13, h23⟩ x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [f]
    have himg : Finset.univ.image f = {1, 2, 3} ↔
        ({a, b, c, d} : Finset (Fin 4)) = {1, 2, 3} := by
      have : Finset.univ.image f = {a, b, c, d} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨s, rfl⟩; fin_cases s <;> simp [f]
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, rfl⟩
          · exact ⟨2, rfl⟩
          · exact ⟨3, rfl⟩
      rw [this]
    change isInU f ↔ _
    rw [isInU, isG0, isN0, hbij, himg]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  have hfun : g = (fun | 0 => g 0 | 1 => g 1 | 2 => g 2 | 3 => g 3) := by
    funext s; fin_cases s <;> rfl
  rw [hfun, hdec (g 0) (g 1) (g 2) (g 3)]
  constructor
  · rintro ⟨i, h0, h1, h2, h3⟩
    exact ⟨i, by funext s; fin_cases s <;> assumption⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, congrFun hi 0, congrFun hi 1, congrFun hi 2, congrFun hi 3⟩

/-- If a channel with letters in `U` is synchronizing, then for each `m : Fin 5` some letter
    index `i : Fin 18` used by the channel lies outside `M_m`. -/
lemma sync_hits_compl_M {k : ℕ} (f : Fin 4 → Fin k → Fin 4)
    (idx : Fin k → Fin 18) (hidx : ∀ x s, f s x = uMap (idx x) s)
    (hsync : ∃ w : List (Fin k), IsResetSequence f w) :
    ∀ m : Fin 5, ∃ i : Fin 18, (∃ x : Fin k, idx x = i) ∧ inM m i = false := by
  intro m
  by_contra h
  push_neg at h
  have hall : ∀ x : Fin k, inM m (idx x) = true := by
    intro x
    have := h (idx x) ⟨x, rfl⟩
    cases hval : inM m (idx x)
    · exact absurd hval this
    · rfl
  obtain ⟨w, hw⟩ := hsync
  fin_cases m
  · -- `M_1`: every letter is a bijection (`idx x < 12`)
    have hinj : ∀ x : Fin k, Function.Injective (fun s => f s x) := by
      intro x
      have hlt : (idx x).1 < 12 := by simpa [inM] using hall x
      have hbi : Function.Injective (uMap (idx x)) := by
        have : ∀ i : Fin 18, i.1 < 12 → Function.Injective (uMap i) := by decide
        exact this (idx x) hlt
      intro s t hst
      apply hbi
      rw [← hidx, ← hidx]; exact hst
    have hfold : ∀ (u : List (Fin k)) s t, u.foldl f s = u.foldl f t → s = t := by
      intro u
      induction u with
      | nil => intro s t hst; simpa using hst
      | cons a u ih => intro s t hst; exact hinj a (ih _ _ hst)
    have := hfold w 0 1 (hw 0 1)
    exact absurd this (by decide)
  · -- `M_2`: every letter fixes `3` and maps `{0, 1, 2}` into `{0, 1, 2}`
    have h3 : ∀ (u : List (Fin k)), u.foldl f 3 = 3 := by
      intro u
      induction u with
      | nil => rfl
      | cons a u ih =>
        simp only [List.foldl_cons]
        have ha : f 3 a = 3 := by
          rw [hidx]
          have := hall a
          simp only [inM, Bool.and_eq_true, beq_iff_eq] at this
          exact this.1.1.1
        rw [ha]; exact ih
    have hnot3 : ∀ (u : List (Fin k)) (s : Fin 4), s ≠ 3 → u.foldl f s ≠ 3 := by
      intro u
      induction u with
      | nil => intro s hs; exact hs
      | cons a u ih =>
        intro s hs
        simp only [List.foldl_cons]
        apply ih
        rw [hidx]
        have := hall a
        simp only [inM, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
        fin_cases s
        · exact this.1.1.2
        · exact this.1.2
        · exact this.2
        · exact absurd rfl hs
    have h0 := hnot3 w 0 (by decide)
    rw [hw 0 3, h3 w] at h0
    exact h0 rfl
  · -- `M_3`: every letter fixes `2` and maps `{0, 1, 3}` into `{0, 1, 3}`
    have h2 : ∀ (u : List (Fin k)), u.foldl f 2 = 2 := by
      intro u
      induction u with
      | nil => rfl
      | cons a u ih =>
        simp only [List.foldl_cons]
        have ha : f 2 a = 2 := by
          rw [hidx]
          have := hall a
          simp only [inM, Bool.and_eq_true, beq_iff_eq] at this
          exact this.1.1.1
        rw [ha]; exact ih
    have hnot2 : ∀ (u : List (Fin k)) (s : Fin 4), s ≠ 2 → u.foldl f s ≠ 2 := by
      intro u
      induction u with
      | nil => intro s hs; exact hs
      | cons a u ih =>
        intro s hs
        simp only [List.foldl_cons]
        apply ih
        rw [hidx]
        have := hall a
        simp only [inM, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
        fin_cases s
        · exact this.1.1.2
        · exact this.1.2
        · exact absurd rfl hs
        · exact this.2
    have h0 := hnot2 w 0 (by decide)
    rw [hw 0 2, h2 w] at h0
    exact h0 rfl
  · -- `M_4`: every letter maps `{1, 2, 3}` bijectively onto `{1, 2, 3}`
    have hstep : ∀ (x : Fin k) (s t : Fin 4), s ≠ 0 → t ≠ 0 →
        f s x ≠ 0 ∧ (f s x = f t x → s = t) := by
      intro x s t hs ht
      rw [hidx, hidx]
      have hcheck : ∀ i : Fin 18, inM 3 i = true →
          ∀ s t : Fin 4, s ≠ 0 → t ≠ 0 → uMap i s ≠ 0 ∧ (uMap i s = uMap i t → s = t) := by
        decide
      exact hcheck (idx x) (hall x) s t hs ht
    have hfold : ∀ (u : List (Fin k)) (s t : Fin 4), s ≠ 0 → t ≠ 0 →
        u.foldl f s = u.foldl f t → s = t := by
      intro u
      induction u with
      | nil => intro s t _ _ hst; simpa using hst
      | cons a u ih =>
        intro s t hs ht hst
        simp only [List.foldl_cons] at hst
        have hs' := (hstep a s t hs ht).1
        have ht' := (hstep a t s ht hs).1
        exact (hstep a s t hs ht).2 (ih _ _ hs' ht' hst)
    have := hfold w 1 2 (by decide) (by decide) (hw 1 2)
    exact absurd this (by decide)
  · -- `M_5`: every letter preserves the family `{{1, 2, 3}, {0, 2, 3}}` as subsets of `imgSet`
    have hstep : ∀ (x : Fin k) (S : Finset (Fin 4)),
        (S = {1, 2, 3} ∨ S = {0, 2, 3}) →
        S.image (fun s => f s x) = {1, 2, 3} ∨ S.image (fun s => f s x) = {0, 2, 3} := by
      intro x S hS
      have hcheck : ∀ i : Fin 18, inM 4 i = true →
          (Finset.image (uMap i) {1, 2, 3} = {1, 2, 3} ∨ Finset.image (uMap i) {1, 2, 3} = {0, 2, 3}) ∧
          (Finset.image (uMap i) {0, 2, 3} = {1, 2, 3} ∨ Finset.image (uMap i) {0, 2, 3} = {0, 2, 3}) := by
        decide
      have hc := hcheck (idx x) (hall x)
      have hEq : S.image (fun s => f s x) = S.image (uMap (idx x)) := by
        ext q; simp [hidx]
      rw [hEq]
      rcases hS with rfl | rfl
      · exact hc.1
      · exact hc.2
    have hfold : ∀ (u : List (Fin k)) (S : Finset (Fin 4)),
        (S = {1, 2, 3} ∨ S = {0, 2, 3}) →
        S.image (fun s => u.foldl f s) = {1, 2, 3} ∨ S.image (fun s => u.foldl f s) = {0, 2, 3} := by
      intro u
      induction u with
      | nil => intro S hS; simpa using hS
      | cons a u ih =>
        intro S hS
        have h1 : S.image (fun s => (a :: u).foldl f s) =
            (S.image (fun s => f s a)).image (fun s => u.foldl f s) := by
          ext q; simp [List.foldl_cons]
        rw [h1]
        exact ih _ (hstep a S hS)
    have hres := hfold w {1, 2, 3} (Or.inl rfl)
    have hcard : (({1, 2, 3} : Finset (Fin 4)).image (fun s => w.foldl f s)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rcases Finset.mem_image.mp ha with ⟨s, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨t, _, rfl⟩
      exact hw s t
    rcases hres with hEq | hEq <;> (rw [hEq] at hcard; exact absurd hcard (by decide))

/-- **Certified Four-State Bound Inside `U`:** every synchronizing 4-state channel whose letter
    maps lie in `U = G_0 ∪ N_0` admits a reset sequence of length at most `9`. -/
theorem exists_reset_le_nine_of_in_U {k : ℕ} (f : Fin 4 → Fin k → Fin 4)
    (hU : ∀ x : Fin k, isInU (fun s => f s x))
    (hsync : ∃ w : List (Fin k), IsResetSequence f w) :
    ∃ w : List (Fin k), IsResetSequence f w ∧ w.length ≤ 9 := by
  classical
  have hidx_ex : ∀ x : Fin k, ∃ i : Fin 18, uMap i = (fun s => f s x) := fun x =>
    (mem_U_iff_exists_idx _).mp (hU x)
  let idx : Fin k → Fin 18 := fun x => Classical.choose (hidx_ex x)
  have hidx : ∀ x s, f s x = uMap (idx x) s := fun x s =>
    (congrFun (Classical.choose_spec (hidx_ex x)) s).symm
  have hHit := sync_hits_compl_M f idx hidx hsync
  obtain ⟨wU, hlen, hmem, hres⟩ :=
    validTree_sound (fun i => ∃ x : Fin k, idx x = i) hHit [] (fun _ h => by cases h)
      theCertTree theCertTree_valid
  -- Lift each `i ∈ wU` back to a letter `x : Fin k` with `idx x = i`
  have hlift : ∀ (l : List (Fin 18)), (∀ i ∈ l, ∃ x : Fin k, idx x = i) →
      ∃ w : List (Fin k), w.length = l.length ∧ ∀ s, w.foldl f s = evalU l s := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl, fun _ => rfl⟩
    | cons i l ih =>
      intro hl
      obtain ⟨x, hx⟩ := hl i (List.mem_cons_self)
      obtain ⟨w', hwlen, hweval⟩ := ih (fun j hj => hl j (List.mem_cons_of_mem i hj))
      refine ⟨x :: w', by simp [hwlen], fun s => ?_⟩
      simp only [List.foldl_cons, evalU, hidx x s, hx]
      exact hweval (uMap i s)
  obtain ⟨w, hwlen, hweval⟩ := hlift wU hmem
  refine ⟨w, ?_, by omega⟩
  intro s t
  rw [hweval s, hweval t]
  exact isResetUBool_sound wU hres s t

end InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.FourStateCert
