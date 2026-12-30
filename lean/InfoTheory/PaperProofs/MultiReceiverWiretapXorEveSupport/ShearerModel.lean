import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.ShearerCondition
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Bounds

/-! Computing the information scores for deterministic channels and observed random views. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
open Bridge

variable {Ω A B C D G : Type} [Fintype Ω] [Fintype A] [Fintype B] [Fintype C]
  [Fintype D] [Fintype G] {n : ℕ}

variable {S U X Y Z : Type} [Fintype S] [Fintype U] [Fintype X] [Fintype Y] [Fintype Z]

open scoped Classical

def pack (u : Ω → U) (a : Ω → A) (b : Ω → B) (x : Ω → X) (w : Ω) :=
  ((), u w, a w, b w, x w)

def simpleAux (P : ProbDist Ω) (u : Ω → U) (a : Ω → A) (b : Ω → B) (x : Ω → X) :
    Aux X where
  Q := Unit
  U := U
  A := A
  B := B
  law := P.map (pack u a b x)

def viewChannel (p : ProbDist S) (v : S → X → Z) : DMC X (S × Z) where
  trans t := (p.map fun s => (s,v s t)).pmf
  nonneg t := (p.map fun s => (s,v s t)).nonneg
  sum_one t := (p.map fun s => (s,v s t)).sum_one

def detChannel (f : X → Y) : DMC X Y where
  trans t y := if f t = y then 1 else 0
  nonneg _ _ := by split <;> norm_num
  sum_one _ := by simp

theorem law_ext {P Q : ProbDist A} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q
  cases funext h
  rfl

theorem joint_model (p : ProbDist S) (v : S → X → Z) (W : DMC X Z)
    (hw : ∀ t, W.trans t = (p.map fun s => v s t).pmf)
    (P : ProbDist Ω) (u : Ω → U) (a : Ω → A) (b : Ω → B) (x : Ω → X) :
    (simpleAux P u a b x).joint W =
      (P.prod p).map fun w => (pack u a b x w.1, v w.2 (x w.1)) := by
  apply law_ext
  rintro ⟨d,z⟩
  change (P.map (pack u a b x)).pmf d * W.trans d.2.2.2.2 z = _
  rw [hw]
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, Prod.mk.injEq]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  by_cases h : pack u a b x w = d
  · subst d
    by_cases g : v s (x w) = z
    · subst z
      simp [pack]
      exact (if_pos rfl).symm
    · have k : (pack u a b x w, v s (x w)) ≠ (pack u a b x w, z) :=
        fun e => g (congrArg Prod.snd e)
      simp only [↓reduceIte, k]
      simp [pack,g]
      exact (if_neg (fun e => g (congrArg Prod.snd e))).symm
  · simp only [h, ↓reduceIte, zero_mul]
    split
    next e => exact (h (congrArg Prod.fst e)).elim
    next => rfl

theorem joint_det (f : X → Y) (P : ProbDist Ω) (u : Ω → U) (a : Ω → A)
    (b : Ω → B) (x : Ω → X) :
    (simpleAux P u a b x).joint (detChannel f) =
      P.map fun w => (pack u a b x w, f (x w)) := by
  apply law_ext
  rintro ⟨d,z⟩
  change (P.map (pack u a b x)).pmf d * (detChannel f).trans d.2.2.2.2 z = _
  simp only [ProbDist.map, detChannel, Prod.mk.injEq, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : pack u a b x w = d
  · subst d
    by_cases g : f (x w) = z
    · subst z
      simp [pack]
      exact (if_pos rfl).symm
    · have k : (pack u a b x w, f (x w)) ≠ (pack u a b x w, z) :=
        fun e => g (congrArg Prod.snd e)
      simp only [↓reduceIte, k]
      simp [pack,g]
      exact (if_neg (fun e => g (congrArg Prod.snd e))).symm
  · simp only [h, ↓reduceIte, zero_mul]
    split
    next e => exact (h (congrArg Prod.fst e)).elim
    next => rfl

def liftRV (S : Type) (a : Ω → A) (w : Ω × S) := a w.1
def tag (f : S → Ω → A) (w : Ω × S) := (f w.2 w.1,w.2)

theorem H_lift (P : ProbDist Ω) (p : ProbDist S) (a : Ω → A) :
    H (P.prod p) (liftRV S a) = H P a := by
  unfold H
  congr 1
  apply law_ext
  intro z
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type, liftRV]
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : a w = z <;> simp [h, ← Finset.mul_sum, p.sum_one]

theorem H_tag (P : ProbDist Ω) (p : ProbDist S) (f : S → Ω → A) :
    H (P.prod p) (tag f) = (∑ s, p.pmf s * H P (f s)) + shannonEntropy p := by
  have eq : ∀ z s, ((P.prod p).map (tag f)).pmf (z,s) = p.pmf s * (P.map (f s)).pmf z := by
    intro z s
    simp only [ProbDist.map, ProbDist.prod, tag, Fintype.sum_prod_type, Prod.mk.injEq]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [Finset.sum_eq_single s]
    · simp [mul_comm, mul_ite, ite_mul]
    · intro t _ h; simp [h]
    · simp
  unfold H shannonEntropy
  rw [Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  simp_rw [eq, negPLogP_mul (p.nonneg s) ((P.map (f s)).nonneg _)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ProbDist.sum_one, one_mul]

theorem given_tag (P : ProbDist Ω) (p : ProbDist S) (a : Ω → A) (f : S → Ω → B) :
    given (P.prod p) (liftRV S a) (tag f) = ∑ s, p.pmf s * given P a (f s) := by
  have e : H (P.prod p) (pair (liftRV S a) (tag f)) =
      H (P.prod p) (tag fun s => pair a (f s)) := by
    apply H_eq
    simp [pair, liftRV, tag, and_assoc]
  simp only [given, e, H_tag, mul_sub, Finset.sum_sub_distrib]
  ring

run_cmd do
  for result in #[``law_ext, ``joint_model, ``joint_det, ``H_lift, ``H_tag, ``given_tag] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Shearer
