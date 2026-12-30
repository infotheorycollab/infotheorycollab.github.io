import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.Indices

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/-- Finite expectations as positive normalized linear forms. -/
structure Law (α : Type) where
  avg : (α → ℝ) → ℝ
  const : ∀ c, avg (fun _ => c) = c
  add : ∀ f g, avg (fun x => f x + g x) = avg f + avg g
  scale : ∀ (a : ℝ) f, avg (fun x => a * f x) = a * avg f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → avg f ≤ avg g

variable {α β : Type}

def Law.weighted [Fintype α] (p : α → ℝ) (hp : ∀ x, 0 ≤ p x)
    (hs : ∑ x, p x = 1) : Law α where
  avg f := ∑ x, p x * f x
  const c := by rw [← sum_mul,hs,one_mul]
  add f g := by simp [mul_add,sum_add_distrib]
  scale a f := by
    rw [mul_sum]; apply sum_congr rfl; intros; ring
  mono h := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (h x) (hp x))

def Law.uniform (A : Finset α) (ha : A.Nonempty) : Law α where
  avg f := (∑ x ∈ A, f x) / A.card
  const c := by
    have hc : (0:ℝ) < A.card := Nat.cast_pos.mpr ha.card_pos
    rw [sum_const,nsmul_eq_mul]; field_simp
  add f g := by rw [sum_add_distrib,add_div]
  scale a f := by rw [← mul_sum,mul_div_assoc]
  mono h := div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

def Law.bind (P : Law α) (Q : α → Law β) : Law β where
  avg f := P.avg (fun x => (Q x).avg f)
  const c := by simp only [Law.const]
  add f g := by simp only [Law.add]
  scale a f := by simp only [Law.scale]
  mono h := P.mono (fun x => (Q x).mono h)

def Law.map (P : Law α) (g : α → β) : Law β where
  avg f := P.avg (fun x => f (g x))
  const c := P.const c
  add f h := P.add _ _
  scale a f := P.scale _ _
  mono h := P.mono (fun _ => h _)

lemma Law.congr (P : Law α) {f g : α → ℝ} (h : ∀ x, f x = g x) : P.avg f = P.avg g :=
  congrArg _ (funext h)

lemma Law.neg (P : Law α) (f : α → ℝ) :
    P.avg (fun x => -f x) = -P.avg f := by simpa using P.scale (-1) f

lemma Law.sub (P : Law α) (f g : α → ℝ) :
    P.avg (fun x => f x - g x) = P.avg f - P.avg g := by
  simp only [sub_eq_add_neg,Law.add,Law.neg]

lemma Law.mul (P : Law α) (f : α → ℝ) (c : ℝ) :
    P.avg (fun x => f x * c) = P.avg f * c := by
  simp_rw [mul_comm _ c]; rw [P.scale]

lemma Law.div (P : Law α) (f : α → ℝ) (c : ℝ) :
    P.avg (fun x => f x / c) = P.avg f / c := by
  simp only [div_eq_mul_inv, Law.mul]

lemma Law.sum (P : Law α) (s : Finset β) (f : α → β → ℝ) :
    P.avg (fun x => ∑ j ∈ s, f x j) = ∑ j ∈ s, P.avg (fun x => f x j) := by
  induction s using Finset.induction_on with
  | empty => simp [P.const]
  | @insert j s hj ih => simp only [sum_insert hj, Law.add, ih]

lemma Law.le (P : Law α) {f : α → ℝ} {r : ℝ} (h : ∀ x, f x ≤ r) : P.avg f ≤ r :=
  (P.mono (g := fun _ => r) h).trans_eq (P.const r)

lemma Law.ge (P : Law α) {f : α → ℝ} {r : ℝ} (h : ∀ x, r ≤ f x) : r ≤ P.avg f :=
  (P.const r).symm.trans_le (P.mono (f := fun _ => r) h)

lemma Law.bound (P : Law α) {f : α → ℝ} {r : ℝ} (h : ∀ x, |f x| ≤ r) : |P.avg f| ≤ r :=
  abs_le.mpr ⟨P.ge (fun x => (abs_le.mp (h x)).1), P.le (fun x => (abs_le.mp (h x)).2)⟩

open Lean in
run_cmd do
  for nm in #[``Law.congr, ``Law.neg, ``Law.sub, ``Law.mul, ``Law.div, ``Law.sum, ``Law.le, ``Law.ge, ``Law.bound] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
