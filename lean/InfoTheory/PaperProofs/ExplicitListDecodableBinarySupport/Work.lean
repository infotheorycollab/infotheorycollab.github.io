import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeJoin
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildLength

/-! Counting work along the successive decoder. Charges count the operations
chosen by the caller, e.g. local distance tests, outer calls and residual
updates. No assumptions about the running time of a black-box oracle. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Work
open Decode Finset InfoTheory.PaperProofs.CssStabilizerGvBarriers
open scoped Classical

variable {a m N b w s H K W L : ℕ} {C U A : Type} {p : ℝ} {G : Inner a m}

abbrev Run (C : Type) := Finset C × ℕ

def step (S : Finset C) (next : C → Run U) (charge : ℕ) : Run (C × U) :=
  (attach S (fun x => (next x).1), charge + ∑ x ∈ S, (next x).2)

theorem faithful (T : Tree G p b N L U) (E : A ≃ BitVector w) (X : C → Fin N → A)
    (ha : b+w ≤ a) (hX : Function.Injective X) (row : Received m N → Finset C)
    (hb : ∀ y, (row y).card ≤ H)
    (hc : ∀ z y, Close G p (combine T E X z) y → z.1 ∈ row y)
    (run : Received m N → Run U) (hr : ∀ y, (run y).1 = T.decode y)
    (y : Received m N) (charge : ℕ) :
    (step (row y) (fun x => run (residual E X G b x y)) charge).1 =
      (Decode.join T E X ha hX row hb hc).decode y := by
  simp only [step, hr, Decode.join]

/-- An actual execution. The base costs at most W, and each stage pays
at most W before processing its distinct surviving row candidates. -/
inductive Trace (H W : ℕ) : ℕ → {C : Type} → Run C → Prop
  | leaf {C : Type} (x : C) (c : ℕ) (hc : c ≤ W) : Trace H W 0 ({x},c)
  | branch {s : ℕ} {C U : Type} (S : Finset C) (next : C → Run U)
      (c : ℕ) (hc : c ≤ W) (hs : S.card ≤ H)
      (ht : ∀ x ∈ S, Trace H W s (next x)) : Trace H W (s+1) (step S next c)

theorem budget {r : Run C} (h : Trace H W s r) :
    r.1.card ≤ H^s ∧ r.2 ≤ (s+1)*W*(H+1)^s := by
  induction h with
  | leaf x c hc => simp [hc]
  | @branch s C U S next c hc hs ht ih =>
    constructor
    · rw [pow_succ']
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _x ∈ S, H^s := sum_le_sum fun x hx => card_image_le.trans (ih x hx).1
        _ = S.card * H^s := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hs
    · change c + ∑ x ∈ S, (next x).2 ≤ _
      have hw : W ≤ W * (H+1)^s := Nat.le_mul_of_pos_right W (by positivity)
      calc
        _ ≤ W * (H+1)^s + ∑ _x ∈ S, (s+1)*W*(H+1)^s :=
          Nat.add_le_add (hc.trans hw) (sum_le_sum fun x hx => (ih x hx).2)
        _ = W * (H+1)^s + S.card * ((s+1)*W*(H+1)^s) := by simp
        _ ≤ W * (H+1)^s + H * ((s+1)*W*(H+1)^s) :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
        _ ≤ _ := by rw [pow_succ (H+1) s]; nlinarith [Nat.zero_le (s*W*(H+1)^s), Nat.zero_le (H*W*(H+1)^s)]

theorem polynomial {r : Run C} {u v n : ℕ} (h : Trace H W s r)
    (hw : W ≤ n^u) (hh : H+1 ≤ n^v) :
    r.2 ≤ (s+1)*n^(u+v*s) := by
  rw [pow_add,pow_mul,← mul_assoc]
  exact (budget h).2.trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hw) (Nat.pow_le_pow_left hh _))

/-- Binary length schedule. The output-row selector and the affine
candidate search both use polynomials in the padded block length. -/
theorem widths {n : ℕ} (hn : 0 < n) (M J w : ℕ) :
    (2^(M*Build.bits n))^(2*J+4) ≤ (2*n)^(M*(2*J+4)) ∧
    (2^Build.bits n)^(w-1) ≤ (2*n)^(w-1) := by
  have h := (Build.field_bounds hn).2.2
  rw [mul_comm M (Build.bits n), pow_mul, pow_mul (2*n)]
  exact ⟨Nat.pow_le_pow_left (Nat.pow_le_pow_left h _) _,Nat.pow_le_pow_left h _⟩

open Lean in
run_cmd do
  for n in #[``Run, ``step, ``faithful, ``Trace, ``budget,
      ``polynomial, ``widths] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Work
end
