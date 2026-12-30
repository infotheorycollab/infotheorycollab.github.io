import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedWork

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators

open InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed


variable {A I : Type} [Fintype A] [Fintype I] {m : ℕ}

def pickMeter (f : A → ℕ) (z : A) : List A → A × ℕ
  | [] => (z,0)
  | a::l =>
    let u := pickMeter f (if f a < f z then a else z) l
    (u.1,2+u.2)

lemma pick_meter (f : A → ℕ) (z : A) (l : List A) :
    pickMeter f z l = (pick f z l,2*l.length) := by
  induction l generalizing z with
  | nil => simp [pick,pickMeter]
  | cons a l ih =>
    rw [pickMeter,ih,pick,List.length_cons]
    simp [Nat.mul_add,add_comm]

def sweepMeter (T : Tests m I A) (z : A) (l : List A) :
    ℕ → (Fin m → A) × ℕ
  | 0 => (fun _ => z,0)
  | k+1 =>
    let r := sweepMeter T z l k
    if h : k < m then
      let j := (⟨k,h⟩ : Fin m)
      let u := pickMeter (fun a => score T (Function.update r.1 j a) (k+1)) z l
      (Function.update r.1 j u.1,r.2+u.2)
    else r

lemma sweep_meter (T : Tests m I A) (z : A) (l : List A) {k : ℕ} (hk : k ≤ m) :
    sweepMeter T z l k = (sweep T z l k,2*k*l.length) := by
  induction k with
  | zero => simp [sweepMeter,sweep]
  | succ k ih =>
    have h : k < m := hk
    rw [sweepMeter,sweep]
    simp only [ih h.le,dite_eq_left h,pick_meter,step]
    congr 1
    ring

/-- Instrument the sweep and bound the total number of elementary row tests
using an exhaustive count even when the count can be precomputed. -/
theorem metered {a N J : ℕ} {K : Type} [Fintype K] (P : K → Pass a m)
    (rows : List (BitVector a)) (hl : rows.Nodup) (ha : a ≤ m) (hN : 2^m ≤ N) :
    let run := sweepMeter (system (family P J)) 0 rows m
    encoder run.1 = construct P J rows ∧
      run.2 * Fintype.card (Index P J) * (m+2^a) ≤
        4 * (1+Fintype.card K) * N^(2*J+4) := by
  dsimp only
  rw [sweep_meter _ _ _ le_rfl]
  exact ⟨rfl,check_bound P rows hl ha hN⟩


open Lean in
run_cmd do
  for n in #[``pick_meter, ``sweep_meter, ``metered] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Nested
end
