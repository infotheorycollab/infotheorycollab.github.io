import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.Work
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeMesh
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.BuildMarkov
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.NestedSize

/-! One call to the projected-list decoder. Count one unit per local
distance test, outer recovery call, or candidate residual subtraction. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Work
open Decode Finset Nested InfoTheory.PaperProofs.CssStabilizerGvBarriers
open scoped Classical

variable {a m N b w s H K W L D : ℕ} {C U A I : Type} {p : ℝ} {G : Inner a m}

def Measured (T : Tree G p b N L U) (s H W : ℕ) (run : Received m N → Run U) : Prop :=
  ∀ y, (run y).1 = T.decode y ∧ Trace H W s (run y)

theorem start (p : ℝ) (G : Inner a m) (N H W : ℕ) :
    Measured (Decode.empty G p N) 0 H W (fun _ => ({()},0)) :=
  fun _ => ⟨rfl,Trace.leaf () 0 (Nat.zero_le _)⟩

def scans (a k N D : ℕ) :=
  D*(N*(initial a k : Set (BitVector a)).toFinset.card + 1)

theorem scans_eq (ha : b ≤ a) (N D : ℕ) :
    scans a b N D = D*(N*2^b+1) := by
  rw [scans,subspace_card,prefix_rank ha]

def advance (G : Inner a m) (b D : ℕ) (E : A ≃ BitVector w) (X : C → Fin N → A)
    (S : Received m N → Finset C) (run : Received m N → Run U)
    (y : Received m N) : Run (C × U) :=
  step (S y) (fun x => run (residual E X G b x y)) (scans a (b+w) N D + (S y).card)

variable {run : Received m N → Run U}

theorem next_level (T : Tree G p b N L U) (E : A ≃ BitVector w) (X : C → Fin N → A)
    (S : Received m N → Finset C) (T' : Tree G p (b+w) N K (C × U))
    (ht : ∀ y, T'.decode y = attach (S y) fun x => T.decode (residual E X G b x y))
    (hs : ∀ y, (S y).card ≤ H) (ha : b+w ≤ a) (hm : a ≤ m)
    (hw : D*(N*2^m+1)+H ≤ W) (h : Measured T s H W run) :
    Measured T' (s+1) H W (advance G b D E X S run) := by
  intro y
  have hr (z : Received m N) := (h z).1
  let charge := scans a (b+w) N D + (S y).card
  have hc : charge ≤ W := by
    unfold charge
    rw [scans_eq ha]
    exact le_trans (Nat.add_le_add (Nat.mul_le_mul_left _
      (Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (ha.trans hm)))
        le_rfl)) (hs y)) hw
  refine ⟨?_,Trace.branch _ _ _ hc (hs y) (fun x _ => (h _).2)⟩
  rw [ht]
  simp only [advance,step,hr]

theorem execute {T : Tree G p b N L U} (h : Measured T s H W run) (y : Received m N)
    {u v n : ℕ} (hw : W ≤ n^u) (hh : H+1 ≤ n^v) :
    (run y).1 = T.decode y ∧ (run y).2 ≤ (s+1)*n^(u+v*s) :=
  ⟨(h y).1,polynomial (h y).2 hw hh⟩

theorem single_scan {d n : ℕ} (hN : N ≤ n) (hm : 2^m ≤ n^d) (D : ℕ) :
    D*(N*2^m+1) ≤ D*(n^(d+1)+1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul hN hm) le_rfl)

variable [DecidableEq A] (T : Tree G p b N L U) (E : A ≃ BitVector w) (X : C → Fin N → A)

theorem fixed {t r : ℝ} (ha : b+w ≤ a) (hm : 0 < m) (ht : 0 < t) (hr : p ≤ (1-r)*t)
    (hX : Function.Injective X) (ℓ : ℕ)
    (R : Recovery X (fun _ : Unit => ℓ) (fun _ => ⌈r*N⌉₊) H)
    (hl : ∀ (y : Received m N) i, (lists G b E t y i).card ≤ ℓ)
    (hm' : a ≤ m) (hw : 1*(N*2^m+1)+H ≤ W) (h : Measured T s H W run) :
    Measured (Build.stage T E X ha hm ht hr hX ℓ R hl) (s+1) H W
      (advance G b 1 E X (fun y => R.run () (lists G b E t y)) run) :=
  next_level T E X _ _ (fun _ => rfl) (fun y => R.bound () _ (hl y)) ha hm' hw h

theorem multi (P : Mesh.Piece p) {ℓ g : Fin P.scheme.n → ℕ} (R : Recovery X ℓ g K)
    (ha : b+w ≤ a) (hm : 0 < m) (hn : 0 < N)
    (hX : Function.Injective X) (hg : ∀ j, g j ≤ P.g N j)
    (hl : ∀ j (y : Received m N) i, (lists G b E (P.t j) y i).card ≤ ℓ j)
    (hm' : a ≤ m) (hw : P.scheme.n*(N*2^m+1)+H ≤ W) (hc : P.scheme.n*K ≤ H)
    (h : Measured T s H W run) :
    Measured (Decode.stage T E X P R ha hm hn hX hg hl) (s+1) H W
      (advance G b P.scheme.n E X (Decode.union E X R P.t G b) run) := by
  refine next_level T E X _ _ (fun _ => rfl) ?_ ha hm' hw h
  intro y
  exact (union_bound E X R P.t hl y).trans (by simpa using hc)

open Lean in
run_cmd do
  for n in #[``Measured, ``start, ``scans, ``scans_eq, ``advance,
      ``next_level, ``execute, ``single_scan, ``fixed, ``multi] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Work
end
