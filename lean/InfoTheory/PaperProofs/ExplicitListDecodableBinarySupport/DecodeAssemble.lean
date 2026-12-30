import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodePackage

/-! Assemble all rows in decreasing order, tracking the exact number
of messages and the product of list bounds. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open InfoTheory.PaperProofs.CssStabilizerGvBarriers Mesh
open scoped Classical

variable {a J m N : ℕ} {p z δ : ℝ} {e : ℚ} {L : List (Piece p)}
    {G : Inner a m} {B H : Piece p → ℕ}

def volume (L : List (Piece p)) (B : Piece p → ℕ) := (L.map B).prod
def bound (L : List (Piece p)) (H : Piece p → ℕ) :=
  (L.map (fun D => D.scheme.n * H D)).prod

def Built (G : Inner a m) (p : ℝ) (b N B H : ℕ) : Prop :=
  ∃ (C : Type) (fc : Fintype C), @Fintype.card C fc = B ∧ Nonempty (Tree G p b N H C)

theorem assemble (d : Design p L e z) (hm : 0 < m) (hn : 0 < N)
    (hb : ∀ D ∈ L, dim m D.e ≤ a)
    (hl : ∀ D ∈ L, Local G J δ D)
    (hs : ∀ D ∈ L, Available D δ J m N (B D) (H D)) :
    Built G p (dim m e) N (volume L B) (bound L H) := by
  induction d with
  | nil =>
    refine ⟨Unit,inferInstance,by simp [volume],?_⟩
    simpa [bound,dim] using (show Nonempty (Tree G p 0 N 1 Unit) from ⟨empty _ _ _⟩)
  | @cons L b z h D hD ih =>
    subst b
    obtain ⟨U,fu,hU,⟨T⟩⟩ := ih (fun x hx => hb x (List.mem_cons_of_mem _ hx))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    obtain ⟨A,C,fc,E,X,g,hC,hX,hg,⟨R⟩⟩ := hs D (by simp)
    have ha : dim m D.b + span m D ≤ a := (dim_span m D).le.trans (hb D (by simp))
    have he (j : Fin D.scheme.n) (y : Received m N) (i : Fin N) :
        (lists G (dim m D.b) E (D.t j) y i).card ≤ D.cap m (dim m D.e) J δ j := by
      unfold lists
      rw [dim_span]
      exact hl D (by simp) j A (fun v => E.symm (get (dim m D.b) (span m D) v)) (y i)
    have hu := stage T E X D R ha hm hn hX hg he
    rw [dim_span] at hu
    exact ⟨C × U,inferInstance,by rw [Fintype.card_prod,hC,hU];rfl,⟨hu⟩⟩

def count (m N : ℕ) (D : Piece p) := D.total (span m D) N
def cost (lin : Bool) (m : ℕ) (D : Piece p) := perPass lin (span m D)

theorem simultaneous (d : Design p L e z) (ha : a < m) (hm : 0 < m) (hn : 0 < N)
    (hδ : 0 ≤ δ) (hJ : 2 ≤ J*δ) (hf : 2*Fintype.card (Passes L) < 2^m)
    (hb : ∀ D ∈ L, dim m D.e ≤ a) (hr : ∀ D ∈ L, Active D δ J m N)
    (rows : List (BitVector a)) (hl : ∀ v, v ∈ rows) :
    ∃ G : Inner a m, Function.Injective G ∧
      (∀ lin, Built G p (dim m e) N (volume L (count m N)) (bound L (cost lin m))) ∧
      ∀ B H, (∀ D ∈ L, Available D δ J m N (B D) (H D)) →
        Built G p (dim m e) N (volume L B) (bound L H) := by
  obtain ⟨G,hG,hg⟩ := common ha hδ hJ hf hb hr rows hl
  exact ⟨G,hG,fun lin => assemble d hm hn hb hg (fun D hD => random_available (hr D hD) lin),
    fun _ _ => assemble d hm hn hb hg⟩

open Lean in
run_cmd do
  for n in #[``volume, ``bound, ``Built, ``assemble, ``count,
      ``cost, ``simultaneous] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
