import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeMesh

/-! One common deterministic inner map for every pass in the design. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open InfoTheory.PaperProofs.CssStabilizerGvBarriers Nested Mesh
open scoped Classical

variable {a J m N : ℕ} {p δ : ℝ} {L : List (Piece p)}

def dim (m : ℕ) (x : ℚ) := ⌊(x:ℝ)*m⌋₊
def span (m : ℕ) (D : Piece p) := dim m D.e - dim m D.b

lemma dim_mono (m : ℕ) : Monotone (dim m) :=
  fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _))

lemma dim_span (m : ℕ) (D : Piece p) : dim m D.b + span m D = dim m D.e :=
  Nat.add_sub_of_le (dim_mono m (by exact_mod_cast D.width.le))

abbrev Passes (L : List (Piece p)) := Σ d : L.toFinset, Fin d.val.scheme.n

def Local (G : Inner a m) (J : ℕ) (δ : ℝ) (D : Piece p) : Prop :=
  ∀ i (Y : Type) [DecidableEq Y] (proj : BitVector a → Y) y,
    ((localSet G (initial a (dim m D.e)) (D.t i) y).image proj).card ≤ D.cap m (dim m D.e) J δ i

def Active (D : Piece p) (δ : ℝ) (J m N : ℕ) :=
  Ready D δ J m (dim m D.e) (span m D) N

theorem common (ha : a < m) (hδ : 0 ≤ δ) (hJ : 2 ≤ J*δ)
    (hf : 2*Fintype.card (Passes L) < 2^m)
    (hb : ∀ D ∈ L, dim m D.e ≤ a) (hr : ∀ D ∈ L, Active D δ J m N)
    (rows : List (BitVector a)) (hl : ∀ v, v ∈ rows) :
    ∃ G : Inner a m, Function.Injective G ∧ ∀ D ∈ L, Local G J δ D := by
  let k (i : Passes L) := dim m i.1.val.e
  let t (i : Passes L) := i.1.val.t i.2
  have hi (i : Passes L) : i.1.val ∈ L := List.mem_toFinset.mp i.1.property
  have h₁ (i : Passes L) : k i ≤ a := hb _ (hi i)
  have h₂ (i : Passes L) : t i ∈ Set.Icc (0:ℝ) (1/2) :=
    Set.Ioc_subset_Icc_self (i.1.val.scheme.ball _)
  have h₃ (i : Passes L) : δ ≤ c (t i) := by
    have hm := (hr _ (hi i)).margin
    obtain ⟨h,_,h'⟩ := i.1.val.bounds i.2
    unfold t
    linarith [i.1.val.valid.pos]
  have hx := nested k t δ rows hl ha hf h₁ h₂ hδ h₃ hJ
  exact ⟨_,hx.1,fun D hd i => hx.2 ⟨⟨D,List.mem_toFinset.mpr hd⟩,i⟩⟩

open Lean in
run_cmd do
  for n in #[``dim, ``span, ``dim_mono, ``dim_span, ``Passes,
      ``Local, ``Active, ``common] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
