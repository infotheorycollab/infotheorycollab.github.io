import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.DecodeFamily

/-! Choosing a common multiple of the rational partition denominators. -/
noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
open Mesh

variable {p z : ℝ} {x : ℚ} {L : List (Piece p)}

lemma dim_exact (hx : (0:ℝ) ≤ x) {m : ℕ} (h : x.den ∣ m) :
    (dim m x:ℝ) = (x:ℝ)*m := by
  obtain ⟨n,rfl⟩ := h
  have hd : (0:ℝ) < x.den := Nat.cast_pos.mpr x.den_pos
  have he : (x:ℝ) * ((x.den*n:ℕ):ℝ) = ((x.num*n:ℤ):ℝ) := by
    rw [Rat.cast_def,Nat.cast_mul,← mul_assoc,div_mul_cancel₀ _ hd.ne']
    push_cast
    rfl
  have hn : (0:ℤ) ≤ x.num*n := by
    have ht : (0:ℝ) ≤ ((x.num*n:ℤ):ℝ) := he ▸ mul_nonneg hx (Nat.cast_nonneg _)
    exact_mod_cast ht
  have hs : ((x.num*n).toNat:ℝ) = ((x.num*n:ℤ):ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn
  rw [dim,he,← hs,Nat.floor_natCast]

def Aligned (D : Piece p) (m : ℕ) : Prop :=
  (dim m D.e:ℝ) = (D.e:ℝ)*m ∧ (span m D:ℝ) = ((D.e:ℝ)-D.b)*m

theorem denominator (L : List (Piece p)) :
    ∃ B : ℕ, 0 < B ∧ ∀ m, B ∣ m → ∀ D ∈ L, Aligned D m := by
  induction L with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons D L ih =>
    obtain ⟨B,hB,hh⟩ := ih
    refine ⟨B*(D.e.den*D.b.den),mul_pos hB (mul_pos D.e.den_pos D.b.den_pos),?_⟩
    intro m hm T hT
    rcases List.mem_cons.mp hT with rfl|h
    · have h := (dvd_mul_left _ _).trans hm
      have he := dim_exact T.valid.mem.1 ((dvd_mul_right _ _).trans h)
      have hb := dim_exact T.valid.left ((dvd_mul_left _ _).trans h)
      have ht := congrArg (fun n : ℕ => (n:ℝ)) (dim_span m T)
      rw [Nat.cast_add,he,hb] at ht
      exact ⟨he,by linarith⟩
    · exact hh m ((dvd_mul_right _ _).trans hm) T h

lemma end_bounds (d : Design p L x z) : (x:ℝ) < 1 ∧ ∀ D ∈ L, D.e ≤ x := by
  induction d with
  | nil => simp
  | cons _ D h ih =>
    refine ⟨D.strict,?_⟩
    intro T hT
    rcases List.mem_cons.mp hT with rfl|ht
    · exact le_rfl
    · exact (ih.2 _ ht).trans (by rw [← h]; exact_mod_cast D.width.le)

open Lean in
run_cmd do
  for n in #[``dim_exact, ``Aligned, ``denominator, ``end_bounds] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Decode
end
