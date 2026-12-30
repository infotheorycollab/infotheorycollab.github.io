import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedMaps
import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedAverage

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype F] [Fintype V] [Fintype W]
    [Fintype (V →ₗ[F] W)]

lemma tuple_count {d : ℕ} {x : Fin d → V} (hx : LinearIndependent F x) :
    (∑ L : V →ₗ[F] W, if ∀ i, L (x i) = 0 then (1:ℝ) else 0) *
      (Fintype.card W:ℝ)^d = (Fintype.card (V →ₗ[F] W) : ℝ) := by
  have h := restriction_count (W:=W) hx
  let U := LinearMap.ker (restrictAt (F:=F) (W:=W) x)
  have he : (∑ L : V →ₗ[F] W, if ∀ i, L (x i) = 0 then (1:ℝ) else 0) =
      (Fintype.card U : ℝ) := by
    have hi (L : V →ₗ[F] W) : (∀ i, L (x i) = 0) ↔ L ∈ U := by
      rw [LinearMap.mem_ker]
      exact ⟨fun h => funext h,fun h i => congrFun h i⟩
    simp_rw [hi]
    rw [← Finset.sum_filter]
    simp [Fintype.card_subtype]
  rw [he]
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  exact_mod_cast h

lemma zero_count {x : V} (hx : x ≠ 0) :
    (∑ L : V →ₗ[F] W, if L x = 0 then (1:ℝ) else 0) *
      (Fintype.card W:ℝ) = (Fintype.card (V →ₗ[F] W):ℝ) := by
  have he : LinearIndependent F (fun _ : Fin 1 => x) := linearIndependent_unique_iff.mpr hx
  simpa using tuple_count (W:=W) he

/-- One map with a simultaneous counting estimate for arbitrary shells. -/
lemma select_kernel {J : Type} [Fintype J] (shell : J → Finset V)
    (hs : ∀ j, (0:V) ∉ shell j) :
    ∃ L : V →ₗ[F] W, ∀ j,
      (∑ x ∈ shell j, if L x = 0 then (1:ℝ) else 0) * (Fintype.card W:ℝ) ≤
        (Fintype.card J:ℝ) * (shell j).card := by
  let f (L : V →ₗ[F] W) (j : J) := ∑ x ∈ shell j, if L x = 0 then (1:ℝ) else 0
  have hf (L : V →ₗ[F] W) (j : J) : 0 ≤ f L j :=
    Finset.sum_nonneg fun _ _ => by split <;> norm_num
  obtain ⟨L,hL⟩ := uniform_choice f hf
  refine ⟨L,fun j => ?_⟩
  have he : (∑ M, f M j) * (Fintype.card W:ℝ) =
      ((shell j).card : ℝ) * (Fintype.card (V →ₗ[F] W):ℝ) := by
    unfold f
    rw [Finset.sum_comm,Finset.sum_mul]
    have hx (x : V) (h : x ∈ shell j) : x ≠ 0 := by rintro rfl; exact hs j h
    rw [Finset.sum_congr rfl (fun x h => zero_count (F:=F) (W:=W) (hx x h))]
    simp
  have h := mul_le_mul_of_nonneg_right (hL j) (Nat.cast_nonneg (Fintype.card W) : (0:ℝ) ≤ _)
  rw [mul_assoc,mul_assoc,he,← mul_assoc _ ((shell j).card:ℝ),mul_comm _ (Fintype.card (V →ₗ[F] W):ℝ)] at h
  exact le_of_mul_le_mul_left h (by positivity)

open Lean in
run_cmd do
  for n in #[``tuple_count, ``zero_count, ``select_kernel] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
