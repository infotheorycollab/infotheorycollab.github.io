import InfoTheory.PaperProofs.ExplicitListDecodableBinarySupport.FixedTuples

noncomputable section
namespace InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
open InfoTheory.PaperProofs.CssStabilizerGvBarriers
open Real Set Filter Topology
open scoped Classical BigOperators


variable {F V W J : Type} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [Fintype F] [Fintype V] [Fintype W] [Fintype J]

lemma thin_map (S : J → Finset V) {M : ℝ} (hb : ∀ y, ((S y).card:ℝ) ≤ M) {d : ℕ}
    (hh : Fintype.card J * M^d < (Fintype.card W:ℝ)^d) :
    ∃ L : V →ₗ[F] W, ∀ y, ((S y).filter (fun x => L x = 0)).card ≤ Fintype.card F ^ (d-1) := by
  let maps : Fintype (V →ₗ[F] W) := Fintype.ofInjective
    (fun L : V →ₗ[F] W => ⇑L) (fun _ _ e => LinearMap.ext (congrFun e))
  let f (L : V →ₗ[F] W) (y : J) := badSum (S y) d L
  obtain ⟨L,hL⟩ := uniform_choice f (fun L y => Finset.sum_nonneg fun x _ => bad_pos _ _ x)
  refine ⟨L,fun y => bad_small _ _ ?_⟩
  let n := (Fintype.card (V →ₗ[F] W):ℝ)
  let z := (Fintype.card W:ℝ)^d
  have hn : 0 < n := by unfold n; positivity
  have hz : 0 < z := by unfold z; positivity
  apply lt_of_mul_lt_mul_left _ hn.le
  apply lt_of_mul_lt_mul_right _ hz.le
  calc
    _ ≤ (Fintype.card J:ℝ) * (∑ u, f u y) * z := mul_le_mul_of_nonneg_right (hL y) hz.le
    _ = (Fintype.card J:ℝ) * ((∑ u, f u y) * z) := mul_assoc _ _ _
    _ ≤ (Fintype.card J:ℝ) * (((S y).card:ℝ)^d * n) :=
      mul_le_mul_of_nonneg_left (bad_count _ _) (by positivity)
    _ ≤ (Fintype.card J:ℝ) * (M^d * n) := by gcongr; exact hb _
    _ = n * ((Fintype.card J:ℝ)*M^d) := by ring
    _ < n * 1 * z := by rw [mul_one]; exact mul_lt_mul_of_pos_left hh hn

lemma thin_subspace {N K d : ℕ} (hK : K ≤ N) (S : J → Finset (Fin N → F))
    {M : ℝ} (hb : ∀ y, ((S y).card:ℝ) ≤ M)
    (hh : Fintype.card J * M^d < ((Fintype.card F:ℝ)^(N-K))^d) :
    ∃ B : Submodule F (Fin N → F), Module.finrank F B = K ∧
      ∀ y, ((S y).filter (fun x => x ∈ B)).card ≤ Fintype.card F ^ (d-1) := by
  obtain ⟨L,hL⟩ := thin_map (F:=F) (W:=Fin (N-K) → F) S hb (d:=d) (by simpa using hh)
  obtain ⟨B,hB,hk⟩ := kernel_subspace hK L
  refine ⟨B,hk,fun y => le_trans (Finset.card_le_card ?_) (hL y)⟩
  intro x hx
  letI : DecidablePred (fun x => L x = 0) := fun _ => Classical.propDecidable _
  rw [Finset.mem_filter]; exact ⟨(Finset.mem_filter.mp hx).1,hB (Finset.mem_filter.mp hx).2⟩


open Lean in
run_cmd do
  for n in #[``thin_map, ``thin_subspace] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.ExplicitListDecodableBinary.Fixed
end
