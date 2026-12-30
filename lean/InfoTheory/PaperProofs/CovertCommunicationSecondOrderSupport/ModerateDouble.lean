import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateBerry

/-! Amplify moderate tails by splitting the active set in half. Integer rounding costs at most one coordinate in the squared threshold comparison. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

def moderateTail (s : Finset (Fin n)) (f : Z → ℝ) (μ V t : ℝ) :=
  univ.filter fun z : Fin n → Z => s.card*μ + √(s.card*V)*t < ∑ i ∈ s, f (z i)

theorem moderate_double (R : Fin n → ProbDist Z) (f : Z → ℝ) (μ : ℝ)
    {c d V p L : ℝ} (hc : 0 < c) (hd : 0 < d) (hV : 0 < V) (hp : 0 ≤ p) (hL : 0 ≤ L)
    (s : Finset (Fin n)) (hgap : c^2*s.card ≤ 2*d^2*(s.card-1:ℝ))
    (h : ∀ a ⊆ s, s.card ≤ 2*a.card+1 →
      p ≤ eventMass (trueWordLaw R) (moderateTail a f μ V (d*L))) :
    p^2 ≤ eventMass (trueWordLaw R) (moderateTail s f μ V (c*L)) := by
  obtain ⟨a,ha,hcard⟩ := exists_subset_card_eq (show s.card/2 ≤ s.card by omega)
  let b := s \ a
  have hb : b ⊆ s := sdiff_subset
  have hbc : b.card = s.card-a.card := card_sdiff_of_subset ha
  have h1 : s.card ≤ 2*a.card+1 := by omega
  have h2 : s.card ≤ 2*b.card+1 := by omega
  let A := moderateTail a f μ V (d*L)
  let B := moderateTail b f μ V (d*L)
  have he : eventMass (trueWordLaw R) (A ∩ B) =
      eventMass (trueWordLaw R) A * eventMass (trueWordLaw R) B := by
    apply moderate_blocks R a
    · intro x y hh
      have hu : ∑ i ∈ a, f (x i) = ∑ i ∈ a, f (y i) :=
        sum_congr rfl fun i hi => congrArg f (hh i hi)
      simp [A,moderateTail,hu]
    intro x y hh
    have hu : ∑ i ∈ b, f (x i) = ∑ i ∈ b, f (y i) :=
      sum_congr rfl fun i hi => congrArg f (hh i (mem_sdiff.mp hi).2)
    simp [B,moderateTail,hu]
  have hroot (u : ℕ) (hu : s.card ≤ 2*u+1) :
      √(s.card*V)*(c*L) ≤ 2*(√(u*V)*(d*L)) := by
    have hu' : (s.card:ℝ) ≤ 2*u+1 := by exact_mod_cast hu
    have hh : c^2*s.card ≤ 4*d^2*u := by
      linarith only [hgap,mul_le_mul_of_nonneg_left hu' (sq_nonneg d)]
    apply le_of_sq_le_sq _ (by positivity)
    simp only [mul_pow,sq_sqrt (show 0 ≤ (s.card:ℝ)*V by positivity),
      sq_sqrt (show 0 ≤ (u:ℝ)*V by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ V*L^2 by positivity)]
  have hsub : A ∩ B ⊆ moderateTail s f μ V (c*L) := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have hs : (∑ i ∈ b, f (z i)) + (∑ i ∈ a, f (z i)) = ∑ i ∈ s, f (z i) :=
      sum_sdiff ha
    have hh : (a.card:ℝ)+b.card = s.card := by exact_mod_cast (show a.card+b.card = s.card by omega)
    have hh' : (a.card+b.card:ℝ)*μ = s.card*μ := by rw [hh]
    linarith only [hx',hy',hroot _ h1,hroot _ h2,hs,hh']
  rw [sq]
  refine (mul_le_mul (h a ha h1) (h b hb h2) hp (hp.trans (h a ha h1))).trans ?_
  change eventMass _ A * eventMass _ B ≤ _
  rw [← he]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => (trueWordLaw R).nonneg z)

end
open Lean in
run_cmd do
  for decl in [``moderateTail,
      ``moderate_double] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
