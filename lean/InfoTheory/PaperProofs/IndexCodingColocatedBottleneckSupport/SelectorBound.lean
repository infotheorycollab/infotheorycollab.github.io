import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Selectors
import InfoTheory.PaperProofs.IndexCodingColocatedBottleneckSupport.Coloring
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
open Finset

open scoped Classical
variable {n : ℕ} {A B C : Type} [Fintype A] [Fintype B] [Nonempty B] [Fintype C]
  {G : IndexCodingInstance n} {S : Finset (Fin n → A)}

def used (G : IndexCodingInstance n) : Finset (Fin n) :=
  univ.filter fun j => ∃ i, G.sideInfo i j

structure Audited (G : IndexCodingInstance n) (S : Finset (Fin n → A))
    (f : Fin n → (Fin n → A) → B) (broadcast : (Fin n → A) → C) : Prop where
  privateSink : ∀ j, ∀ x ∈ S, ∀ y ∈ S, f j x = f j y → x j = y j
  indexSink : ∀ i, ∀ x ∈ S, ∀ y ∈ S, broadcast x = broadcast y →
    (∀ j, G.sideInfo i j → f j x = f j y) → x i = y i

variable {f : Fin n → (Fin n → A) → B} {broadcast : (Fin n → A) → C}

theorem Audited.count (h : Audited G S f broadcast) {T : Finset (Fin n → A)}
    (hs : T ⊆ S) (ht : fixedOn f (used G) T) :
    T.card ≤ independence G A * Fintype.card C := by
  rw [← card_univ]
  apply card_le_mul_card_image_of_maps_to (f := broadcast) (fun _ _ => mem_univ _)
  intro b _
  apply Stable.bound
  intro i x hx y hy he
  obtain ⟨hx,ax⟩ := mem_filter.mp hx
  obtain ⟨hy,ay⟩ := mem_filter.mp hy
  exact h.indexSink i x (hs hx) y (hs hy) (ax.trans ay.symm) fun j hj =>
    ht j (mem_filter.mpr ⟨mem_univ _,i,hj⟩) x hx y hy (he j hj)

theorem Audited.families (h : Audited G S f broadcast) :
    ∃ D : Fin n → A → Finset B, (∀ i, ∑ a, (D i a).card ≤ Fintype.card B) ∧
      ∀ i, ∀ x ∈ S, f i x ∈ D i (x i) := by
  let D (i : Fin n) (a : A) := (S.filter fun x => x i = a).image (f i)
  refine ⟨D,fun i => ?_,fun i x hx => mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,rfl⟩,rfl⟩⟩
  have hp : Set.PairwiseDisjoint (↑(univ : Finset A)) (D i) := by
    intro a _ b _ hn
    apply disjoint_left.mpr
    intro z hz hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,he⟩ := mem_image.mp hw
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    obtain ⟨hy,hb⟩ := mem_filter.mp hy
    exact hn (ha.symm.trans ((h.privateSink i x hx y hy he.symm).trans hb))
  rw [← card_biUnion hp]
  exact card_le_univ _

/-- Simultaneous selection and Cauchy-Schwarz avoid taking a small-error limit. -/
theorem Audited.bound (h : Audited G S f broadcast) :
    (S.card:ℝ)^2 ≤ ((Fintype.card B:ℝ)^(used G).card *
      (Fintype.card A:ℝ)^(n-(used G).card)) * (independence G A * (Fintype.card C:ℝ)) := by
  obtain ⟨D,hd,hf⟩ := h.families
  obtain ⟨T,hs,ht,hh⟩ := choose_many D f (used G) S hf
  have hp (x) (hx : x ∈ S) : 0 < weight D (used G) x :=
    prod_pos fun i _ => Nat.cast_pos.mpr (card_pos.mpr ⟨_,hf i x hx⟩)
  have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun _ => (1:ℝ)) (f := weight D (used G)) (g := fun x => (weight D (used G) x)⁻¹)
    (fun x hx => (hp x hx).le) (fun x hx => inv_nonneg.mpr (hp x hx).le)
    (fun x hx => by rw [mul_inv_cancel₀ (hp x hx).ne',one_pow])
  simp only [sum_const,nsmul_eq_mul,mul_one] at hc
  exact hc.trans (mul_le_mul (weight_bound D (used G) S hd)
    (hh.trans (by exact_mod_cast h.count hs ht))
    (sum_nonneg fun x hx => inv_nonneg.mpr (hp x hx).le) (by positivity))

open Lean in
run_cmd do
  for n in #[``used, ``Audited, ``Audited.count, ``Audited.families, ``Audited.bound] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.IndexCodingColocatedBottleneck
end
