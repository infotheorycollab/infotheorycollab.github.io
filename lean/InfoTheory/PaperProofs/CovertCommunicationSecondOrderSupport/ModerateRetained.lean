import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ModerateCutoff

/-! Converse preparation at all four covertness metrics. The actual per-key receiver error forces bounded mean weight shortfall and a uniform likelihood gain on every retained word. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem moderate_retained (B : DMC Bool Y) (W : DMC Bool Z)
    (hb : ∀ y, 0 < B.trans false y) (hw : ∀ z, 0 < W.trans false z)
    (hD : 0 < klNats (dmcRow B true) (dmcRow B false))
    (he : klNats (dmcRow B true) (dmcRow B false) = klNats (dmcRow W true) (dmcRow W false))
    (hv : 0 < binaryVariance W) {ε A a k r : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    (hA : 0 < A) (ha : a ≤ 1/4) (hk : 0 < k) (hkr : k^2 < 2*r) (hr : r ≤ 1)
    {M : ℕ → ℕ}
    (hop : fixedKeyOptimal A (klNats (dmcRow B true) (dmcRow B false)) (binaryVariance B) ε a M) :
    ∃ H > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∃ x ≥ 1, A*√n ≤ x+H*moderateGap a n ∧
      ∀ K : ℕ, 0 < M n → 0 < K →
      ∀ (enc : Fin K → Fin (M n) → Fin n → Bool) (dec : Fin K → (Fin n → Y) → Fin (M n)),
      (∀ s m, (∑ y, if dec s y ≠ m then (B.power n).trans (enc s m) y else 0) ≤ ε) →
      let I := Fin K × Fin (M n)
      let q := (n:ℝ)^(1/4:ℝ)
      let X := fun i : I => enc i.1 i.2
      let Q := fun i => dmcRow (W.power n) (X i)
      let N := iidDist (dmcRow W false) n
      let S := likelihoodUnion Q N q
      (∑ i, max (x-(binaryWeight (X i):ℝ)) 0) / Fintype.card I ≤ C ∧
      (log K ≤ k*√(A*binaryVariance W)*(q*√(log n)) →
        ∀ i, x-(binaryWeight (X i):ℝ) ≤ q →
        ∀ F : Finset (Fin n → Z),
          (∀ y z : Fin n → Z, (∀ j, X i j = false → y j = z j) → (y ∈ F ↔ z ∈ F)) →
          1/(n:ℝ)^r * eventMass (Q i) F ≤ eventMass (Q i) (S ∩ F)) := by
  obtain ⟨H,hH,hinv⟩ := moderate_inverse hA hD ha hop
  obtain ⟨c,hc,hc'⟩ := exists_between (Real.lt_sqrt_of_sq_lt hkr)
  obtain ⟨L,hL,hcut⟩ := moderate_cutoff hA hD hv ha hH hk hc (binaryVariance B) ε
  have hc0 := hk.trans hc
  have hcr := (Real.lt_sqrt hc0.le).mp hc'
  have ht := moderate_word W hw hv hc0 hcr hr hL
  obtain ⟨hD',C,hC,hshort⟩ := weightShortfall petrov_berryEsseen_finite B hb hD hε hε'
  refine ⟨H,hH,C/(klNats (dmcRow B true) (dmcRow B false)/2),div_pos hC hD',?_⟩
  filter_upwards [hinv,hcut,ht] with n hi hcut' hword
  obtain ⟨x,hx,hxm,hgap⟩ := hi
  refine ⟨x,hx,hgap,?_⟩
  intro K hM hK enc dec herr I q X Q N S
  constructor
  · simp only [I,X,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Fintype.sum_prod_type]
    exact (hshort hM hK enc dec herr x hx hxm).2
  intro hkey i hi F hF
  obtain ⟨hl,hth⟩ := hcut' x (binaryWeight (X i)) hx hgap hi
  refine hword hK hM X q i hl ?_ F hF
  rw [← he,hxm]
  exact (add_le_add (add_le_add hkey le_rfl) le_rfl).trans hth

end
open Lean in
run_cmd do
  for decl in [``moderate_retained] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
