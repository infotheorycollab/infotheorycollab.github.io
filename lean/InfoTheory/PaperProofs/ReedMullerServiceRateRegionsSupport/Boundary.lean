module

public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Boolean
public import InfoTheory.PaperProofs.ReedMullerServiceRateRegionsSupport.Duality
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Codimension one under heterogeneous service capacities

The only two recovery choices for a monomial are complementary. Pair cuts
give the converse and direct routing on the two disjoint sets attains it.
-/

@[expose] public section
open Finset
namespace InfoTheory.PaperProofs.ReedMullerServiceRateRegions

variable {m : ℕ}

theorem degree_zero {c : Cube m → ZMod 2} (hc : Degree 0 c) (x : Cube m) :
    c x = c ∅ := by
  rw [← anf_involution c x]
  change (∑ J ∈ x.powerset, anf c J) = _
  rw [sum_eq_single_of_mem ∅ (by simp)]
  · simp [anf]
  · exact fun J _ h => hc J (card_pos.mpr (nonempty_iff_ne_empty.mpr h))

theorem codim_one_recover (hm : 0 < m) (I : Object (m-1) m) (R : Finset (Cube m)) :
    Recover (monomial (m-1) m) I R ↔ R = I.val.powerset ∨ R = I.val.powersetᶜ := by
  let V := I.val.powerset
  constructor
  · intro h
    have hc := (coset I (show m - 1 < m by omega)).mp h
    rw [show m - (m-1) - 1 = 0 by omega] at hc
    by_cases hh : ∅ ∈ R
    · left
      ext x
      have he := degree_zero hc x
      by_cases h1 : x ∈ R <;> by_cases h2 : x ∈ I.val.powerset <;>
        simp only [bits, h1, h2, hh, mem_powerset.mpr (empty_subset _), ↓reduceIte,
          zero_add, add_zero, CharTwo.add_self_eq_zero] at he ⊢ <;> simp_all
    · right
      ext x
      have he := degree_zero hc x
      by_cases h1 : x ∈ R <;> by_cases h2 : x ∈ I.val.powerset <;>
        simp only [mem_compl, bits, h1, h2, hh, mem_powerset.mpr (empty_subset _), ↓reduceIte,
          zero_add, add_zero, CharTwo.add_self_eq_zero] at he ⊢ <;> simp_all
  · rintro (rfl | rfl)
    · exact standard_recovery I
    · apply (coset I (show m - 1 < m by omega)).mpr
      have he : (fun x => bits I.val.powersetᶜ x + bits I.val.powerset x) = mono ∅ := by
        funext x
        by_cases h : x ∈ I.val.powerset <;> simp only [bits, mem_compl, h, mono, empty_subset,
          ↓reduceIte, not_true_eq_false, not_false_eq_true, add_zero, zero_add]
      rw [he]
      exact degree_mono (by simp)

theorem excludes_top (hm : 0 < m) (I : Object (m-1) m) : univ ∉ I.val.powerset := by
  intro h
  have hh := card_le_card (mem_powerset.mp h)
  rw [card_univ, Fintype.card_fin] at hh
  have hI := I.property
  omega

section
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
  {G : I → X → ZMod 2} {μ : X → ℝ}

theorem peak_complement (hμ : ∀ x, 0 ≤ μ x) (i : I) (V : Finset X)
    (hV : V.Nonempty) (hW : Vᶜ.Nonempty)
    (hr : ∀ R, Recover G i R ↔ R = V ∨ R = Vᶜ) :
    IsGreatest (Peaks G μ i) (V.inf' hV μ + Vᶜ.inf' hW μ) := by
  obtain ⟨x,hx,ex⟩ := V.exists_mem_eq_inf' hV μ
  obtain ⟨y,hy,ey⟩ := Vᶜ.exists_mem_eq_inf' hW μ
  constructor
  · have h := (serve_one ((hr V).mpr (.inl rfl)) (hμ x)).add
      (serve_one ((hr Vᶜ).mpr (.inr rfl)) (hμ y))
    rw [ex, ey]
    have ee : request i (μ x + μ y) = fun j => request i (μ x) j + request i (μ y) j := by
      funext j
      by_cases hj : j = i <;> simp [request, hj]
    change Serves G μ (request i _)
    rw [ee]
    apply h.mono
    intro z
    by_cases hz : z ∈ V
    · simpa [cost, hz, ex] using (inf'_le μ hz : V.inf' hV μ ≤ μ z)
    · simpa [cost, hz, ey] using (inf'_le μ (mem_compl.mpr hz) : Vᶜ.inf' hW μ ≤ μ z)
  · intro z hz
    have hxy : x ≠ y := by rintro rfl; exact mem_compl.mp hy hx
    have h := cover_cut (show Serves G μ (request i z) from hz) {i} {x,y} (by
      intro j hj R hR
      obtain rfl := mem_singleton.mp hj
      rcases (hr R).mp hR with rfl | rfl
      · exact ⟨x, mem_inter.mpr ⟨hx, by simp⟩⟩
      · exact ⟨y, mem_inter.mpr ⟨hy, by simp⟩⟩)
    simpa [request, hxy, ex, ey] using h
end

theorem basis_c_peak (hm : 0 < m) {μ : Cube m → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (I : Object (m-1) m) :
    IsGreatest (Peaks (monomial (m-1) m) μ I)
      (I.val.powerset.inf' ⟨∅, by simp⟩ μ +
      I.val.powersetᶜ.inf' ⟨univ, mem_compl.mpr (excludes_top hm I)⟩ μ) :=
  peak_complement hμ I _ _ _ (codim_one_recover hm I)

theorem basis_c_upper (hm : 0 < m) {μ : Cube m → ℝ} {z : ℝ}
    (hz : z ∈ Totals (monomial (m-1) m) μ) : z ≤ μ ∅ + μ univ := by
  obtain ⟨a,ha,rfl⟩ := hz
  have h := cover_cut ha univ {∅,univ} (by
    intro i _ R hR
    rcases (codim_one_recover hm i R).mp hR with rfl | rfl
    · exact ⟨∅, by simp⟩
    · exact ⟨univ, mem_inter.mpr ⟨mem_compl.mpr (excludes_top hm i), by simp⟩⟩)
  have hne : (∅ : Cube m) ≠ univ := by
    intro he
    have hh := congrArg card he
    simp at hh
    omega
  simpa [hne] using h

def bitSet (j : Fin m) : Finset (Cube m) := univ.filter (fun x => j ∈ x)

theorem bitSet_nonempty (j : Fin m) : (bitSet j).Nonempty := ⟨{j}, by simp [bitSet]⟩

theorem basis_c_lower_at {μ : Cube m → ℝ} (hμ : ∀ x, 0 ≤ μ x) (j : Fin m) :
    μ ∅ + (bitSet j).inf' (bitSet_nonempty j) μ ∈ Totals (monomial (m-1) m) μ := by
  let I : Object (m-1) m := ⟨∅, by simp⟩
  let J : Object (m-1) m := ⟨univ.erase j, by simp [card_erase_of_mem]⟩
  have hm : 0 < m := Fin.pos j
  have he : (bitSet j) = J.val.powersetᶜ := by
    ext x
    simp [bitSet, J, Finset.subset_iff]
  have hi : Recover (monomial (m-1) m) I {∅} := by simpa [I] using standard_recovery I
  have hj : Recover (monomial (m-1) m) J (bitSet j) :=
    (codim_one_recover hm J _).mpr (.inr he)
  obtain ⟨x,hx,ex⟩ := (bitSet j).exists_mem_eq_inf' (bitSet_nonempty j) μ
  rw [ex]
  have h := (serve_one hi (hμ ∅)).add (serve_one hj (hμ x))
  refine ⟨_, h.mono ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ bitSet j
    · have hne : y ≠ ∅ := by rintro rfl; simp [bitSet] at hy
      simpa [cost, hy, hne, ex] using inf'_le μ hy
    · by_cases h0 : y = ∅
      · subst y
        simp [cost, hy]
      · simpa [cost, h0, hy] using hμ y
  · simp [sum_add_distrib, request]

theorem basis_c_lower (hm : 0 < m) {μ : Cube m → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    μ ∅ + univ.sup' ⟨⟨0,hm⟩, mem_univ _⟩ (fun j : Fin m =>
      (bitSet j).inf' (bitSet_nonempty j) μ) ∈ Totals (monomial (m-1) m) μ := by
  obtain ⟨j,_,he⟩ := univ.exists_mem_eq_sup' ⟨⟨0,hm⟩, mem_univ _⟩
    (fun j : Fin m => (bitSet j).inf' (bitSet_nonempty j) μ)
  rw [he]
  exact basis_c_lower_at hμ j


theorem basis_c (hm : 0 < m) {μ : Cube m → ℝ} (hμ : ∀ x, 0 ≤ μ x) :
    (∀ I : Object (m-1) m, IsGreatest (Peaks (monomial (m-1) m) μ I)
      (I.val.powerset.inf' ⟨∅, by simp⟩ μ +
      I.val.powersetᶜ.inf' ⟨univ, mem_compl.mpr (excludes_top hm I)⟩ μ)) ∧
    ∃ z, IsGreatest (Totals (monomial (m-1) m) μ) z ∧
      μ ∅ + univ.sup' ⟨⟨0,hm⟩, mem_univ _⟩ (fun j : Fin m =>
        (bitSet j).inf' (bitSet_nonempty j) μ) ≤ z ∧ z ≤ μ ∅ + μ univ := by
  obtain ⟨z,hz⟩ := total_max (G := monomial (m-1) m)
    (fun i => ⟨_, standard_recovery i⟩) hμ
  exact ⟨basis_c_peak hm hμ,z,hz,hz.2 (basis_c_lower hm hμ),basis_c_upper hm hz.1⟩

end InfoTheory.PaperProofs.ReedMullerServiceRateRegions
