import InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuerySupport.LabelEntropy
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.ZMod

noncomputable section
open scoped Classical BigOperators
namespace InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
open Finset

variable {k n q : ℕ}

/- Adapted from Ldc3QueryBlocklengthBoundsSupport/LinearHash. -/
open Classical in
/-- **Lemma 5, Part 1 (Heavy-Coset Quotient)**:
    Given generator columns `g_1, ..., g_n ∈ F_2^k` and `τ > 0`, there exists a subspace
    `W ⊆ F_2^k` of dimension `≤ 1/τ` such that in `F_2^k / W`, every nonzero coset occurs
    strictly fewer than `τ n` times. -/
theorem lem_linear_quotient {k n : ℕ} (hn : 0 < n) (g : Fin n → (Fin k → ZMod 2)) {τ : ℝ} (hτ : 0 < τ) :
    ∃ W : Submodule (ZMod 2) (Fin k → ZMod 2),
      (Module.finrank (ZMod 2) W : ℝ) ≤ 1 / τ ∧
      ∀ v : (Fin k → ZMod 2) ⧸ W, v ≠ 0 →
        ((Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card : ℝ) < τ * n := by
  have htn : 0 < τ * n := mul_pos hτ (Nat.cast_pos.mpr hn)
  -- Strong induction on the number of columns outside W
  suffices h : ∀ (m : ℕ) (W : Submodule (ZMod 2) (Fin k → ZMod 2)),
      (Finset.univ.filter fun j : Fin n => g j ∉ W).card = m →
      (Module.finrank (ZMod 2) W : ℝ) * (τ * n) ≤ ((Finset.univ.filter fun j : Fin n => g j ∈ W).card : ℝ) →
      ∃ W' : Submodule (ZMod 2) (Fin k → ZMod 2),
        (Module.finrank (ZMod 2) W' : ℝ) * (τ * n) ≤ (n : ℝ) ∧
        ∀ v : (Fin k → ZMod 2) ⧸ W', v ≠ 0 →
          ((Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card : ℝ) < τ * n by
    obtain ⟨W, hdim, hlight⟩ := h (Finset.univ.filter fun j : Fin n => g j ∉ (⊥ : Submodule (ZMod 2) (Fin k → ZMod 2))).card
      ⊥ rfl (by simp)
    refine ⟨W, ?_, hlight⟩
    have h1 : (Module.finrank (ZMod 2) W : ℝ) ≤ (n : ℝ) / (τ * n) := (le_div_iff₀ htn).mpr hdim
    have h2 : (n : ℝ) / (τ * n) = 1 / τ := by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn', hτ.ne']
    linarith
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro W hm hinv
    by_cases hheavy : ∃ v : (Fin k → ZMod 2) ⧸ W, v ≠ 0 ∧
        τ * n ≤ ((Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card : ℝ)
    · rcases hheavy with ⟨v, hv0, hvcard⟩
      have hpos_card : 0 < (Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card := by
        exact_mod_cast lt_of_lt_of_le htn hvcard
      rcases Finset.card_pos.mp hpos_card with ⟨j0, hj0⟩
      have hgj0_eq : Submodule.Quotient.mk (g j0) = v := (Finset.mem_filter.mp hj0).2
      have hgj0_not : g j0 ∉ W := by
        intro hmem; apply hv0; rw [← hgj0_eq]; exact (Submodule.Quotient.mk_eq_zero W).mpr hmem
      set W1 : Submodule (ZMod 2) (Fin k → ZMod 2) := W ⊔ Submodule.span (ZMod 2) {g j0}
      -- Every j with mk (g j) = v has g j ∉ W and g j ∈ W1!
      have hsub_in : (Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v) ⊆
          (Finset.univ.filter fun j : Fin n => g j ∈ W1) \ (Finset.univ.filter fun j : Fin n => g j ∈ W) := by
        intro j hj
        have hjeq : Submodule.Quotient.mk (g j) = v := (Finset.mem_filter.mp hj).2
        rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter]
        refine ⟨⟨Finset.mem_univ j, ?_⟩, fun h => hv0 (hjeq ▸ (Submodule.Quotient.mk_eq_zero W).mpr h.2)⟩
        have hdiff : g j - g j0 ∈ W := (Submodule.Quotient.eq W).mp (hjeq.trans hgj0_eq.symm)
        have hsum : g j = (g j - g j0) + g j0 := by abel
        rw [hsum]
        exact Submodule.add_mem _ (Submodule.mem_sup_left hdiff)
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
      have hW_le : W ≤ W1 := le_sup_left
      have hcard_inc : (Finset.univ.filter fun j : Fin n => g j ∈ W).card +
          (Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card ≤
          (Finset.univ.filter fun j : Fin n => g j ∈ W1).card := by
        have h1 := Finset.card_le_card hsub_in
        have hsubW : (Finset.univ.filter fun j : Fin n => g j ∈ W) ⊆
            (Finset.univ.filter fun j : Fin n => g j ∈ W1) := fun j hj =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hW_le (Finset.mem_filter.mp hj).2⟩
        rw [Finset.card_sdiff_of_subset hsubW] at h1
        have := Finset.card_le_card hsubW
        omega
      have hrank : Module.finrank (ZMod 2) W1 ≤ Module.finrank (ZMod 2) W + 1 := by
        have h := Submodule.finrank_sup_add_finrank_inf_eq W (Submodule.span (ZMod 2) {g j0})
        have hspan : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {g j0}) ≤ 1 := by
          have h1 := finrank_span_le_card (R := ZMod 2) ({g j0} : Set (Fin k → ZMod 2))
          simpa using h1
        have hW1 : Module.finrank (ZMod 2) W1 = Module.finrank (ZMod 2) ↥(W ⊔ Submodule.span (ZMod 2) {g j0}) := rfl
        omega
      have hlt_m : (Finset.univ.filter fun j : Fin n => g j ∉ W1).card < m := by
        have htot1 : (Finset.univ.filter fun j : Fin n => g j ∈ W).card +
            (Finset.univ.filter fun j : Fin n => g j ∉ W).card = n := by
          simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin n => g j ∈ W)
        have htot2 : (Finset.univ.filter fun j : Fin n => g j ∈ W1).card +
            (Finset.univ.filter fun j : Fin n => g j ∉ W1).card = n := by
          simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun j : Fin n => g j ∈ W1)
        omega
      have hinv1 : (Module.finrank (ZMod 2) W1 : ℝ) * (τ * n) ≤
          ((Finset.univ.filter fun j : Fin n => g j ∈ W1).card : ℝ) := by
        have hr' : (Module.finrank (ZMod 2) W1 : ℝ) ≤ (Module.finrank (ZMod 2) W : ℝ) + 1 := by
          exact_mod_cast hrank
        have hc' : ((Finset.univ.filter fun j : Fin n => g j ∈ W).card : ℝ) +
            ((Finset.univ.filter fun j : Fin n => Submodule.Quotient.mk (g j) = v).card : ℝ) ≤
            ((Finset.univ.filter fun j : Fin n => g j ∈ W1).card : ℝ) := by
          exact_mod_cast hcard_inc
        nlinarith
      exact ih _ hlt_m W1 rfl hinv1
    · push Not at hheavy
      refine ⟨W, ?_, hheavy⟩
      have hle : ((Finset.univ.filter fun j : Fin n => g j ∈ W).card : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      linarith

/-- `unifEntropyBit` is invariant under post-composition with an equivalence. -/
lemma unifEntropyBit_comp_equiv {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (X : α → β) (e : β ≃ γ) :
    unifEntropyBit (e ∘ X) = unifEntropyBit X := by
  unfold unifEntropyBit
  congr 1
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl; intro b _
  have hfilt : (Finset.univ.filter fun a : α => (e ∘ X) a = e b) =
      (Finset.univ.filter fun a : α => X a = b) := by
    ext a; simp [Function.comp]
  rw [hfilt]

/-- `unifEntropyBit` of a map into a `Subsingleton` is `0`. -/
lemma unifEntropyBit_subsingleton {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    [Subsingleton β] (hα : 0 < Fintype.card α) (X : α → β) :
    unifEntropyBit X = 0 := by
  unfold unifEntropyBit
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hα.ne'
  rw [neg_eq_zero]
  apply Finset.sum_eq_zero; intro b _
  have hfilt : (Finset.univ.filter fun a : α => X a = b) = Finset.univ := by
    ext a; simp [Subsingleton.elim (X a) b]
  dsimp only
  rw [hfilt, Finset.card_univ, div_self hN, Real.logb_one, mul_zero]

/-- Chain rule for `unifEntropyBit` on `Fin d → ZMod 2`. -/
lemma unifEntropyBit_chain_rule {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    {d : ℕ} (L : α → (Fin d → ZMod 2)) :
    ∑ r : Fin d,
      unifCondEntropyBit (fun a => decide (L a r = 1))
        (fun a (j : Fin r.1) => L a ⟨j.1, lt_trans j.2 r.2⟩) =
    unifEntropyBit L := by
  let pref : (m : ℕ) → m ≤ d → α → (Fin m → ZMod 2) :=
    fun m hm a j => L a ⟨j.1, lt_of_lt_of_le j.2 hm⟩
  have hstep : ∀ (r : Fin d),
      unifCondEntropyBit (fun a => decide (L a r = 1)) (pref r.1 r.2.le) =
      unifEntropyBit (pref (r.1 + 1) r.2) - unifEntropyBit (pref r.1 r.2.le) := by
    intro r
    unfold unifCondEntropyBit
    congr 1
    -- Bijection between `Bool × (Fin r.1 → ZMod 2)` and `Fin (r.1 + 1) → ZMod 2`
    let e : (Bool × (Fin r.1 → ZMod 2)) ≃ (Fin (r.1 + 1) → ZMod 2) :=
      { toFun := fun p j => if hj : j.1 < r.1 then p.2 ⟨j.1, hj⟩ else (if p.1 then 1 else 0)
        invFun := fun f => (decide (f ⟨r.1, Nat.lt_succ_self r.1⟩ = 1),
          fun j => f ⟨j.1, Nat.lt_succ_of_lt j.2⟩)
        left_inv := by
          rintro ⟨b, f⟩
          ext
          · simp only [Nat.lt_irrefl, ↓reduceDIte]
            cases b <;> simp
          · simp
        right_inv := by
          intro f
          ext j
          by_cases hj : j.1 < r.1
          · simp [hj]
          · have hjlt : j.1 < r.1 + 1 := j.2
            have hjeq : j = ⟨r.1, Nat.lt_succ_self r.1⟩ := Fin.ext (by dsimp; omega)
            subst hjeq
            simp only [Nat.lt_irrefl, ↓reduceDIte]
            have hz : ∀ z : ZMod 2, (if decide (z = 1) = true then (1 : ZMod 2) else 0) = z := by decide
            exact hz _ }
    have hcomp : pref (r.1 + 1) r.2 = e ∘ (fun a => (decide (L a r = 1), pref r.1 r.2.le a)) := by
      ext a j
      simp only [Function.comp, e, Equiv.coe_fn_mk, pref]
      by_cases hj : j.1 < r.1
      · simp only [hj, ↓reduceDIte]
      · simp only [hj, ↓reduceDIte]
        have hjlt : j.1 < r.1 + 1 := j.2
        have hjeq : (⟨j.1, lt_of_lt_of_le j.2 r.2⟩ : Fin d) = r := Fin.ext (by dsimp; omega)
        rw [hjeq]
        have hz : ∀ z : ZMod 2, z = (if decide (z = 1) = true then (1 : ZMod 2) else 0) := by decide
        exact hz _
    rw [hcomp, unifEntropyBit_comp_equiv]
  -- Telescope via Fin.sum_univ_eq_sum_range
  let F : ℕ → ℝ := fun m => if hm : m ≤ d then unifEntropyBit (pref m hm) else 0
  have hsum : ∑ r : Fin d, unifCondEntropyBit (fun a => decide (L a r = 1)) (pref r.1 r.2.le) =
      ∑ m ∈ Finset.range d, (F (m + 1) - F m) := by
    have hrew : ∑ r : Fin d, unifCondEntropyBit (fun a => decide (L a r = 1)) (pref r.1 r.2.le) =
        ∑ r : Fin d, (if hr : r.1 < d then unifCondEntropyBit (fun a => decide (L a ⟨r.1, hr⟩ = 1)) (pref r.1 hr.le) else 0) := by
      apply Finset.sum_congr rfl; intro r _
      simp only [r.2, ↓reduceDIte]
    rw [hrew, Fin.sum_univ_eq_sum_range (fun m =>
      if hm : m < d then unifCondEntropyBit (fun a => decide (L a ⟨m, hm⟩ = 1)) (pref m hm.le) else 0)]
    apply Finset.sum_congr rfl; intro m hm
    have hmd : m < d := Finset.mem_range.mp hm
    simp only [hmd, ↓reduceDIte, hstep ⟨m, hmd⟩, F, Nat.succ_le_of_lt hmd, hmd.le]
  rw [hsum, Finset.sum_range_sub]
  simp only [F, le_refl, Nat.zero_le, ↓reduceDIte]
  rw [unifEntropyBit_subsingleton hα (pref 0 (Nat.zero_le d)), sub_zero]

/-- Sum of leave-one-out conditional entropies is bounded by the joint entropy `H_2(L)`. -/
lemma unifCondEntropyBit_sum_update_le {α : Type*} [Fintype α] (hα : 0 < Fintype.card α)
    {d : ℕ} (L : α → (Fin d → ZMod 2)) :
    ∑ r : Fin d, unifCondEntropyBit (fun p => decide (L p r = 1)) (fun p => Function.update (L p) r 0) ≤
    unifEntropyBit L := by
  rw [← unifEntropyBit_chain_rule hα L]
  apply Finset.sum_le_sum; intro r _
  let proj : (Fin d → ZMod 2) → (Fin r.1 → ZMod 2) := fun v j => v ⟨j.1, lt_trans j.2 r.2⟩
  have hcomp : (fun p (j : Fin r.1) => L p ⟨j.1, lt_trans j.2 r.2⟩) =
      fun p => proj (Function.update (L p) r 0) := by
    ext p j
    have hne : (⟨j.1, lt_trans j.2 r.2⟩ : Fin d) ≠ r := by
      intro h; have := congr_arg Fin.val h; exact Nat.ne_of_lt j.2 this
    simp [proj, Function.update_of_ne hne]
  rw [hcomp]
  exact unifCondEntropyBit_mono hα (fun p => decide (L p r = 1)) (fun p => Function.update (L p) r 0) proj

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

lemma linearIndepOn_singleton_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {v : V} (hv : v ≠ 0) : LinearIndepOn (ZMod 2) id ({v} : Set V) := by
  classical
  rw [linearIndepOn_iff']
  intro s g hsub hsum i hi
  have hiv : i = v := Set.mem_singleton_iff.mp (hsub hi)
  subst hiv
  have hs_eq : s = {i} := by
    ext x; constructor
    · intro hx; exact Finset.mem_singleton.mpr (Set.mem_singleton_iff.mp (hsub hx))
    · intro hx; rw [Finset.mem_singleton.mp hx]; exact hi
  rw [hs_eq, Finset.sum_singleton] at hsum
  rcases zmod2_cases (g i) with h0 | h1
  · exact h0
  · rw [h1, one_smul] at hsum; exact absurd hsum hv


open Lean in
run_cmd do
  for nm in #[``lem_linear_quotient, ``unifEntropyBit_comp_equiv, ``unifEntropyBit_subsingleton, ``unifEntropyBit_chain_rule, ``unifCondEntropyBit_sum_update_le, ``zmod2_cases, ``linearIndepOn_singleton_zmod2] do
    for ax in ← collectAxioms nm do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.LocallyDecodableCodesConstantQuery
end
