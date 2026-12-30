import InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.GraphMoore
import InfoTheory.Problems.QuantumLdpcRateDistance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Binary incidence-matrix cycle-space bounds (`lem:graph-moore`)

From a binary matrix `H : Matrix (Fin s) (Fin l) (ZMod 2)` with every column of Hamming weight
`2`, this module performs:
1. Short-cycle edge deletion (`< g`) charging each deleted cycle against a linearly independent
   stabilizer in `S ∩ span {ε_e}`.
2. Iterative degree-`≤ 1` vertex pruning preserving `finrank (ker H)`.
3. Simple-graph extraction on the surviving 2-core, connected-component cycle-space sum,
   and application of the Alon–Hoory–Linial irregular Moore bound (`GraphMoore.alon_hoory_linial`).
4. Both the stabilizer and classical statements of `lem:graph-moore`.
-/

open scoped BigOperators Matrix

namespace InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.IncidenceMoore

open InfoTheory.Problems.QuantumLdpcRateDistance
open InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.GraphMoore

/-- Restrict a matrix to a subset of columns `E'`. -/
def restrictCols {s l : ℕ} (H : Matrix (Fin s) (Fin l) (ZMod 2)) (E' : Finset (Fin l)) :
    Matrix (Fin s) E' (ZMod 2) :=
  H.submatrix id Subtype.val

/-- Indicator vector of a subset `C ⊆ E'` in `E' → ZMod 2`. -/
def indVec {l : ℕ} {E' : Finset (Fin l)} (C : Finset (Fin l)) : E' → ZMod 2 :=
  fun e => if e.val ∈ C then 1 else 0

/-- A subset of columns `E'` has no nonempty binary cycle of size `< g`. -/
def NoShortCycles {s l : ℕ} (H : Matrix (Fin s) (Fin l) (ZMod 2))
    (E' : Finset (Fin l)) (g : ℕ) : Prop :=
  ∀ C : Finset (Fin l), C ⊆ E' → C.Nonempty → C.card < g →
    ¬ (∀ v : Fin s, ∑ e ∈ C, H v e = 0)

/-- Cleaner characterization: `supportIn E' c` is the support of `c : Fin l → ZMod 2` in `E'`. -/
def kerSubmodule {s l : ℕ} (H : Matrix (Fin s) (Fin l) (ZMod 2)) (E' : Finset (Fin l)) :
    Submodule (ZMod 2) (Fin l → ZMod 2) :=
  { carrier := { c | (∀ e ∉ E', c e = 0) ∧ H *ᵥ c = 0 }
    add_mem' := by
      intro x y hx hy
      refine ⟨fun e he => by simp [hx.1 e he, hy.1 e he], by simp [Matrix.mulVec_add, hx.2, hy.2]⟩
    zero_mem' := ⟨fun _ _ => rfl, by simp⟩
    smul_mem' := by
      intro a x hx
      refine ⟨fun e he => by simp [hx.1 e he], by simp [Matrix.mulVec_smul, hx.2]⟩ }

/-- `finrank (kerSubmodule H univ) = l - H.rank`. -/
theorem finrank_kerSubmodule_univ_add_rank {s l : ℕ} (H : Matrix (Fin s) (Fin l) (ZMod 2)) :
    Module.finrank (ZMod 2) (kerSubmodule H Finset.univ) + H.rank = l := by
  have heq : kerSubmodule H Finset.univ = LinearMap.ker H.mulVecLin := by
    ext c
    simp [kerSubmodule]
  rw [heq]
  have h := H.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin, ← Matrix.rank] at h
  omega

/-- Deleting an edge `e₀` belonging to a cycle `C ⊆ E'` drops `finrank (kerSubmodule)` by `1`. -/
theorem finrank_kerSubmodule_erase_of_cycle {s l : ℕ}
    (H : Matrix (Fin s) (Fin l) (ZMod 2)) (E' C : Finset (Fin l))
    (hCE : C ⊆ E') {e₀ : Fin l} (he₀ : e₀ ∈ C)
    (hcyc : ∀ v : Fin s, ∑ e ∈ C, H v e = 0) :
    Module.finrank (ZMod 2) (kerSubmodule H E') =
      Module.finrank (ZMod 2) (kerSubmodule H (E'.erase e₀)) + 1 := by
  let vC : Fin l → ZMod 2 := fun e => if e ∈ C then 1 else 0
  have hvC_mem : vC ∈ kerSubmodule H E' := by
    refine ⟨fun e he => by simp [vC]; exact fun hc => he (hCE hc), ?_⟩
    funext v
    simp only [Matrix.mulVec, dotProduct, vC, mul_ite, mul_one, mul_zero, Pi.zero_apply]
    rw [← Finset.sum_filter, show Finset.univ.filter (fun e => e ∈ C) = C by ext e; simp]
    exact hcyc v
  let φ : kerSubmodule H E' →ₗ[ZMod 2] ZMod 2 :=
    (LinearMap.proj e₀).comp (kerSubmodule H E').subtype
  have hker_eq : LinearMap.ker φ =
      (kerSubmodule H (E'.erase e₀)).comap (kerSubmodule H E').subtype := by
    ext ⟨c, hc⟩
    simp only [LinearMap.mem_ker, φ, LinearMap.comp_apply, LinearMap.proj_apply,
      Submodule.coe_subtype, Submodule.mem_comap, kerSubmodule, Submodule.mem_mk,
      AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · intro h0
      refine ⟨fun e he => ?_, hc.2⟩
      by_cases hee : e = e₀
      · subst hee; exact h0
      · exact hc.1 e (fun h => he (Finset.mem_erase.mpr ⟨hee, h⟩))
    · intro ⟨hsupp, _⟩
      exact hsupp e₀ (Finset.notMem_erase e₀ E')
  have hsurj : Function.Surjective φ := by
    intro a
    refine ⟨a • ⟨vC, hvC_mem⟩, ?_⟩
    simp [φ, vC, he₀]
  have hdim := φ.finrank_range_add_finrank_ker
  have hrange : Module.finrank (ZMod 2) (LinearMap.range φ) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) =
      Module.finrank (ZMod 2) (kerSubmodule H (E'.erase e₀)) := by
    rw [hker_eq]
    have hle : kerSubmodule H (E'.erase e₀) ≤ kerSubmodule H E' := by
      intro c ⟨hs, hk⟩
      exact ⟨fun e he => hs e (fun h => he (Finset.erase_subset e₀ E' h)), hk⟩
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  omega

/-- Short-cycle deletion charging against `S ∩ span {ε_e | e ∈ E'}`. -/
theorem short_cycle_deletion {s l : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (H : Matrix (Fin s) (Fin l) (ZMod 2))
    (S : Submodule (ZMod 2) V) (ε : Fin l → V)
    (hli : LinearIndependent (ZMod 2) ε)
    (g : ℕ)
    (hshort : ∀ C : Finset (Fin l), C.Nonempty → C.card < g →
      (∀ v : Fin s, ∑ e ∈ C, H v e = 0) → (∑ e ∈ C, ε e) ∈ S)
    (E' : Finset (Fin l)) :
    ∃ E'' : Finset (Fin l), E'' ⊆ E' ∧ NoShortCycles H E'' g ∧
      Module.finrank (ZMod 2) (kerSubmodule H E') ≤
        Module.finrank (ZMod 2) (kerSubmodule H E'') +
          Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (ε '' (E' : Set (Fin l)))) := by
  classical
  induction hcard : E'.card using Nat.strong_induction_on generalizing E' with
  | ind m ih =>
    by_cases hns : NoShortCycles H E' g
    · exact ⟨E', Finset.Subset.rfl, hns, Nat.le_add_right _ _⟩
    · unfold NoShortCycles at hns
      push_neg at hns
      obtain ⟨C, hCE, hCne, hClt, hCcyc⟩ := hns
      obtain ⟨e₀, he₀C⟩ := hCne
      have he₀E : e₀ ∈ E' := hCE he₀C
      let E₁ := E'.erase e₀
      have hE₁_card : E₁.card < m := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem he₀E
      obtain ⟨E'', hE''E₁, hE''ns, hIH⟩ := ih E₁.card hE₁_card E₁ rfl
      refine ⟨E'', hE''E₁.trans (Finset.erase_subset e₀ E'), hE''ns, ?_⟩
      have hker_drop := finrank_kerSubmodule_erase_of_cycle H E' C hCE he₀C hCcyc
      -- `w = ∑ e ∈ C, ε e` lies in `S ∩ span(E')` but NOT in `span(E₁)`
      let w : V := ∑ e ∈ C, ε e
      have hwS : w ∈ S := hshort C ⟨e₀, he₀C⟩ hClt hCcyc
      have hw_span : w ∈ Submodule.span (ZMod 2) (ε '' (E' : Set (Fin l))) :=
        Submodule.sum_mem _ fun e he => Submodule.subset_span ⟨e, hCE he, rfl⟩
      have hw_not : w ∉ Submodule.span (ZMod 2) (ε '' (E₁ : Set (Fin l))) := by
        intro hw1
        rw [Finsupp.mem_span_image_iff_linearCombination] at hw1
        obtain ⟨c, hc_supp, hc_eq⟩ := hw1
        have heq_zero : (∑ e : Fin l, ((if e ∈ C then (1 : ZMod 2) else 0) - c e) • ε e) = 0 := by
          have hw_eq : w = ∑ e : Fin l, (if e ∈ C then (1 : ZMod 2) else 0) • ε e := by
            simp [w, ite_smul, ← Finset.sum_filter]
          have hc_sum : Finsupp.linearCombination (ZMod 2) ε c = ∑ e : Fin l, c e • ε e := by
            rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype]
            intro _; simp
          simp_rw [sub_smul, Finset.sum_sub_distrib, ← hw_eq, ← hc_sum, hc_eq, sub_self]
        have hcoeff := Fintype.linearIndependent_iff.mp hli _ heq_zero e₀
        have hc0 : c e₀ = 0 := by
          by_contra hne
          have hmem : e₀ ∈ c.support := Finsupp.mem_support_iff.mpr hne
          exact Finset.notMem_erase e₀ E' (hc_supp hmem)
        simp [he₀C, hc0] at hcoeff
      let A₁ := S ⊓ Submodule.span (ZMod 2) (ε '' (E₁ : Set (Fin l)))
      let A' := S ⊓ Submodule.span (ZMod 2) (ε '' (E' : Set (Fin l)))
      have hA_lt : A₁ < A' := by
        refine lt_of_le_of_ne (inf_le_inf_left S (Submodule.span_mono (Set.image_mono ?_))) ?_
        · intro e he; exact Finset.erase_subset e₀ E' he
        · intro heq
          have hw_mem : w ∈ A' := ⟨hwS, hw_span⟩
          rw [← heq] at hw_mem
          exact hw_not hw_mem.2
      have hA_dim : Module.finrank (ZMod 2) A₁ + 1 ≤ Module.finrank (ZMod 2) A' :=
        Submodule.finrank_lt_finrank_of_lt hA_lt
      change Module.finrank (ZMod 2) (kerSubmodule H E') ≤
        Module.finrank (ZMod 2) (kerSubmodule H E'') + Module.finrank (ZMod 2) A'
      change Module.finrank (ZMod 2) (kerSubmodule H E₁) ≤
        Module.finrank (ZMod 2) (kerSubmodule H E'') + Module.finrank (ZMod 2) A₁ at hIH
      have hker_drop' : Module.finrank (ZMod 2) (kerSubmodule H E') =
          Module.finrank (ZMod 2) (kerSubmodule H E₁) + 1 := hker_drop
      omega

/-- Edge pruning: iteratively remove any vertex of degree `0` or `1` (and its unique incident
edge if degree `1`), preserving `finrank (kerSubmodule)`. -/
theorem two_core_pruning {s l : ℕ} (H : Matrix (Fin s) (Fin l) (ZMod 2))
    (hcol : ∀ e : Fin l, binWeight (fun v => H v e) = 2)
    (V' : Finset (Fin s)) (E' : Finset (Fin l))
    (hend : ∀ e ∈ E', ∀ v : Fin s, H v e ≠ 0 → v ∈ V') :
    ∃ (V₀ : Finset (Fin s)) (E₀ : Finset (Fin l)),
      V₀ ⊆ V' ∧ E₀ ⊆ E' ∧
      (∀ e ∈ E₀, ∀ v : Fin s, H v e ≠ 0 → v ∈ V₀) ∧
      (∀ v ∈ V₀, 2 ≤ (E₀.filter fun e => H v e ≠ 0).card) ∧
      Module.finrank (ZMod 2) (kerSubmodule H E₀) =
        Module.finrank (ZMod 2) (kerSubmodule H E') := by
  classical
  induction hcard : V'.card using Nat.strong_induction_on generalizing V' E' with
  | ind m ih =>
    by_cases hdeg : ∀ v ∈ V', 2 ≤ (E'.filter fun e => H v e ≠ 0).card
    · exact ⟨V', E', Finset.Subset.rfl, Finset.Subset.rfl, hend, hdeg, rfl⟩
    · push_neg at hdeg
      obtain ⟨v, hvV, hlt2⟩ := hdeg
      have hV1_card : (V'.erase v).card < m := by
        rw [← hcard]; exact Finset.card_erase_lt_of_mem hvV
      have hcases : (E'.filter fun e => H v e ≠ 0).card = 0 ∨
          (E'.filter fun e => H v e ≠ 0).card = 1 := by omega
      rcases hcases with h0 | h1
      · -- Delete isolated vertex `v`
        have hend' : ∀ e ∈ E', ∀ u : Fin s, H u e ≠ 0 → u ∈ V'.erase v := by
          intro e he u hu
          refine Finset.mem_erase.mpr ⟨?_, hend e he u hu⟩
          rintro rfl
          have hmem : e ∈ E'.filter fun e => H u e ≠ 0 := Finset.mem_filter.mpr ⟨he, hu⟩
          simp [Finset.card_eq_zero.mp h0] at hmem
        obtain ⟨V₀, E₀, hV₀, hE₀, hend₀, hdeg₀, hdim⟩ :=
          ih (V'.erase v).card hV1_card (V'.erase v) E' hend' rfl
        exact ⟨V₀, E₀, hV₀.trans (Finset.erase_subset v V'), hE₀, hend₀, hdeg₀, hdim⟩
      · -- Delete degree-1 vertex `v` and its unique incident edge `e₀`
        obtain ⟨e₀, he₀_eq⟩ := Finset.card_eq_one.mp h1
        have he₀_mem : e₀ ∈ E'.filter fun e => H v e ≠ 0 := by
          rw [he₀_eq]; exact Finset.mem_singleton_self _
        have he₀E : e₀ ∈ E' := (Finset.mem_filter.mp he₀_mem).1
        have hHve₀ : H v e₀ ≠ 0 := (Finset.mem_filter.mp he₀_mem).2
        have hend' : ∀ e ∈ E'.erase e₀, ∀ u : Fin s, H u e ≠ 0 → u ∈ V'.erase v := by
          intro e he u hu
          have ⟨hne, heE⟩ := Finset.mem_erase.mp he
          refine Finset.mem_erase.mpr ⟨?_, hend e heE u hu⟩
          rintro rfl
          have hmem : e ∈ E'.filter fun e => H u e ≠ 0 := Finset.mem_filter.mpr ⟨heE, hu⟩
          rw [he₀_eq, Finset.mem_singleton] at hmem
          exact hne hmem
        have hker_eq : kerSubmodule H (E'.erase e₀) = kerSubmodule H E' := by
          apply le_antisymm
          · intro c ⟨hs, hk⟩
            exact ⟨fun e he => hs e (fun h => he (Finset.erase_subset e₀ E' h)), hk⟩
          · intro c ⟨hs, hk⟩
            refine ⟨fun e he => ?_, hk⟩
            by_cases hee : e = e₀
            · rw [hee]
              have hv0 := congrFun hk v
              simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hv0
              have hsingle : ∑ e' : Fin l, H v e' * c e' = H v e₀ * c e₀ := by
                refine Finset.sum_eq_single e₀ ?_ (fun h => absurd (Finset.mem_univ _) h)
                intro e' _ hne
                by_cases hE' : e' ∈ E'
                · by_cases hHv : H v e' ≠ 0
                  · have hmem : e' ∈ E'.filter fun e => H v e ≠ 0 :=
                      Finset.mem_filter.mpr ⟨hE', hHv⟩
                    rw [he₀_eq, Finset.mem_singleton] at hmem
                    exact absurd hmem hne
                  · simp [not_not.mp hHv]
                · simp [hs e' hE']
              rw [hsingle] at hv0
              exact (mul_eq_zero.mp hv0).resolve_left hHve₀
            · exact hs e (fun h => he (Finset.mem_erase.mpr ⟨hee, h⟩))
        obtain ⟨V₀, E₀, hV₀, hE₀, hend₀, hdeg₀, hdim⟩ :=
          ih (V'.erase v).card hV1_card (V'.erase v) (E'.erase e₀) hend' rfl
        rw [hker_eq] at hdim
        exact ⟨V₀, E₀, hV₀.trans (Finset.erase_subset v V'),
          hE₀.trans (Finset.erase_subset e₀ E'), hend₀, hdeg₀, hdim⟩

/-- Helper: elementary numeric inequality for `lem:graph-moore`.
For `n ≥ 1`, `B ≥ 4`, `g ≥ 8 * B * log(2n)`, if `v₀ ≤ n` and `(u - 1)^((g-1)/2) ≤ v₀`
with `u ≥ 2`, then `(u / 2 - 1) * v₀ + 1 ≤ v₀ / (2 * B) + 1`. -/
theorem moore_component_bound {n : ℕ} (hn : 1 ≤ n) {B g : ℝ} (hB : 4 ≤ B)
    (hg : 8 * B * Real.log (2 * (n : ℝ)) ≤ g)
    {v₀ : ℕ} (hv₀_le : v₀ ≤ n) {u : ℝ} (hu2 : 2 ≤ u)
    (hmoore : (u - 1) ^ ((Nat.floor g - 1) / 2) ≤ (v₀ : ℝ)) :
    (u / 2 - 1) * (v₀ : ℝ) + 1 ≤ (v₀ : ℝ) / (2 * B) + 1 := by
  have hlog2n : (0.69 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
    calc (0.69 : ℝ) ≤ Real.log 2 := by
          have := Real.log_two_gt_d9; linarith
      _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
  have hg_gt : 22 < g := by nlinarith
  have hg_floor : g - 1 < (Nat.floor g : ℝ) := by
    have := Nat.lt_floor_add_one g; linarith
  have hr_ge : g / 4 ≤ (((Nat.floor g - 1) / 2 : ℕ) : ℝ) := by
    have hf : 22 ≤ Nat.floor g := Nat.le_floor (by exact_mod_cast hg_gt.le)
    have hnat : Nat.floor g ≤ 2 * ((Nat.floor g - 1) / 2) + 2 := by omega
    have hcast : (Nat.floor g : ℝ) ≤ 2 * (((Nat.floor g - 1) / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast hnat
    linarith
  have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hu1_ge : 1 ≤ u - 1 := by linarith
  have hpow_le : (u - 1) ^ (g / 4) ≤ 2 * (n : ℝ) := by
    calc (u - 1) ^ (g / 4)
        ≤ (u - 1) ^ (((Nat.floor g - 1) / 2 : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu1_ge hr_ge
      _ = (u - 1) ^ ((Nat.floor g - 1) / 2) := Real.rpow_natCast _ _
      _ ≤ (v₀ : ℝ) := hmoore
      _ ≤ (n : ℝ) := by exact_mod_cast hv₀_le
      _ ≤ 2 * (n : ℝ) := by linarith
  have hlog_u : Real.log (u - 1) ≤ 1 / (2 * B) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hpow_le
    rw [Real.log_rpow (by linarith)] at h1
    have hg4_pos : 0 < g / 4 := by linarith
    have hB_pos : 0 < B := by linarith
    have h2 : g / 4 * Real.log (u - 1) ≤ g / 4 * (1 / (2 * B)) := by
      calc g / 4 * Real.log (u - 1)
          ≤ Real.log (2 * (n : ℝ)) := h1
        _ = (8 * B * Real.log (2 * (n : ℝ))) / 4 * (1 / (2 * B)) := by
            have : (8 * B * Real.log (2 * (n : ℝ))) / 4 * (1 / (2 * B)) = Real.log (2 * (n : ℝ)) := by
              field_simp [hB_pos.ne']; ring
            exact this.symm
        _ ≤ g / 4 * (1 / (2 * B)) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact le_of_mul_le_mul_left h2 hg4_pos
  have hexp_bound : Real.exp (1 / (2 * B)) ≤ 1 + 1 / B := by
    have hx_le : 1 / (2 * B) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hx_nn : 0 ≤ 1 / (2 * B) := by positivity
    have h := Real.exp_bound (show |1 / (2 * B)| ≤ 1 by rw [abs_of_nonneg hx_nn]; exact hx_le)
      (n := 2) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h
    have hB_pos : 0 < B := by linarith
    have hsq : |1 / (2 * B)| ^ 2 * (3 / 2) ≤ 1 / (2 * B) := by
      rw [abs_of_nonneg hx_nn]
      rw [show (1 / (2 * B)) ^ 2 * (3 / 2) = 3 / (8 * B ^ 2) by field_simp [hB_pos.ne']; ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hup := (abs_le.mp h).2
    have heq_rhs : 1 / (2 * B) + 1 / (2 * B) = 1 / B := by field_simp [hB_pos.ne']; ring
    have h3 : (|B|⁻¹ * 2⁻¹) ^ 2 * (3 / (2 * 2)) ≤ 1 / (2 * B) := by
      have hrew_sq : (|B|⁻¹ * 2⁻¹) ^ 2 * (3 / (2 * 2)) = 3 / (16 * B ^ 2) := by
        rw [abs_of_pos hB_pos]; field_simp [hB_pos.ne']; ring
      rw [hrew_sq, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hrew_x : B⁻¹ * 2⁻¹ = 1 / (2 * B) := by field_simp [hB_pos.ne']
    rw [hrew_x] at hup
    linarith
  have hu_le : u - 1 ≤ 1 + 1 / B := by
    calc u - 1 = Real.exp (Real.log (u - 1)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (1 / (2 * B)) := Real.exp_le_exp.mpr hlog_u
      _ ≤ 1 + 1 / B := hexp_bound
  have hv₀_nn : (0 : ℝ) ≤ (v₀ : ℝ) := Nat.cast_nonneg _
  have hhalf : u / 2 - 1 ≤ 1 / (2 * B) := by
    have : (1 / B) / 2 = 1 / (2 * B) := by field_simp [show B ≠ 0 by linarith]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hhalf hv₀_nn
  have hrew : (1 / (2 * B)) * (v₀ : ℝ) = (v₀ : ℝ) / (2 * B) := by ring
  linarith

/-- Final summation helper: `n / (2B) + n / g < n / B` for `g ≥ 8 B ln(2n)` and `n ≥ 1`. -/
theorem moore_final_sum_lt {n : ℕ} (hn : 1 ≤ n) {B g : ℝ} (hB : 0 < B)
    (hg : 8 * B * Real.log (2 * (n : ℝ)) ≤ g) :
    (n : ℝ) / (2 * B) + (n : ℝ) / g < (n : ℝ) / B := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2n : (0.69 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
    calc (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
  have h2B_lt_g : 2 * B < g := by nlinarith
  have h1 : (n : ℝ) / g < (n : ℝ) / (2 * B) :=
    div_lt_div_of_pos_left hn_pos (by linarith) h2B_lt_g
  have hsum : (n : ℝ) / (2 * B) + (n : ℝ) / (2 * B) = (n : ℝ) / B := by
    field_simp [hB.ne']; ring
  linarith

/-! Simple-graph extraction, connected-component cycle-space bound, and `lem:graph-moore`. -/
section GraphMooreMain

/-- Helper: among two distinct elements in a 2-element set, any third element equals one of them. -/
private theorem third_of_pair {α : Type*} {x y z a b : α} (hxy : x ≠ y)
    (hx : x = a ∨ x = b) (hy : y = a ∨ y = b) (hz : z = a ∨ z = b) :
    z = x ∨ z = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact absurd rfl hxy
  · exact absurd rfl hxy
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact Or.inr rfl
  · exact Or.inl rfl
  · exact absurd rfl hxy
  · exact absurd rfl hxy

/-- Helper: every column of Hamming weight `2` has exactly two nonzero rows. -/
theorem col_eq_pair_of_weight_two {s : ℕ} (f : Fin s → ZMod 2) (hw : binWeight f = 2) :
    ∃ u v : Fin s, u ≠ v ∧ ∀ x : Fin s, f x ≠ 0 ↔ x = u ∨ x = v := by
  classical
  have hcard : (Finset.univ.filter fun x : Fin s => f x ≠ 0).card = 2 := hw
  obtain ⟨u, v, huv, heq⟩ := Finset.card_eq_two.mp hcard
  refine ⟨u, v, huv, fun x => ?_⟩
  have hmem : x ∈ Finset.univ.filter (fun x : Fin s => f x ≠ 0) ↔ x ∈ ({u, v} : Finset (Fin s)) := by
    rw [heq]
  simpa using hmem

/-- Helper: nonzero entries of `ZMod 2` equal `1`. -/
theorem zmod2_eq_one_of_ne_zero {a : ZMod 2} (ha : a ≠ 0) : a = 1 := by
  have := a.val_lt
  have hv : a.val ≠ 0 := fun hv => ha (by
    have := ZMod.natCast_zmod_val a; rw [hv] at this; simpa using this.symm)
  have hv1 : a.val = 1 := by omega
  exact (ZMod.natCast_zmod_val a).symm.trans (by simp [hv1])

/-- Helper: in a finite simple graph with minimum degree `≥ 2`, there exists an NB walk
of every length `k : ℕ` starting from any vertex `v`. -/
theorem exists_nbPath_of_minDeg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v) (v : V) :
    ∀ k : ℕ, ∃ p : NBPath G k, p.start = v := by
  intro k
  induction k with
  | zero =>
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]; have := hdeg v; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨(v, w), ⟨(SimpleGraph.mem_neighborFinset G v w).mp hw⟩⟩, rfl⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    have hcard : 0 < ((G.neighborFinset p.curr).erase p.prev).card := by
      rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr p.adj_prev_curr.symm),
        SimpleGraph.card_neighborFinset_eq_degree]
      have := hdeg p.curr; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard
    refine ⟨(nbPathSuccEquiv G k).symm ⟨p, ⟨w, (SimpleGraph.mem_neighborFinset G _ _).mp
      (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩⟩, ?_⟩
    exact hp

/-- A nonempty finite simple graph with minimum degree `≥ 2` and girth `≥ g` (`g ≥ 3`)
has at least `g` vertices. -/
theorem card_ge_girth_of_minDeg {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v)
    (hne : Nonempty V) {g : ℕ} (hg3 : 3 ≤ g) (hg : GirthAtLeast G g) :
    g ≤ Fintype.card V := by
  obtain ⟨v⟩ := hne
  obtain ⟨p, _⟩ := exists_nbPath_of_minDeg G hdeg v (g - 2)
  have hk : (g - 2) + 1 < g := by omega
  have hnd : p.verts.Nodup := nbPath_verts_nodup_of_girth G g hg hk p
  have hlen : p.verts.length = g := by rw [p.verts_length]; omega
  calc g = p.verts.length := hlen.symm
    _ = p.verts.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ Fintype.card V := Finset.card_le_univ _

/-- Main cycle-space upper bound on a pruned 2-core with no cycles of length `< g`:
`finrank (kerSubmodule H E₀) < n / B`. -/
theorem kerSubmodule_lt_of_two_core {s l n : ℕ} (hn : 1 ≤ n)
    (H : Matrix (Fin s) (Fin l) (ZMod 2))
    (hcol : ∀ e : Fin l, binWeight (fun v => H v e) = 2)
    (V₀ : Finset (Fin s)) (E₀ : Finset (Fin l)) (hV0_le_n : V₀.card ≤ n)
    (hend : ∀ e ∈ E₀, ∀ v : Fin s, H v e ≠ 0 → v ∈ V₀)
    (hdeg : ∀ v ∈ V₀, 2 ≤ (E₀.filter fun e => H v e ≠ 0).card)
    {B g : ℝ} (hB : 4 ≤ B) (hg : 8 * B * Real.log (2 * (n : ℝ)) ≤ g)
    (hns : NoShortCycles H E₀ (Nat.floor g)) :
    (Module.finrank (ZMod 2) (kerSubmodule H E₀) : ℝ) < (n : ℝ) / B := by
  classical
  have hlog2n : (0.69 : ℝ) ≤ Real.log (2 * (n : ℝ)) := by
    calc (0.69 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
      _ ≤ Real.log (2 * (n : ℝ)) := Real.log_le_log (by norm_num) (by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith)
  have hg_gt : 22 < g := by nlinarith
  have hg_nat : 22 ≤ Nat.floor g := Nat.le_floor (by exact_mod_cast hg_gt.le)
  have hno_par : ∀ e₁ ∈ E₀, ∀ e₂ ∈ E₀, e₁ ≠ e₂ →
      ¬ (∀ v : Fin s, H v e₁ = H v e₂) := by
    intro e₁ he₁ e₂ he₂ hne heq
    apply hns {e₁, e₂}
    · intro e he; rcases Finset.mem_insert.mp he with rfl | h
      · exact he₁
      · rw [Finset.mem_singleton.mp h]; exact he₂
    · exact ⟨e₁, Finset.mem_insert_self _ _⟩
    · rw [Finset.card_pair hne]; omega
    · intro v
      rw [Finset.sum_pair hne, heq v]
      exact CharTwo.add_self_eq_zero _
  -- Build the simple graph `G` on `V₀`
  let G : SimpleGraph V₀ :=
    { Adj := fun u v => u ≠ v ∧ ∃ e ∈ E₀, H u.val e ≠ 0 ∧ H v.val e ≠ 0
      symm := ⟨fun _ _ ⟨hne, e, he, hu, hv⟩ => ⟨hne.symm, e, he, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hedge_unique : ∀ u v : V₀, G.Adj u v →
      ∃! e : Fin l, e ∈ E₀ ∧ H u.val e ≠ 0 ∧ H v.val e ≠ 0 := by
    intro u v ⟨hne, e₁, he₁, hu₁, hv₁⟩
    refine ⟨e₁, ⟨he₁, hu₁, hv₁⟩, ?_⟩
    intro e₂ ⟨he₂, hu₂, hv₂⟩
    by_contra hne_e
    apply hno_par e₂ he₂ e₁ he₁ hne_e
    obtain ⟨a₁, b₁, hab₁, hpair₁⟩ := col_eq_pair_of_weight_two (fun x => H x e₁) (hcol e₁)
    obtain ⟨a₂, b₂, hab₂, hpair₂⟩ := col_eq_pair_of_weight_two (fun x => H x e₂) (hcol e₂)
    have hset : ∀ x : Fin s, (x = a₁ ∨ x = b₁) ↔ (x = u.val ∨ x = v.val) := by
      intro x
      have huv : u.val ≠ v.val := fun h => hne (Subtype.ext h)
      have hu1' := (hpair₁ u.val).mp hu₁
      have hv1' := (hpair₁ v.val).mp hv₁
      rcases hu1' with h1 | h1 <;> rcases hv1' with h2 | h2
      · exact absurd (h1.trans h2.symm) huv
      · rw [← h1, ← h2]
      · rw [← h1, ← h2]; exact or_comm
      · exact absurd (h1.trans h2.symm) huv
    have hset2 : ∀ x : Fin s, (x = a₂ ∨ x = b₂) ↔ (x = u.val ∨ x = v.val) := by
      intro x
      have huv : u.val ≠ v.val := fun h => hne (Subtype.ext h)
      have hu2' := (hpair₂ u.val).mp hu₂
      have hv2' := (hpair₂ v.val).mp hv₂
      rcases hu2' with h1 | h1 <;> rcases hv2' with h2 | h2
      · exact absurd (h1.trans h2.symm) huv
      · rw [← h1, ← h2]
      · rw [← h1, ← h2]; exact or_comm
      · exact absurd (h1.trans h2.symm) huv
    intro x
    have hiff : H x e₂ ≠ 0 ↔ H x e₁ ≠ 0 := by
      rw [hpair₂ x, hset2 x, ← hset x, ← hpair₁ x]
    by_cases hx : H x e₁ = 0
    · rw [hx]; by_contra h; exact (hiff.mp h) hx
    · rw [zmod2_eq_one_of_ne_zero hx, zmod2_eq_one_of_ne_zero (hiff.mpr hx)]
  have hG_deg : ∀ u : V₀, G.degree u = (E₀.filter fun e => H u.val e ≠ 0).card := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij
      (fun v hv => ((SimpleGraph.mem_neighborFinset G u v).mp hv).2.choose) ?_ ?_ ?_
    · intro v hv
      have hspec := ((SimpleGraph.mem_neighborFinset G u v).mp hv).2.choose_spec
      exact Finset.mem_filter.mpr ⟨hspec.1, hspec.2.1⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := ((SimpleGraph.mem_neighborFinset G u v₁).mp hv₁)
      have h2 := ((SimpleGraph.mem_neighborFinset G u v₂).mp hv₂)
      have hs1 := h1.2.choose_spec
      have hs2 := h2.2.choose_spec
      rw [← heq] at hs2
      obtain ⟨a, b, hab, hp⟩ := col_eq_pair_of_weight_two (fun x => H x h1.2.choose) (hcol _)
      have hu' := (hp u.val).mp hs1.2.1
      have hv1' := (hp v₁.val).mp hs1.2.2
      have hv2' := (hp v₂.val).mp hs2.2.2
      have huv1 : u.val ≠ v₁.val := fun h => h1.1 (Subtype.ext h)
      have huv2 : u.val ≠ v₂.val := fun h => h2.1 (Subtype.ext h)
      apply Subtype.ext
      rcases hu' with h | h <;> rcases hv1' with h' | h' <;> rcases hv2' with h'' | h''
      · exact absurd (h.trans h'.symm) huv1
      · exact absurd (h.trans h'.symm) huv1
      · exact absurd (h.trans h''.symm) huv2
      · exact h'.trans h''.symm
      · exact h'.trans h''.symm
      · exact absurd (h.trans h''.symm) huv2
      · exact absurd (h.trans h'.symm) huv1
      · exact absurd (h.trans h'.symm) huv1
    · intro e he
      have hmem := Finset.mem_filter.mp he
      obtain ⟨a, b, hab, hp⟩ := col_eq_pair_of_weight_two (fun x => H x e) (hcol e)
      have hu' := (hp u.val).mp hmem.2
      obtain ⟨v, hv_ne, hv_nz⟩ : ∃ v : V₀, u ≠ v ∧ H v.val e ≠ 0 := by
        rcases hu' with h | h
        · exact ⟨⟨b, hend e hmem.1 b ((hp b).mpr (Or.inr rfl))⟩,
            fun heq => hab (h.symm.trans (congrArg Subtype.val heq)),
            (hp b).mpr (Or.inr rfl)⟩
        · exact ⟨⟨a, hend e hmem.1 a ((hp a).mpr (Or.inl rfl))⟩,
            fun heq => hab ((congrArg Subtype.val heq).symm.trans h),
            (hp a).mpr (Or.inl rfl)⟩
      have hadj : G.Adj u v := ⟨hv_ne, e, hmem.1, hmem.2, hv_nz⟩
      refine ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr hadj, ?_⟩
      obtain ⟨_, _, huniq⟩ := hedge_unique u v hadj
      exact (huniq _ hadj.2.choose_spec).trans (huniq e ⟨hmem.1, hmem.2, hv_nz⟩).symm
  have hG_deg2 : ∀ u : V₀, 2 ≤ G.degree u := fun u => by
    rw [hG_deg u]; exact hdeg u.val u.property
  -- Girth of `G` is at least `Nat.floor g`
  have hG_girth : GirthAtLeast G (Nat.floor g) := by
    intro cyc hge3 hlt hnd hchain hne hclose
    let L := cyc.length
    have hL3 : 3 ≤ L := hge3
    have hadj_idx : ∀ i : Fin L, G.Adj (cyc[i.val]'i.isLt) (cyc[(i.val + 1) % L]'(Nat.mod_lt _ (by omega))) := by
      intro ⟨i, hi⟩
      by_cases hlast : i + 1 < L
      · simpa [Nat.mod_eq_of_lt hlast] using List.isChain_iff_getElem.mp hchain i hlast
      · have hieq : i = L - 1 := by omega
        have hmod : (i + 1) % L = 0 := by rw [hieq, show L - 1 + 1 = L by omega, Nat.mod_self]
        simp only [hmod]
        have h1 : cyc[i]'hi = cyc.getLast hne := by rw [List.getLast_eq_getElem]; congr 1
        have h2 : cyc[0]'(by omega) = cyc.head hne := (List.head_eq_getElem_zero hne).symm
        rw [h1, h2]; exact hclose
    let edgeOf : Fin L → Fin l := fun i => (hadj_idx i).2.choose
    have hedge_mem : ∀ i : Fin L, edgeOf i ∈ E₀ ∧
        H (cyc[i.val]'i.isLt).val (edgeOf i) ≠ 0 ∧
        H (cyc[(i.val + 1) % L]'(Nat.mod_lt _ (by omega))).val (edgeOf i) ≠ 0 :=
      fun i => (hadj_idx i).2.choose_spec
    have hedge_inj : Function.Injective edgeOf := by
      intro i j hij
      by_contra hne_ij
      have hpair_i := col_eq_pair_of_weight_two (fun x => H x (edgeOf i)) (hcol (edgeOf i))
      have hi1 := (hedge_mem i).2.1
      have hi2 := (hedge_mem i).2.2
      have hj1 : H (cyc[j.val]'j.isLt).val (edgeOf i) ≠ 0 := by rw [hij]; exact (hedge_mem j).2.1
      have hj2 : H (cyc[(j.val + 1) % L]'(Nat.mod_lt _ (by omega))).val (edgeOf i) ≠ 0 := by
        rw [hij]; exact (hedge_mem j).2.2
      have hne_i : cyc[i.val]'i.isLt ≠ cyc[(i.val + 1) % L]'(Nat.mod_lt _ (by omega)) :=
        G.ne_of_adj (hadj_idx i)
      have hset_i : ∀ u : V₀, H u.val (edgeOf i) ≠ 0 →
          u = cyc[i.val]'i.isLt ∨ u = cyc[(i.val + 1) % L]'(Nat.mod_lt _ (by omega)) := by
        intro u hu
        have : ∀ {a b : Fin s}, H a (edgeOf i) ≠ 0 → H b (edgeOf i) ≠ 0 → a ≠ b →
            ∀ x : Fin s, H x (edgeOf i) ≠ 0 → x = a ∨ x = b := by
          intro a b ha hb hab x hx
          obtain ⟨r1, r2, _, hp⟩ := hpair_i
          exact third_of_pair hab ((hp a).mp ha) ((hp b).mp hb) ((hp x).mp hx)
        rcases this hi1 hi2 (fun h => hne_i (Subtype.ext h)) u.val hu with h | h
        · exact Or.inl (Subtype.ext h)
        · exact Or.inr (Subtype.ext h)
      have hj1_or := hset_i _ hj1
      have hj2_or := hset_i _ hj2
      have hnd_inj := List.nodup_iff_injective_getElem.mp hnd
      rcases hj1_or with hj1' | hj1'
      · have : j.val = i.val := congrArg Fin.val (hnd_inj (a₁ := ⟨j.val, j.isLt⟩) (a₂ := ⟨i.val, i.isLt⟩) hj1')
        exact hne_ij (Fin.ext this.symm)
      · rcases hj2_or with hj2' | hj2'
        · have hj1_eq : j.val = (i.val + 1) % L :=
            congrArg Fin.val (hnd_inj (a₁ := ⟨j.val, j.isLt⟩) (a₂ := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) hj1')
          have hj2_eq : (j.val + 1) % L = i.val :=
            congrArg Fin.val (hnd_inj (a₁ := ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨i.val, i.isLt⟩) hj2')
          have h2 : (i.val + 2) % L = i.val := by
            have hL3 : 3 ≤ L := hge3
            have hadd : (i.val + 1 + 1) % L = ((i.val + 1) % L + 1) % L := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < L by omega)]
            rw [show i.val + 2 = i.val + 1 + 1 by omega, hadd, ← hj1_eq, hj2_eq]
          have hL3 : 3 ≤ L := hge3
          have hlt_i : i.val < L := i.isLt
          by_cases h1 : i.val + 2 < L
          · rw [Nat.mod_eq_of_lt h1] at h2; omega
          · have h3 : (i.val + 2) % L = i.val + 2 - L := by
              have hlt_sub : i.val + 2 - L < L := by omega
              calc (i.val + 2) % L
                  = ((i.val + 2 - L) + L) % L := by congr 1; omega
                _ = (i.val + 2 - L) % L := Nat.add_mod_right _ _
                _ = i.val + 2 - L := Nat.mod_eq_of_lt hlt_sub
            rw [h3] at h2; omega
        · have h1 := congrArg Fin.val (hnd_inj (a₁ := ⟨j.val, j.isLt⟩) (a₂ := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) hj1')
          have h2 := congrArg Fin.val (hnd_inj (a₁ := ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) hj2')
          have hlt_j : j.val < L := j.isLt
          have heq_mod : (j.val + 1) % L = j.val := h2.trans h1.symm
          by_cases h3 : j.val + 1 < L
          · rw [Nat.mod_eq_of_lt h3] at heq_mod; omega
          · have hjL : j.val = L - 1 := by omega
            rw [hjL, show L - 1 + 1 = L by omega, Nat.mod_self] at heq_mod; omega
    let C : Finset (Fin l) := Finset.univ.image edgeOf
    have hCE : C ⊆ E₀ := by
      intro e he
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp he
      exact (hedge_mem i).1
    have hCne : C.Nonempty := ⟨edgeOf ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
    have hCcard : C.card = L := by
      rw [Finset.card_image_of_injective _ hedge_inj, Finset.card_univ, Fintype.card_fin]
    have hCcyc : ∀ v : Fin s, ∑ e ∈ C, H v e = 0 := by
      intro v
      rw [Finset.sum_image fun _ _ _ _ h => hedge_inj h]
      by_cases hv : v ∈ V₀
      · let u : V₀ := ⟨v, hv⟩
        by_cases hu : ∃ k : Fin L, cyc[k.val] = u
        · obtain ⟨k, hk⟩ := hu
          have hnd_inj := List.nodup_iff_injective_getElem.mp hnd
          let kprev : Fin L := ⟨(k.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
          have hkprev_ne : kprev ≠ k := by
            intro h
            have hval : (k.val + L - 1) % L = k.val := congrArg Fin.val h
            have hlt_k : k.val < L := k.isLt
            by_cases hk0 : k.val = 0
            · rw [hk0, zero_add, Nat.mod_eq_of_lt (by omega)] at hval; omega
            · rw [show k.val + L - 1 = (k.val - 1) + L by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)] at hval; omega
          have hkprev_next : (kprev.val + 1) % L = k.val := by
            dsimp [kprev]
            rw [Nat.mod_add_mod]
            have : k.val + L - 1 + 1 = k.val + L := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
          have hsum2 : ∑ i : Fin L, H v (edgeOf i) = H v (edgeOf k) + H v (edgeOf kprev) := by
            rw [← Finset.sum_subset (Finset.subset_univ ({k, kprev} : Finset (Fin L)))]
            · exact Finset.sum_pair hkprev_ne.symm
            · intro i _ hi
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              by_contra hnz
              have hne_i : cyc[i.val]'i.isLt ≠ cyc[(i.val + 1) % L]'(Nat.mod_lt _ (by omega)) :=
                G.ne_of_adj (hadj_idx i)
              obtain ⟨a, b, hab, hp⟩ := col_eq_pair_of_weight_two (fun x => H x (edgeOf i)) (hcol (edgeOf i))
              have h1 := (hp _).mp (hedge_mem i).2.1
              have h2 := (hp _).mp (hedge_mem i).2.2
              have h3 := (hp v).mp hnz
              have hor : u = cyc[i.val]'i.isLt ∨ u = cyc[(i.val + 1) % L]'(Nat.mod_lt _ (by omega)) := by
                have hne_ab : (cyc[i.val]'i.isLt).val ≠ (cyc[(i.val + 1) % L]'(Nat.mod_lt _ (by omega))).val :=
                  fun h => hne_i (Subtype.ext h)
                have hpair_sub : ∀ x : Fin s, H x (edgeOf i) ≠ 0 →
                    x = (cyc[i.val]'i.isLt).val ∨ x = (cyc[(i.val + 1) % L]'(Nat.mod_lt _ (by omega))).val := by
                  intro x hx
                  exact third_of_pair hne_ab
                    ((hp _).mp (hedge_mem i).2.1)
                    ((hp _).mp (hedge_mem i).2.2)
                    ((hp x).mp hx)
                rcases hpair_sub v hnz with h | h
                · exact Or.inl (Subtype.ext h)
                · exact Or.inr (Subtype.ext h)
              rcases hor with h | h
              · have := congrArg Fin.val (hnd_inj (a₁ := ⟨i.val, i.isLt⟩) (a₂ := ⟨k.val, k.isLt⟩) (h.symm.trans hk.symm))
                exact hi.1 (Fin.ext this)
              · have hstep := congrArg Fin.val (hnd_inj (a₁ := ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨k.val, k.isLt⟩) (h.symm.trans hk.symm))
                apply hi.2; apply Fin.ext; dsimp [kprev]
                have hlt_i : i.val < L := i.isLt
                have hlt_k : k.val < L := k.isLt
                have hstep' : (i.val + 1) % L = k.val := hstep
                by_cases hwrap : i.val + 1 < L
                · rw [Nat.mod_eq_of_lt hwrap] at hstep'
                  have hk_eq : k.val + L - 1 = i.val + L := by omega
                  rw [hk_eq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_i]
                · have hiL : i.val = L - 1 := by omega
                  rw [hiL, show L - 1 + 1 = L by omega, Nat.mod_self] at hstep'
                  have hk0 : k.val = 0 := hstep'.symm
                  rw [hk0, zero_add]
                  have hlt_sub : L - 1 < L := by omega
                  rw [Nat.mod_eq_of_lt hlt_sub]
                  exact hiL
          have h1 : H v (edgeOf k) = 1 := zmod2_eq_one_of_ne_zero (by
            have hkval : (cyc[k.val]'k.isLt).val = v := congrArg Subtype.val hk
            rw [← hkval]; exact (hedge_mem k).2.1)
          have h2 : H v (edgeOf kprev) = 1 := zmod2_eq_one_of_ne_zero (by
            have hkval : (cyc[(kprev.val + 1) % L]'(Nat.mod_lt _ (by omega))).val = v := by
              have hidx : cyc[(kprev.val + 1) % L]'(Nat.mod_lt _ (by omega)) = cyc[k.val]'k.isLt := by
                congr 1
              rw [hidx]; exact congrArg Subtype.val hk
            rw [← hkval]; exact (hedge_mem kprev).2.2)
          rw [hsum2, h1, h2]
          exact CharTwo.add_self_eq_zero 1
        · apply Finset.sum_eq_zero; intro i _
          by_contra hnz
          have hne_i : cyc[i.val]'i.isLt ≠ cyc[(i.val + 1) % L]'(Nat.mod_lt _ (by omega)) :=
            G.ne_of_adj (hadj_idx i)
          obtain ⟨a, b, hab, hp⟩ := col_eq_pair_of_weight_two (fun x => H x (edgeOf i)) (hcol (edgeOf i))
          have h1 := (hp _).mp (hedge_mem i).2.1
          have h2 := (hp _).mp (hedge_mem i).2.2
          have h3 := (hp v).mp hnz
          have hne_ab : (cyc[i.val]'i.isLt).val ≠ (cyc[(i.val + 1) % L]'(Nat.mod_lt _ (by omega))).val :=
            fun h => hne_i (Subtype.ext h)
          have hpair_sub : v = (cyc[i.val]'i.isLt).val ∨ v = (cyc[(i.val + 1) % L]'(Nat.mod_lt _ (by omega))).val :=
            third_of_pair hne_ab h1 h2 h3
          rcases hpair_sub with h | h
          · exact hu ⟨i, Subtype.ext h.symm⟩
          · exact hu ⟨⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩, Subtype.ext h.symm⟩
      · apply Finset.sum_eq_zero; intro i _
        by_contra hnz; exact hv (hend _ (hedge_mem i).1 v hnz)
    exact hns C hCE hCne (hCcard ▸ hlt) hCcyc
  -- Handle empty `V₀` trivially
  by_cases hV0_empty : IsEmpty V₀
  · have hE0_empty : E₀ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      obtain ⟨a, _, _, hp⟩ := col_eq_pair_of_weight_two (fun x => H x e) (hcol e)
      exact hV0_empty.false ⟨a, hend e he a ((hp a).mpr (Or.inl rfl))⟩
    have hker0 : Module.finrank (ZMod 2) (kerSubmodule H E₀) = 0 := by
      rw [hE0_empty]
      have : kerSubmodule H ∅ = ⊥ := by
        ext c; simp only [kerSubmodule, Submodule.mem_mk, AddSubmonoid.mem_mk,
          AddSubsemigroup.mem_mk, Set.mem_setOf_eq, Finset.notMem_empty, not_false_eq_true,
          forall_true_left, Submodule.mem_bot]
        exact ⟨fun h => funext h.1, fun h => ⟨fun _ => by simp [h], by simp [h]⟩⟩
      rw [this, finrank_bot]
    rw [hker0, Nat.cast_zero]
    exact div_pos (Nat.cast_pos.mpr (by omega)) (by linarith)
  -- Nonempty `V₀`: sum over connected components of `G`
  have hcomp_bound : ∀ K : G.ConnectedComponent,
      let VK : Finset V₀ := Finset.univ.filter fun u : V₀ => G.connectedComponentMk u = K
      let EK : Finset (Fin l) := E₀.filter fun e => ∃ u ∈ VK, H u.val e ≠ 0
      (Module.finrank (ZMod 2) (kerSubmodule H EK) : ℝ) ≤ (VK.card : ℝ) / (2 * B) + 1 := by
    intro K
    dsimp only
    set VK : Finset V₀ := Finset.univ.filter fun u : V₀ => G.connectedComponentMk u = K
    set EK : Finset (Fin l) := E₀.filter fun e => ∃ u ∈ VK, H u.val e ≠ 0
    have hVK_closed : ∀ u ∈ VK, ∀ v : V₀, G.Adj u v → v ∈ VK := by
      intro u hu v huv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : G.connectedComponentMk u = K := (Finset.mem_filter.mp hu).2
      rw [← h1]
      exact (SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable)
    have hEK_end : ∀ e ∈ EK, ∀ v : Fin s, H v e ≠ 0 → ∃ u ∈ VK, u.val = v := by
      intro e he v hv
      have ⟨he0, u, hu, huv⟩ := Finset.mem_filter.mp he
      let w : V₀ := ⟨v, hend e he0 v hv⟩
      by_cases huw : u = w
      · exact ⟨u, hu, congrArg Subtype.val huw⟩
      · exact ⟨w, hVK_closed u hu w ⟨huw, e, he0, huv, hv⟩, rfl⟩
    -- Component graph `GK` on `VK`
    let GK : SimpleGraph VK :=
      { Adj := fun u v => G.Adj u.val v.val
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun u h => G.loopless.irrefl u.val h⟩ }
    have hGK_conn : GK.Connected := by
      have hne_K : Nonempty VK := by
        obtain ⟨u, hu⟩ := K.nonempty_supp
        exact ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩⟩
      refine ⟨fun u v => ?_⟩
      have h1 : G.connectedComponentMk u.val = K := (Finset.mem_filter.mp u.property).2
      have h2 : G.connectedComponentMk v.val = K := (Finset.mem_filter.mp v.property).2
      have hr : G.Reachable u.val v.val := SimpleGraph.ConnectedComponent.eq.mp (h1.trans h2.symm)
      obtain ⟨w⟩ := hr
      have lift : ∀ {a b : V₀} (p : G.Walk a b) (ha : a ∈ VK) (hb : b ∈ VK),
          GK.Walk ⟨a, ha⟩ ⟨b, hb⟩ := by
        intro a b p
        induction p with
        | nil => intro ha _; exact SimpleGraph.Walk.nil
        | cons hadj rest ih =>
          intro ha hb
          have hc : _ ∈ VK := hVK_closed _ ha _ hadj
          exact SimpleGraph.Walk.cons hadj (ih hc hb)
      exact ⟨lift w u.property v.property⟩
    have hGK_deg : ∀ u : VK, GK.degree u = G.degree u.val := by
      intro u
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv ⊢; exact hv
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro v hv
        rw [SimpleGraph.mem_neighborFinset] at hv
        exact ⟨⟨v, hVK_closed u.val u.property v hv⟩,
          (SimpleGraph.mem_neighborFinset GK _ _).mpr hv, rfl⟩
    have hGK_deg2 : ∀ u : VK, 2 ≤ GK.degree u := fun u => by
      rw [hGK_deg u]; exact hG_deg2 u.val
    have hGK_girth : GirthAtLeast GK (Nat.floor g) := by
      intro cyc hge3 hlt hnd hchain hne hclose
      exact hG_girth (cyc.map Subtype.val) (by simpa using hge3) (by simpa using hlt)
        (hnd.map Subtype.val_injective)
        (List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) hchain)
        (by simpa using hne)
        (by simpa [List.head_map, List.getLast_map] using hclose)
    have hGK_ne : Nonempty VK := by
      obtain ⟨u, hu⟩ := K.nonempty_supp
      exact ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩⟩
    -- Cycle-space upper bound `finrank (kerSubmodule H EK) ≤ EK.card - VK.card + 1`
    have hcyc_le : Module.finrank (ZMod 2) (kerSubmodule H EK) + VK.card ≤ EK.card + 1 := by
      let HK : Matrix VK EK (ZMod 2) := fun u e => H u.val.val e.val
      have hker_eq : Module.finrank (ZMod 2) (kerSubmodule H EK) =
          Module.finrank (ZMod 2) (LinearMap.ker HK.mulVecLin) := by
        let φ : kerSubmodule H EK →ₗ[ZMod 2] LinearMap.ker HK.mulVecLin :=
          { toFun := fun c => ⟨fun e => c.val e.val, by
              funext u
              have hu := congrFun c.property.2 u.val.val
              simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hu ⊢
              change ∑ e : EK, H u.val.val e.val * c.val e.val = 0
              rw [← hu]
              rw [Finset.sum_coe_sort EK (fun e => H u.val.val e * c.val e)]
              exact Finset.sum_subset (Finset.subset_univ EK) fun e _ he => by
                simp [c.property.1 e he]⟩
            map_add' := fun _ _ => by ext e; rfl
            map_smul' := fun _ _ => by ext e; rfl }
        have hbij : Function.Bijective φ := by
          constructor
          · intro c₁ c₂ h
            apply Subtype.ext; funext e
            by_cases he : e ∈ EK
            · exact congrFun (congrArg Subtype.val h) ⟨e, he⟩
            · rw [c₁.property.1 e he, c₂.property.1 e he]
          · intro ⟨d, hd⟩
            let c : Fin l → ZMod 2 := fun e => if he : e ∈ EK then d ⟨e, he⟩ else 0
            have hc : c ∈ kerSubmodule H EK := by
              refine ⟨fun e he => dite_eq_right he, ?_⟩
              funext v
              simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
              by_cases hv : ∃ u ∈ VK, u.val = v
              · obtain ⟨u, hu, rfl⟩ := hv
                have hu0 := congrFun hd ⟨u, hu⟩
                simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hu0
                change ∑ e : Fin l, H u.val e * c e = 0
                rw [← hu0]
                rw [← Finset.sum_subset (Finset.subset_univ EK) fun e _ he => by simp [c, he]]
                rw [← Finset.sum_coe_sort EK (fun e => H u.val e * c e)]
                exact Finset.sum_congr rfl fun e _ => by
                  dsimp only [HK, c]; rw [dif_pos e.property]
              · apply Finset.sum_eq_zero; intro e _
                by_cases he : e ∈ EK
                · have : H v e = 0 := by
                    by_contra hnz; exact hv (hEK_end e he v hnz)
                  simp [this]
                · simp [c, he]
            refine ⟨⟨c, hc⟩, ?_⟩
            apply Subtype.ext; funext e; simp [φ, c, e.property]
        exact (LinearEquiv.ofBijective φ hbij).finrank_eq
      -- `finrank (ker HKᵀ) ≤ 1` because any vector in `ker HKᵀ` is constant on `VK`
      have hkerT_le : Module.finrank (ZMod 2) (LinearMap.ker HKᵀ.mulVecLin) ≤ 1 := by
        obtain ⟨u₀⟩ := hGK_ne
        let ev : LinearMap.ker HKᵀ.mulVecLin →ₗ[ZMod 2] ZMod 2 :=
          { toFun := fun y => y.val u₀
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hinj : Function.Injective ev := by
          rw [injective_iff_map_eq_zero]
          intro ⟨y, hy⟩ hy0
          apply Subtype.ext; funext u
          have hconst : ∀ v : VK, y v = y u₀ := by
            intro v
            obtain ⟨w⟩ := hGK_conn.preconnected u₀ v
            have hwalk : ∀ {a b : VK}, GK.Walk a b → y a = y b := by
              intro a b p
              induction p with
              | nil => rfl
              | @cons a b c hab _ ih =>
                have hab_eq : y a = y b := by
                  obtain ⟨hne_ab', e, he, ha, hb⟩ := hab
                  have heK : e ∈ EK := Finset.mem_filter.mpr ⟨he, a.val, a.property, ha⟩
                  have he0 := congrFun hy ⟨e, heK⟩
                  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
                    Pi.zero_apply] at he0
                  change ∑ x : VK, H x.val.val e * y x = 0 at he0
                  obtain ⟨r₁, r₂, hr12, hp⟩ := col_eq_pair_of_weight_two (fun x => H x e) (hcol e)
                  have hne_ab : a.val.val ≠ b.val.val := fun h => hne_ab' (Subtype.ext h)
                  have ha' := (hp _).mp ha
                  have hb' := (hp _).mp hb
                  have hpair : ∑ x : VK, H x.val.val e * y x = H a.val.val e * y a + H b.val.val e * y b := by
                    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset VK))]
                    · exact Finset.sum_pair (fun h => hne_ab (congrArg (fun z : VK => z.val.val) h))
                    · intro x _ hx
                      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
                      by_cases hHx : H x.val.val e = 0
                      · simp [hHx]
                      · exfalso
                        have hx' := (hp _).mp hHx
                        have hpair_sub : x.val.val = a.val.val ∨ x.val.val = b.val.val :=
                          third_of_pair hne_ab ha' hb' hx'
                        rcases hpair_sub with h | h
                        · exact hx.1 (Subtype.ext (Subtype.ext h))
                        · exact hx.2 (Subtype.ext (Subtype.ext h))
                  rw [hpair, zmod2_eq_one_of_ne_zero ha, zmod2_eq_one_of_ne_zero hb,
                    one_mul, one_mul] at he0
                  exact CharTwo.add_eq_zero.mp he0
                exact hab_eq.trans ih
            exact (hwalk w).symm
          exact (hconst u).trans hy0
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        simpa [Module.finrank_self] using hle
      have hrank1 := HK.mulVecLin.finrank_range_add_finrank_ker
      have hrank2 := HKᵀ.mulVecLin.finrank_range_add_finrank_ker
      rw [Module.finrank_pi, Fintype.card_coe] at hrank1 hrank2
      have hrt : Module.finrank (ZMod 2) (LinearMap.range HKᵀ.mulVecLin) =
          Module.finrank (ZMod 2) (LinearMap.range HK.mulVecLin) := by
        exact Matrix.rank_transpose HK
      rw [hker_eq]
      omega
    -- Apply Alon–Hoory–Linial (`GraphMoore.alon_hoory_linial`) to `GK`
    have hahl := GraphMoore.alon_hoory_linial GK hGK_deg2 hGK_ne (by omega : 3 ≤ Nat.floor g) hGK_girth
    have hdir : (Fintype.card (DirEdge GK) : ℝ) = 2 * (EK.card : ℝ) := by
      have hsum : ∑ u : VK, GK.degree u = 2 * EK.card := by
        rw [Finset.sum_congr rfl fun u _ => by rw [hGK_deg u, hG_deg u.val]]
        have hcount : ∑ u : VK, (E₀.filter fun e => H u.val.val e ≠ 0).card =
            ∑ e ∈ EK, (VK.filter fun u => H u.val e ≠ 0).card := by
          simp_rw [Finset.card_eq_sum_ones]
          have hL : ∑ u : VK, ∑ _e ∈ E₀.filter (fun e => H u.val.val e ≠ 0), 1 =
              ∑ u ∈ VK, ∑ e ∈ EK, if H u.val e ≠ 0 then 1 else 0 := by
            rw [← Finset.sum_coe_sort VK]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext e
            simp only [Finset.mem_filter, EK]
            exact ⟨fun ⟨he0, hne⟩ => ⟨⟨he0, u.val, u.property, hne⟩, hne⟩,
                   fun ⟨⟨he0, _⟩, hne⟩ => ⟨he0, hne⟩⟩
          rw [hL, Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => (Finset.sum_filter _ _).symm
        rw [hcount]
        have htwo : ∀ e ∈ EK, (VK.filter fun u => H u.val e ≠ 0).card = 2 := by
          intro e he
          obtain ⟨a, b, hab, hp⟩ := col_eq_pair_of_weight_two (fun x => H x e) (hcol e)
          obtain ⟨ua, hua, hua_eq⟩ := hEK_end e he a ((hp a).mpr (Or.inl rfl))
          obtain ⟨ub, hub, hub_eq⟩ := hEK_end e he b ((hp b).mpr (Or.inr rfl))
          have hpair : (VK.filter fun u => H u.val e ≠ 0) = {ua, ub} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro hnz
              rcases (hp u.val).mp hnz.2 with h1 | h1
              · left; exact Subtype.ext (h1.trans hua_eq.symm)
              · right; exact Subtype.ext (h1.trans hub_eq.symm)
            · rintro (rfl | rfl)
              · exact ⟨hua, by rw [hua_eq]; exact (hp a).mpr (Or.inl rfl)⟩
              · exact ⟨hub, by rw [hub_eq]; exact (hp b).mpr (Or.inr rfl)⟩
          rw [hpair, Finset.card_pair (fun h => hab (hua_eq.symm.trans
            ((congrArg Subtype.val h).trans hub_eq)))]
        rw [Finset.sum_congr rfl htwo, Finset.sum_const, smul_eq_mul, mul_comm]
      have hcd : Fintype.card (DirEdge GK) = ∑ v : VK, GK.degree v := by
        convert GraphMoore.card_dirEdge GK
      rw [hcd, hsum]; push_cast; rfl
    set uK : ℝ := (∑ v : VK, (GK.degree v : ℝ)) / (Fintype.card VK : ℝ)
    have hVK_card : Fintype.card VK = VK.card := Fintype.card_coe VK
    have hVK_pos : (0 : ℝ) < (VK.card : ℝ) := by exact_mod_cast (by
      rw [← hVK_card]; exact Fintype.card_pos)
    have hEK_eq : (EK.card : ℝ) = (uK / 2) * (VK.card : ℝ) := by
      have hcd : Fintype.card (DirEdge GK) = ∑ v : VK, GK.degree v := by
        convert GraphMoore.card_dirEdge GK
      have : (∑ v : VK, (GK.degree v : ℝ)) = 2 * (EK.card : ℝ) := by
        rw [← hdir, hcd, Nat.cast_sum]
      simp only [uK, this, hVK_card]; field_simp [hVK_pos.ne']
    have hu2 : 2 ≤ uK := by
      have : 2 * (Fintype.card VK : ℝ) ≤ ∑ v : VK, (GK.degree v : ℝ) := by
        calc 2 * (Fintype.card VK : ℝ) = ∑ _v : VK, (2 : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ v : VK, (GK.degree v : ℝ) := Finset.sum_le_sum fun v _ => by exact_mod_cast hGK_deg2 v
      rw [le_div_iff₀ (by rwa [hVK_card])]; exact this
    have hvK_le : VK.card ≤ n := by
      calc VK.card ≤ Fintype.card V₀ := Finset.card_le_univ _
        _ = V₀.card := Fintype.card_coe V₀
        _ ≤ n := hV0_le_n
    have hmb := moore_component_bound hn hB hg hvK_le hu2 (by rwa [hVK_card] at hahl)
    have hdim_le : (Module.finrank (ZMod 2) (kerSubmodule H EK) : ℝ) ≤
        (EK.card : ℝ) - (VK.card : ℝ) + 1 := by
      have : (Module.finrank (ZMod 2) (kerSubmodule H EK) + VK.card : ℝ) ≤ (EK.card + 1 : ℝ) := by
        exact_mod_cast hcyc_le
      linarith
    calc (Module.finrank (ZMod 2) (kerSubmodule H EK) : ℝ)
        ≤ (EK.card : ℝ) - (VK.card : ℝ) + 1 := hdim_le
      _ = (uK / 2 - 1) * (VK.card : ℝ) + 1 := by rw [hEK_eq]; ring
      _ ≤ (VK.card : ℝ) / (2 * B) + 1 := hmb
  -- Partition `kerSubmodule H E₀` into component subspaces
  have hsum_dim : Module.finrank (ZMod 2) (kerSubmodule H E₀) ≤
      ∑ K : G.ConnectedComponent,
        Module.finrank (ZMod 2)
          (kerSubmodule H (E₀.filter fun e => ∃ u : V₀, G.connectedComponentMk u = K ∧ H u.val e ≠ 0)) := by
    let ψ : kerSubmodule H E₀ →ₗ[ZMod 2]
        ∀ K : G.ConnectedComponent,
          kerSubmodule H (E₀.filter fun e => ∃ u : V₀, G.connectedComponentMk u = K ∧ H u.val e ≠ 0) :=
      { toFun := fun c K =>
          ⟨fun e => if e ∈ E₀.filter (fun e => ∃ u : V₀, G.connectedComponentMk u = K ∧ H u.val e ≠ 0)
                    then c.val e else 0, by
            refine ⟨fun e he => if_neg he, ?_⟩
            funext v
            simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
            by_cases hv : ∃ u : V₀, G.connectedComponentMk u = K ∧ u.val = v
            · have hc0 := congrFun c.property.2 v
              simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hc0
              apply Eq.trans _ hc0
              apply Finset.sum_congr rfl; intro e _
              by_cases he : e ∈ E₀
              · by_cases hHv : H v e = 0
                · simp [hHv]
                · obtain ⟨u, huK, rfl⟩ := hv
                  have hmem : e ∈ E₀.filter (fun e => ∃ u : V₀, G.connectedComponentMk u = K ∧ H u.val e ≠ 0) :=
                    Finset.mem_filter.mpr ⟨he, u, huK, hHv⟩
                  rw [ite_eq_left hmem]
              · have hnot : e ∉ E₀.filter (fun e => ∃ u : V₀, G.connectedComponentMk u = K ∧ H u.val e ≠ 0) :=
                  fun h => he (Finset.mem_filter.mp h).1
                rw [ite_eq_right hnot, c.property.1 e he]
            · apply Finset.sum_eq_zero; intro e _
              by_cases hmem : e ∈ E₀.filter (fun e => ∃ u : V₀, G.connectedComponentMk u = K ∧ H u.val e ≠ 0)
              · obtain ⟨he0, u, huK, huv⟩ := Finset.mem_filter.mp hmem
                have hzero : H v e = 0 := by
                  by_contra hnz
                  let w : V₀ := ⟨v, hend e he0 v hnz⟩
                  have huw : u ≠ w := fun h => hv ⟨u, huK, congrArg Subtype.val h⟩
                  have hKw : G.connectedComponentMk w = K := by
                    rw [← huK]
                    exact SimpleGraph.ConnectedComponent.eq.mpr
                      (SimpleGraph.Adj.reachable ⟨huw.symm, e, he0, hnz, huv⟩)
                  exact hv ⟨w, hKw, rfl⟩
                rw [ite_eq_left hmem, hzero, zero_mul]
              · rw [ite_eq_right hmem, mul_zero]⟩
        map_add' := fun c₁ c₂ => by
          funext K; apply Subtype.ext; funext e
          change (if e ∈ _ then c₁.val e + c₂.val e else 0) =
            (if e ∈ _ then c₁.val e else 0) + (if e ∈ _ then c₂.val e else 0)
          split_ifs <;> simp
        map_smul' := fun a c => by
          funext K; apply Subtype.ext; funext e
          change (if e ∈ _ then a * c.val e else 0) = a * (if e ∈ _ then c.val e else 0)
          split_ifs <;> simp }
    have hinj : Function.Injective ψ := by
      intro c₁ c₂ h
      apply Subtype.ext; funext e
      by_cases he : e ∈ E₀
      · obtain ⟨a, _, _, hp⟩ := col_eq_pair_of_weight_two (fun x => H x e) (hcol e)
        let u : V₀ := ⟨a, hend e he a ((hp a).mpr (Or.inl rfl))⟩
        let K := G.connectedComponentMk u
        have hmem : e ∈ E₀.filter (fun e => ∃ u : V₀, G.connectedComponentMk u = K ∧ H u.val e ≠ 0) :=
          Finset.mem_filter.mpr ⟨he, u, rfl, (hp a).mpr (Or.inl rfl)⟩
        have hk := congrFun (congrArg Subtype.val (congrFun h K)) e
        change (if e ∈ E₀.filter (fun e => ∃ u : V₀, G.connectedComponentMk u = K ∧ H u.val e ≠ 0)
                  then c₁.val e else 0) =
               (if e ∈ E₀.filter (fun e => ∃ u : V₀, G.connectedComponentMk u = K ∧ H u.val e ≠ 0)
                  then c₂.val e else 0) at hk
        rwa [ite_eq_left hmem, ite_eq_left hmem] at hk
      · rw [c₁.property.1 e he, c₂.property.1 e he]
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rwa [Module.finrank_pi_fintype] at hle
  -- Bound number of components: each has size `≥ Nat.floor g`
  have hcomp_ge : ∀ K : G.ConnectedComponent,
      Nat.floor g ≤ (Finset.univ.filter fun u : V₀ => G.connectedComponentMk u = K).card := by
    intro K
    set VK : Finset V₀ := Finset.univ.filter fun u : V₀ => G.connectedComponentMk u = K
    let GK : SimpleGraph VK :=
      { Adj := fun u v => G.Adj u.val v.val
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun u h => G.loopless.irrefl u.val h⟩ }
    have hVK_closed : ∀ u ∈ VK, ∀ v : V₀, G.Adj u v → v ∈ VK := by
      intro u hu v huv
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← (Finset.mem_filter.mp hu).2]
      exact SimpleGraph.ConnectedComponent.eq.mpr huv.symm.reachable
    have hGK_deg2 : ∀ u : VK, 2 ≤ GK.degree u := by
      intro u
      have heq : GK.degree u = G.degree u.val := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        refine Finset.card_bij (fun v _ => v.val)
          (fun v hv => by rw [SimpleGraph.mem_neighborFinset] at hv ⊢; exact hv)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun v hv => by
            rw [SimpleGraph.mem_neighborFinset] at hv
            exact ⟨⟨v, hVK_closed u.val u.property v hv⟩,
              (SimpleGraph.mem_neighborFinset GK _ _).mpr hv, rfl⟩)
      rw [heq]; exact hG_deg2 u.val
    have hGK_girth : GirthAtLeast GK (Nat.floor g) := by
      intro cyc hge3 hlt hnd hchain hne hclose
      exact hG_girth (cyc.map Subtype.val) (by simpa using hge3) (by simpa using hlt)
        (hnd.map Subtype.val_injective)
        (List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) hchain)
        (by simpa using hne)
        (by simpa [List.head_map, List.getLast_map] using hclose)
    have hGK_ne : Nonempty VK := by
      obtain ⟨u, hu⟩ := K.nonempty_supp
      exact ⟨⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩⟩
    have := card_ge_girth_of_minDeg GK hGK_deg2 hGK_ne (by omega) hGK_girth
    rwa [Fintype.card_coe] at this
  have hsum_V : ∑ K : G.ConnectedComponent,
      (Finset.univ.filter fun u : V₀ => G.connectedComponentMk u = K).card = V₀.card := by
    rw [← Fintype.card_coe V₀, ← Finset.card_univ]
    symm
    exact Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _
  have hsum_final : (Module.finrank (ZMod 2) (kerSubmodule H E₀) : ℝ) < (n : ℝ) / B := by
    have h1 : (Module.finrank (ZMod 2) (kerSubmodule H E₀) : ℝ) ≤
        ∑ K : G.ConnectedComponent,
          ((Finset.univ.filter fun u : V₀ => G.connectedComponentMk u = K).card / (2 * B) + 1) := by
      calc (Module.finrank (ZMod 2) (kerSubmodule H E₀) : ℝ)
          ≤ ∑ K : G.ConnectedComponent,
              (Module.finrank (ZMod 2)
                (kerSubmodule H (E₀.filter fun e => ∃ u : V₀, G.connectedComponentMk u = K ∧ H u.val e ≠ 0)) : ℝ) := by
                exact_mod_cast hsum_dim
        _ ≤ _ := Finset.sum_le_sum fun K _ => by
                have hcb := hcomp_bound K
                dsimp only at hcb
                have hset : (E₀.filter fun e => ∃ u : V₀, G.connectedComponentMk u = K ∧ H u.val e ≠ 0) =
                    (E₀.filter fun e => ∃ u ∈ Finset.univ.filter (fun u : V₀ => G.connectedComponentMk u = K), H u.val e ≠ 0) := by
                  ext e; simp
                rw [hset]
                convert hcb
    have h2 : ∑ K : G.ConnectedComponent,
        ((Finset.univ.filter fun u : V₀ => G.connectedComponentMk u = K).card / (2 * B) + 1) =
        (V₀.card : ℝ) / (2 * B) + (Fintype.card G.ConnectedComponent : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      congr 1
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hsum_V]
    rw [h2] at h1
    have hfg_pos : (0 : ℝ) < (Nat.floor g : ℝ) := by exact_mod_cast (by omega : 0 < Nat.floor g)
    have h2B_lt_fg : 2 * B < (Nat.floor g : ℝ) := by
      have : g - 1 < (Nat.floor g : ℝ) := by linarith [Nat.lt_floor_add_one g]
      nlinarith
    have hcomp_le : (Fintype.card G.ConnectedComponent : ℝ) ≤ (n : ℝ) / (Nat.floor g : ℝ) := by
      rw [le_div_iff₀ hfg_pos]
      have : Fintype.card G.ConnectedComponent * Nat.floor g ≤ n := by
        calc Fintype.card G.ConnectedComponent * Nat.floor g
            = ∑ _K : G.ConnectedComponent, Nat.floor g := by
                rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
          _ ≤ ∑ K : G.ConnectedComponent,
                (Finset.univ.filter fun u : V₀ => G.connectedComponentMk u = K).card :=
                Finset.sum_le_sum fun K _ => hcomp_ge K
          _ = V₀.card := hsum_V
          _ ≤ n := hV0_le_n
      exact_mod_cast this
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hv_le : (V₀.card : ℝ) / (2 * B) ≤ (n : ℝ) / (2 * B) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hV0_le_n) (by linarith)
    have hc_lt : (n : ℝ) / (Nat.floor g : ℝ) < (n : ℝ) / (2 * B) :=
      div_lt_div_of_pos_left hn_pos (by linarith) h2B_lt_fg
    have hnum_half : (n : ℝ) / (2 * B) + (n : ℝ) / (2 * B) = (n : ℝ) / B := by
      field_simp [show B ≠ 0 by linarith]; ring
    linarith
  exact hsum_final

/-- **`lem:graph-moore` (general stabilizer form).** It is enough that the number `s` of checks or
the number `l` of errors is at most `n`. -/
theorem lem_graph_moore {s l n : ℕ} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V]
    (hn : 1 ≤ n) (hsn : s ≤ n ∨ l ≤ n)
    (H : Matrix (Fin s) (Fin l) (ZMod 2))
    (hcol : ∀ e : Fin l, binWeight (fun v => H v e) = 2)
    (S : Submodule (ZMod 2) V) (ε : Fin l → V)
    (hli : LinearIndependent (ZMod 2) ε)
    (hS_ker : ∀ c : Fin l → ZMod 2, (∑ e : Fin l, c e • ε e) ∈ S → H *ᵥ c = 0)
    {B g : ℝ} (hB : 4 ≤ B) (hg : 8 * B * Real.log (2 * (n : ℝ)) ≤ g)
    (hshort : ∀ C : Finset (Fin l), C.Nonempty → C.card < Nat.floor g →
      (∀ v : Fin s, ∑ e ∈ C, H v e = 0) → (∑ e ∈ C, ε e) ∈ S) :
    let t := Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε))
    H.rank + t ≤ l ∧
    ((l - H.rank - t : ℕ) : ℝ) < (n : ℝ) / B := by
  classical
  dsimp only
  set t := Module.finrank (ZMod 2) ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε))
  -- Lower bound: `S ⊓ span(range ε)` injects into `kerSubmodule H univ`
  have hker_univ := finrank_kerSubmodule_univ_add_rank H
  have ht_le : t ≤ Module.finrank (ZMod 2) (kerSubmodule H Finset.univ) := by
    let spanMap : (Fin l → ZMod 2) →ₗ[ZMod 2] Submodule.span (ZMod 2) (Set.range ε) :=
      { toFun := fun c => ⟨∑ e : Fin l, c e • ε e,
          Submodule.sum_mem _ fun e _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self e))⟩
        map_add' := fun c₁ c₂ => Subtype.ext (by
          change (∑ e : Fin l, (c₁ e + c₂ e) • ε e) = _
          simp [add_smul, Finset.sum_add_distrib])
        map_smul' := fun a c => Subtype.ext (by
          change (∑ e : Fin l, (a * c e) • ε e) = a • (∑ e : Fin l, c e • ε e)
          simp [mul_smul, Finset.smul_sum]) }
    let eSpan : (Fin l → ZMod 2) ≃ₗ[ZMod 2] Submodule.span (ZMod 2) (Set.range ε) :=
      LinearEquiv.ofBijective spanMap
        ⟨fun c₁ c₂ h => by
          have : ∑ e : Fin l, (c₁ e - c₂ e) • ε e = 0 := by
            simp_rw [sub_smul, Finset.sum_sub_distrib]
            exact sub_eq_zero.mpr (congrArg Subtype.val h)
          funext e; exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli _ this e),
         fun ⟨v, hv⟩ => by
          rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv
          obtain ⟨c, hc⟩ := hv
          refine ⟨fun e => c e, Subtype.ext ?_⟩
          change (∑ e : Fin l, c e • ε e) = v
          rw [← hc, Finsupp.sum_fintype]
          intro _; simp⟩
    let ι : ↥(S ⊓ Submodule.span (ZMod 2) (Set.range ε)) →ₗ[ZMod 2] kerSubmodule H Finset.univ :=
      { toFun := fun x => ⟨eSpan.symm ⟨x.val, x.property.2⟩, by
          refine ⟨fun _ h => absurd (Finset.mem_univ _) h, hS_ker _ ?_⟩
          have : ∑ e : Fin l, eSpan.symm ⟨x.val, x.property.2⟩ e • ε e = x.val :=
            congrArg Subtype.val (eSpan.apply_symm_apply ⟨x.val, x.property.2⟩)
          rw [this]; exact x.property.1⟩
        map_add' := fun x y => Subtype.ext (eSpan.symm.map_add ⟨x.val, x.property.2⟩ ⟨y.val, y.property.2⟩)
        map_smul' := fun a x => Subtype.ext (eSpan.symm.map_smul a ⟨x.val, x.property.2⟩) }
    have hinj : Function.Injective ι := by
      intro x y h
      have h1 : eSpan (eSpan.symm ⟨x.val, x.property.2⟩) = eSpan (eSpan.symm ⟨y.val, y.property.2⟩) :=
        congrArg eSpan (congrArg Subtype.val h)
      simp only [LinearEquiv.apply_symm_apply] at h1
      exact Subtype.ext (congrArg (fun z : Submodule.span (ZMod 2) (Set.range ε) => z.val) h1)
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hlower : H.rank + t ≤ l := by omega
  -- Upper bound: short-cycle deletion + 2-core pruning + `kerSubmodule_lt_of_two_core`
  obtain ⟨E'', hE''sub, hE''ns, hdrop⟩ :=
    short_cycle_deletion H S ε hli (Nat.floor g) hshort Finset.univ
  have ht_eq : Module.finrank (ZMod 2)
      ↥(S ⊓ Submodule.span (ZMod 2) (ε '' ((Finset.univ : Finset (Fin l)) : Set (Fin l)))) = t := by
    rw [Finset.coe_univ, Set.image_univ]
  obtain ⟨V₀, E₀, -, hE₀sub, hend₀, hdeg₀, hdim₀⟩ :=
    two_core_pruning H hcol Finset.univ E'' (fun _ _ _ _ => Finset.mem_univ _)
  have hE₀ns : NoShortCycles H E₀ (Nat.floor g) :=
    fun C hC hne hlt hcyc => hE''ns C (hC.trans hE₀sub) hne hlt hcyc
  -- In the 2-core, `2 |V₀| ≤ ∑ deg ≤ 2 |E₀|`, so `|V₀| ≤ |E₀| ≤ l`
  have hV₀E₀ : V₀.card ≤ E₀.card := by
    have h1 : 2 * V₀.card ≤ ∑ v ∈ V₀, (E₀.filter fun e => H v e ≠ 0).card := by
      calc 2 * V₀.card = ∑ _v ∈ V₀, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum hdeg₀
    have h2 : ∑ v ∈ V₀, (E₀.filter fun e => H v e ≠ 0).card ≤ 2 * E₀.card := by
      calc ∑ v ∈ V₀, (E₀.filter fun e => H v e ≠ 0).card
          = ∑ e ∈ E₀, (V₀.filter fun v => H v e ≠ 0).card := by
            simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
            exact Finset.sum_comm
        _ ≤ ∑ _e ∈ E₀, 2 := Finset.sum_le_sum fun e _ =>
            (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ V₀))).trans
              (hcol e).le
        _ = 2 * E₀.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have hV₀n : V₀.card ≤ n := by
    rcases hsn with h | h
    · exact (Finset.card_le_univ V₀).trans (by rw [Fintype.card_fin]; exact h)
    · exact hV₀E₀.trans ((Finset.card_le_univ E₀).trans (by rw [Fintype.card_fin]; exact h))
  have hcore_lt := kerSubmodule_lt_of_two_core hn H hcol V₀ E₀ hV₀n hend₀ hdeg₀ hB hg hE₀ns
  refine ⟨hlower, ?_⟩
  have hnat_le : l - H.rank - t ≤ Module.finrank (ZMod 2) (kerSubmodule H E₀) := by
    rw [hdim₀]
    rw [ht_eq] at hdrop
    omega
  exact (Nat.cast_le.mpr hnat_le).trans_lt hcore_lt

/-- **`lem:graph-moore` (classical case, `t = 0`).** -/
theorem lem_graph_moore_classical {s l n : ℕ}
    (hn : 1 ≤ n) (hsn : s ≤ n ∨ l ≤ n)
    (H : Matrix (Fin s) (Fin l) (ZMod 2))
    (hcol : ∀ e : Fin l, binWeight (fun v => H v e) = 2)
    {B g : ℝ} (hB : 4 ≤ B) (hg : 8 * B * Real.log (2 * (n : ℝ)) ≤ g)
    (hdist : ∀ c : Fin l → ZMod 2, c ≠ 0 → H *ᵥ c = 0 → Nat.floor g ≤ binWeight c) :
    H.rank ≤ l ∧ ((l - H.rank : ℕ) : ℝ) < (n : ℝ) / B := by
  classical
  let ε : Fin l → (Fin l → ZMod 2) := fun e => Pi.single e 1
  have hli : LinearIndependent (ZMod 2) ε := by
    rw [Fintype.linearIndependent_iff]
    intro c hc e
    have := congrFun hc e
    simpa [ε, Pi.single_apply] using this
  have h := lem_graph_moore hn hsn H hcol (⊥ : Submodule (ZMod 2) (Fin l → ZMod 2))
    ε hli
    (fun c hc => by
      have : c = 0 := by
        have hsum : ∑ e : Fin l, c e • ε e = c := by
          funext i; simp [ε, Pi.single_apply]
        rw [hsum] at hc; exact hc
      simp [this])
    hB hg
    (fun C hCne hClt hCcyc => by
      let c : Fin l → ZMod 2 := fun e => if e ∈ C then 1 else 0
      have hc_eq : ∑ e ∈ C, ε e = c := by
        funext i; simp [ε, c, Pi.single_apply]
      rw [hc_eq]
      have hc_ne : c ≠ 0 := by
        obtain ⟨e₀, he₀⟩ := hCne
        intro h0; have := congrFun h0 e₀; simp [c, he₀] at this
      have hc_ker : H *ᵥ c = 0 := by
        funext v
        simp only [Matrix.mulVec, dotProduct, c, mul_ite, mul_one, mul_zero, Pi.zero_apply]
        rw [← Finset.sum_filter, show Finset.univ.filter (fun e => e ∈ C) = C by ext e; simp]
        exact hCcyc v
      have hc_wt : binWeight c = C.card := by
        unfold binWeight; congr 1; ext e; simp [c]
      have := hdist c hc_ne hc_ker
      omega)
  have ht0 : Module.finrank (ZMod 2) ↥((⊥ : Submodule (ZMod 2) (Fin l → ZMod 2)) ⊓
      Submodule.span (ZMod 2) (Set.range ε)) = 0 := by
    rw [bot_inf_eq, finrank_bot]
  simpa [ht0] using h

end GraphMooreMain

end InfoTheory.PaperProofs.CssQldpcGvTradeoffSupport.IncidenceMoore
