module
public import InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrumSupport.Gap
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Polynomial.Basic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum

open Finset Polynomial Real Module
variable {K : Type*} [Field K] [DecidableEq K] {k : ℕ} {V : Submodule K K[X]}

omit [DecidableEq K] in
theorem degree_dimension (K : Type*) [Field K] (j : ℕ) : finrank K (degreeLT K j) = j := by
  rw [(degreeLTEquiv K j).finrank_eq]
  simp

omit [DecidableEq K] in
theorem hyperplane (hv : V ≤ degreeLT K (k+1)) (hd : finrank K V = k) :
    ∃ Φ : K[X] →ₗ[K] K, V = degreeLT K (k+1) ⊓ LinearMap.ker Φ := by
  let D := degreeLT K (k+1)
  let : FiniteDimensional K D := Module.Finite.of_injective
    (degreeLTEquiv K (k+1)).toLinearMap (degreeLTEquiv K (k+1)).injective
  have hd' : finrank K D = k+1 := degree_dimension K _
  have hx : ¬ D ≤ V := fun he => by
    have := le_antisymm he hv
    rw [this] at hd'
    omega
  obtain ⟨x,hx,hne⟩ := IsConcreteLE.not_le_iff_exists.mp hx
  obtain ⟨Φ,hΦ,hzero⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hne inferInstance
  have hl : D ⊓ LinearMap.ker Φ < D := lt_of_le_not_ge inf_le_left fun hh =>
    hΦ (LinearMap.mem_ker.mp (hh hx).2)
  have hle : V ≤ D ⊓ LinearMap.ker Φ := le_inf hv (by
    intro y hy
    have hh : Φ y ∈ V.map Φ := ⟨y,hy,rfl⟩
    rw [hzero,Submodule.mem_bot] at hh
    exact LinearMap.mem_ker.mpr hh)
  let := Submodule.finiteDimensional_of_le hl.le
  exact ⟨Φ,Submodule.eq_of_le_of_finrank_le hle (by
    rw [hd]; exact Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt hl).trans_eq hd'))⟩

/-- The two excluded spaces in the statement of Theorem 3(b). -/
def OrdinaryDegenerate (V : Submodule K K[X]) (k : ℕ) : Prop :=
  V = degreeLT K k ∨ ∃ a : K, V = (degreeLT K k).map (LinearMap.mulLeft K (X - C a))

theorem defining_form (hv : V ≤ degreeLT K (k+1)) (hd : finrank K V = k)
    (hn : ¬ OrdinaryDegenerate V k) :
    ∃ Φ : K[X] →ₗ[K] K, Nondegenerate Φ k ∧
      ∀ f, f ∈ V ↔ f.natDegree ≤ k ∧ Φ f = 0 := by
  obtain ⟨Φ,hΦ⟩ := hyperplane hv hd
  have hm (f : K[X]) : f ∈ V ↔ f.natDegree ≤ k ∧ Φ f = 0 := by
    rw [hΦ,Submodule.mem_inf,degreeLT_succ_eq_degreeLE,mem_degreeLE,
      LinearMap.mem_ker,natDegree_le_iff_degree_le]
  let : FiniteDimensional K (degreeLT K (k+1)) := Module.Finite.of_injective
    (degreeLTEquiv K (k+1)).toLinearMap (degreeLTEquiv K (k+1)).injective
  let := Submodule.finiteDimensional_of_le hv
  refine ⟨Φ,⟨?_,?_⟩,hm⟩
  · by_contra! h
    apply hn
    left
    symm
    refine Submodule.eq_of_le_of_finrank_eq ?_ ((degree_dimension K k).trans hd.symm)
    rw [degreeLT_eq_span_X_pow,Submodule.span_le]
    intro f hf
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    have hj := mem_range.mp hj
    refine (hm _).mpr ⟨by rw [natDegree_X_pow]; omega,?_⟩
    simpa [moment] using h j hj
  · intro a
    by_contra! h
    let L : K[X] →ₗ[K] K[X] := LinearMap.mulLeft K (X-C a)
    have hi : Function.Injective L := fun _ _ he => mul_left_cancel₀ (X_sub_C_ne_zero a) he
    apply hn
    right
    refine ⟨a,(Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm⟩
    · rw [Submodule.map_le_iff_le_comap,degreeLT_eq_span_X_pow,Submodule.span_le]
      intro f hf
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
      have hj := mem_range.mp hj
      change (X - C a)*X^j ∈ V
      refine (hm _).mpr ⟨?_,?_⟩
      · exact natDegree_mul_le.trans (by rw [natDegree_X_sub_C,natDegree_X_pow]; omega)
      · rw [sub_mul,← pow_succ',C_mul',map_sub,map_smul,smul_eq_mul]
        exact sub_eq_zero.mpr (by simpa [moment] using h j hj)
    · exact (Submodule.equivMapOfInjective L hi (degreeLT K k)).finrank_eq.symm.trans
        ((degree_dimension K k).trans hd.symm)

theorem subspace_reduction {T : Finset K} {m : ℕ}
    {v : K → K} {extra : K[X] → Fin m → K}
    (hv : V ≤ degreeLT K (k+1)) (hd : finrank K V = k)
    (hn : ¬ OrdinaryDegenerate V k) (hc : RateHalfMDS T k (· ∈ V) v extra) :
    ∃ Φ : K[X] →ₗ[K] K, Nondegenerate Φ k ∧
      RateHalfMDS T k (fun f => f.natDegree ≤ k ∧ Φ f = 0) v extra := by
  obtain ⟨Φ,hΦ,he⟩ := defining_form hv hd hn
  exact ⟨Φ,hΦ,hc.1,fun f hf => hc.2 f ((he f).mpr hf)⟩

/-- Theorem 3(b) for the subspace as stated, with no structural condition
on the optional extended coordinate. The internal estimate uses 8 instead
of 40/3. This corollary gives the two printed inequalities verbatim. -/
theorem subspace_bound [Fintype K] {T : Finset K} {m : ℕ}
    {v : K → K} {extra : K[X] → Fin m → K} (hm : m ≤ 1) (hk : 2 ≤ k)
    (h2 : (2 : K) ≠ 0) (hq : 59 ≤ Fintype.card K) (ho : Odd (Fintype.card K))
    (hv : V ≤ degreeLT K (k+1)) (hd : finrank K V = k)
    (hn : ¬ OrdinaryDegenerate V k) (hc : RateHalfMDS T k (· ∈ V) v extra) :
    let q := (Fintype.card K : ℝ)
    (2*k : ℝ) ≤ (q+5)/2 + (1 / log (4/3)) * log ((40/3) * q^2 * (2*k+1)) ∧
      (q+5)/2 + (1 / log (4/3)) * log ((40/3) * q^2 * (2*k+1)) ≤
      (q+5)/2 + (1 / log (4/3)) * log ((40/3) * q^2 * (q+2)) := by
  intro q
  obtain ⟨Φ,hΦ,h⟩ := subspace_reduction hv hd hn hc
  have hT := hc.1
  have hp : 0 < log (4/3) := by linarith [four_thirds.1]
  have hq' : 0 < q := by unfold q; exact_mod_cast Fintype.card_pos
  have hl : (2*k:ℝ) + 1 ≤ q + 2 := by
    unfold q
    exact_mod_cast show 2*k + 1 ≤ Fintype.card K + 2 by have := card_le_univ T; omega
  constructor
  · refine (codim_bound Φ hk h2 (by omega) ho (by omega) (by omega) h.columns hΦ).1.trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
        (by positivity)) (by positivity))) (by positivity))
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
      (mul_le_mul_of_nonneg_left hl (by positivity))) (by positivity))

end InfoTheory.PaperProofs.EuclideanSelfDualMdsSpectrum
