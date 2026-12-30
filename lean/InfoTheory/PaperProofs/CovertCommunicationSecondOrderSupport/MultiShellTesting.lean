import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellBook
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FiniteBerryEsseen

/-! Theorem 1, Step 1. Transfer both testing estimates to the actual
rounded shell, allowing the selection and pruning TV error. -/
open InfoTheory InfoTheory.Bridge Real Finset Filter
open InfoTheory.Problems.CovertCommunicationSecondOrder
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

variable {I Z : Type*} [Fintype I] [DecidableEq I] [Fintype Z]
  (Q : Option I → ProbDist Z) (hQ : ∀ z, 0 < (Q none).pmf z)

include hQ in
theorem multiShell_testing_uniform {D s α : ℝ} (hD : 0 < D) (hs : 0 < s)
    (hα : 0 < α) (hα' : α < 1) :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ∀ (x : Fin n → Option I) (m : I → ℕ),
      (∀ i, (univ.filter fun j => x j = some i).card = m i) →
      (∑ i, (m i:ℝ)) ≤ D * √n →
      let r := referenceRadius (Q none) (fun i => Q (some i)) n m
      let N := iidDist (Q none) n
      0 < r → r ≤ s →
      ∀ R : ProbDist (Fin n → Z), finiteTV R.pmf (permutedRows (Q ∘ x)).pmf ≤ 4/(n:ℝ)^4 →
        finiteTV R.pmf N.pmf ≤ 2*stdNormalCDF (r/2) - 1 + B/√n ∧
        stdNormalCDF (gaussQinv α-r) - B/√n ≤ randomizedBeta α N R := by
  obtain ⟨L,_,_,hL⟩ := sparse_constant_composition (Q none) Q hQ hD
  obtain ⟨C,_,N₀,_,hC⟩ := referenceTesting_uniform petrov_berryEsseen_finite
    (Q none) (fun i => Q (some i)) hQ hs hα hα'
  refine ⟨C + |L| * D/2 + 4, ?_⟩
  filter_upwards [eventually_ge_atTop N₀, eventually_gt_atTop 0] with n hn hn'
  intro x m hx hw r N hr hr' R hR
  obtain ⟨ht,hTV,hMD,_⟩ := hC n hn m hr hr'
  let F := permutedRows (Q ∘ x)
  let G := iidDist (referenceMarginal (Q none) (fun i => Q (some i)) hQ n m ht) n
  let A := univ.filter fun j => (x j).isSome
  have ha (j) (hj : j ∉ A) : Q (x j) = Q none := by
    cases h : x j with
    | none => rfl
    | some i => simp [A,h] at hj
  have hw' : (A.card:ℝ) ≤ D * √n := by
    rw [show (A.card:ℝ) = _ from multiWarden_active_count x]
    simpa only [hx] using hw
  have h := hL n hn' (fun j => Q (x j)) A ha (fun j _ => ⟨x j,rfl⟩) hw'
  have hfg : finiteTV F.pmf G.pmf ≤ |L| * D / 2 / √n := by
    have h' := h.2.2.1.trans (div_le_div_of_nonneg_right h.1 (by norm_num))
    rw [multiShell_marginal Q hQ hn' x m hx ht] at h'
    refine h'.trans ((div_le_div_of_nonneg_right (mul_le_mul (le_abs_self L)
      (div_le_div_of_nonneg_right hw' (Nat.cast_nonneg _)) (by positivity) (abs_nonneg _))
      (by norm_num)).trans_eq ?_)
    have hp : (0:ℝ) < n := by exact_mod_cast hn'
    field_simp
    <;> rw [Real.sq_sqrt hp.le]
    <;> ring
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hp : (0:ℝ) < n := by linarith
  have hnr : √(n:ℝ) ≤ (n:ℝ)^4 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  have hrf : finiteTV R.pmf F.pmf ≤ 4/√n :=
    hR.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hnr)
  have ht₁ := (abs_le.mp (finiteTV_change_alternative N R F)).2
  have ht₂ := (abs_le.mp (finiteTV_change_alternative N F G)).2
  have hm₁ := (abs_le.mp (randomizedBeta_change_alternative N R F hα.le)).1
  have hm₂ := (abs_le.mp (randomizedBeta_change_alternative N F G hα.le)).1
  change |finiteTV G.pmf N.pmf - (2*stdNormalCDF (r/2)-1)| ≤ C/√n at hTV
  change |randomizedBeta α N G - stdNormalCDF (gaussQinv α-r)| ≤ C/√n at hMD
  rw [add_div,add_div]
  constructor
  · linarith only [(abs_le.mp hTV).2, ht₁, ht₂, hrf, hfg]
  · linarith only [(abs_le.mp hMD).1, hm₁, hm₂, hrf, hfg]

open Lean in
run_cmd do
  let extra := (← Lean.collectAxioms ``multiShell_testing_uniform).filter
    (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
  unless extra.isEmpty do throwError "multiShell_testing_uniform depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
