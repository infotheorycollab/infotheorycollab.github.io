import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.OperationalKernel
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererQueueKernels
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.BoundedPmfExpectation
import Lean.Util.CollectAxioms

/-! The first user's offered service as a function of the two actual interfering queues. -/

open Set Finset unitInterval
open scoped BigOperators ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private def mprAccessTriple : (Fin 3 → Bool) ≃ Bool × Bool × Bool where
  toFun B := (B 0, B 1, B 2)
  invFun a := ![a.1, a.2.1, a.2.2]
  left_inv B := by funext i; fin_cases i <;> rfl
  right_inv a := by rcases a with ⟨a₀,a₁,a₂⟩; rfl

private theorem mpr_attempts_three (p : Fin 3 → I) :
    (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2)).map mprAccessTriple =
      mprIndependentPair (mprBernoulli (p 0))
        (mprIndependentPair (mprBernoulli (p 1)) (mprBernoulli (p 2))) := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (mprAccessTriple.symm b)]
  · rw [if_pos (mprAccessTriple.apply_symm_apply b).symm, mprAttemptsPMF_apply, Fin.prod_univ_three,
      mpr_independent_pair_apply, mpr_independent_pair_apply, mpr_bernoulli_apply,
      mpr_bernoulli_apply, mpr_bernoulli_apply]
    let w₀ := mprAttemptWeight (p 0) b.1
    let w₁ := mprAttemptWeight (p 1) b.2.1
    let w₂ := mprAttemptWeight (p 2) b.2.2
    change ENNReal.ofReal (w₀ * w₁ * w₂) =
      ENNReal.ofReal w₀ * (ENNReal.ofReal w₁ * ENNReal.ofReal w₂)
    have h₀ : 0 ≤ w₀ := mprAttemptWeight_nonneg _ (p 0).2 _
    have h₁ : 0 ≤ w₁ := mprAttemptWeight_nonneg _ (p 1).2 _
    rw [ENNReal.ofReal_mul (mul_nonneg h₀ h₁), ENNReal.ofReal_mul h₀, mul_assoc]
  · intro B hB
    rw [if_neg]
    intro he
    exact hB (mprAccessTriple.eq_symm_apply.mpr he.symm)

private theorem mpr_single_user_set_iff (q : Fin 3 → ℕ) (B : Fin 3 → Bool) :
    (mprTransmitSet (Function.update q 0 1) B).card = 1 ∧ B 0 = true ↔
      B 0 = true ∧ ¬ (0 < q 1 ∧ B 1 = true) ∧ ¬ (0 < q 2 ∧ B 2 = true) := by
  let S := mprTransmitSet (Function.update q 0 1) B
  have h₀ : (0 : Fin 3) ∈ S ↔ B 0 = true := by simp [S]
  have h₁ : (1 : Fin 3) ∈ S ↔ 0 < q 1 ∧ B 1 = true := by simp [S]
  have h₂ : (2 : Fin 3) ∈ S ↔ 0 < q 2 ∧ B 2 = true := by simp [S]
  constructor
  · rintro ⟨hc, hB⟩
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    change S = {i} at hi
    have hkey : (0 : Fin 3) = i := by
      have hm : (0 : Fin 3) ∈ S := h₀.mpr hB
      rw [hi] at hm
      exact Finset.mem_singleton.mp hm
    have hS : S = {0} := by simpa only [← hkey] using hi
    exact ⟨hB, fun h => by simpa [hS] using h₁.mpr h, fun h => by simpa [hS] using h₂.mpr h⟩
  · rintro ⟨hB, hB₁, hB₂⟩
    refine ⟨?_, hB⟩
    have hS : S = {0} := by
      ext i
      fin_cases i
      · simp [h₀, hB]
      · simp [h₁, hB₁]
      · simp [h₂, hB₂]
    change S.card = 1
    rw [hS]
    simp

/-- In a slot where user 1 is backlogged, average its physical reception
marginal over the three independent access marks. -/
theorem mpr_first_user_potential_service (C : MprChannel 3) (ε : I)
    (hC : ∀ S, C.marginal S 0 = if 0 ∈ S then (if S.card = 1 then 1 else (ε : ℝ)) else 0)
    (p : Fin 3 → I) (q : Fin 3 → ℕ) :
    mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2))
      (fun B => C.marginal (mprTransmitSet (Function.update q 0 1) B) 0) =
      (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
        (1 - (p 1 : ℝ) * (if 0 < q 1 then 1 else 0)) *
        (1 - (p 2 : ℝ) * (if 0 < q 2 then 1 else 0))) := by
  let f (a : Bool × Bool × Bool) := C.marginal
    (mprTransmitSet (Function.update q 0 1) (mprAccessTriple.symm a)) 0
  have hf (a : Bool × Bool × Bool) : f a ∈ Icc (0 : ℝ) 1 :=
    ⟨C.marginal_nonneg _ _, C.marginal_le_one _ _⟩
  have hchange : mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2))
      (fun B => C.marginal (mprTransmitSet (Function.update q 0 1) B) 0) =
    mprExpectation (mprIndependentPair (mprBernoulli (p 0))
      (mprIndependentPair (mprBernoulli (p 1)) (mprBernoulli (p 2)))) f := by
    rw [← mpr_attempts_three, mpr_expectation_map _ _ _ hf]
    simp [f]
  have he (a : Bool × Bool × Bool) : f a = if a.1 then
      (if ¬ (0 < q 1 ∧ a.2.1 = true) ∧ ¬ (0 < q 2 ∧ a.2.2 = true) then 1 else (ε : ℝ)) else 0 := by
    obtain ⟨a₀, a₁, a₂⟩ := a
    let B := mprAccessTriple.symm (a₀, a₁, a₂)
    let S := mprTransmitSet (Function.update q 0 1) B
    have h₀ : (0 : Fin 3) ∈ S ↔ a₀ = true := by
      change (0 : Fin 3) ∈ mprTransmitSet (Function.update q 0 1) B ↔ _
      rw [mem_mprTransmitSet, Function.update_self]
      change ((0 : ℕ) < 1 ∧ a₀ = true) ↔ a₀ = true
      simp
    change C.marginal S 0 = _
    rw [hC]
    by_cases h : a₀ = true
    · have hS : S.card = 1 ↔ ¬ (0 < q 1 ∧ a₁ = true) ∧ ¬ (0 < q 2 ∧ a₂ = true) := by
        have hs := mpr_single_user_set_iff q B
        change (S.card = 1 ∧ a₀ = true) ↔
          a₀ = true ∧ ¬ (0 < q 1 ∧ a₁ = true) ∧ ¬ (0 < q 2 ∧ a₂ = true) at hs
        simpa only [h, and_true, true_and] using hs
      simp [h₀, h, hS]
    · simp [h₀, h]
  rw [hchange]
  simp only [mprExpectation, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, he,
    mpr_independent_pair_apply, ENNReal.toReal_mul, mpr_bernoulli_apply]
  by_cases h₁ : 0 < q 1 <;> by_cases h₂ : 0 < q 2 <;>
    simp [h₁, h₂, ENNReal.toReal_ofReal ((p 0).2.1), ENNReal.toReal_ofReal ((p 1).2.1),
      ENNReal.toReal_ofReal ((p 2).2.1), ENNReal.toReal_ofReal (sub_nonneg.mpr (p 0).2.2),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (p 1).2.2), ENNReal.toReal_ofReal (sub_nonneg.mpr (p 2).2.2)] <;> ring

/-- The physical offered service averaged over any joint interferer law has
the exact inclusion-exclusion formula. -/
theorem mpr_first_user_offered_pair (C : MprChannel 3) (ε : I)
    (hC : ∀ S, C.marginal S 0 = if 0 ∈ S then (if S.card = 1 then 1 else (ε : ℝ)) else 0)
    (p : Fin 3 → I) (π : PMF (ℕ × ℕ)) :
    let b (n : ℕ) : ℝ := if 0 < n then 1 else 0
    mprExpectation π (fun z => mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2))
      (fun B => C.marginal (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0)) =
      (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
        (1 - (p 1 : ℝ) * mprExpectation π (fun z => b z.1) -
          (p 2 : ℝ) * mprExpectation π (fun z => b z.2) +
          (p 1 : ℝ) * (p 2 : ℝ) * mprExpectation π (fun z => b z.1 * b z.2))) := by
  intro b
  let f (z : ℕ × ℕ) := (1 - (p 1 : ℝ) * b z.1) * (1 - (p 2 : ℝ) * b z.2)
  have hb (n : ℕ) : b n ∈ Icc (0 : ℝ) 1 := by
    dsimp only [b]
    split <;> norm_num
  have htest (a : I) (n : ℕ) : 1 - (a : ℝ) * b n ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (mul_le_one₀ a.2.2 (hb n).1 (hb n).2),
      sub_le_self _ (mul_nonneg a.2.1 (hb n).1)⟩
  have hf (z : ℕ × ℕ) : f z ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (htest (p 1) z.1).1 (htest (p 2) z.2).1,
      mul_le_one₀ (htest (p 1) z.1).2 (htest (p 2) z.2).1 (htest (p 2) z.2).2⟩
  have he (z : ℕ × ℕ) :
      mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2))
        (fun B => C.marginal (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0) =
      (p 0 : ℝ) * ε + ((p 0 : ℝ) * (1 - (ε : ℝ))) * f z := by
    have hu : Function.update (![1,z.1,z.2] : Fin 3 → ℕ) 0 1 = ![1,z.1,z.2] := by
      funext i
      fin_cases i <;> simp
    have h := mpr_first_user_potential_service C ε hC p ![1,z.1,z.2]
    rw [hu] at h
    change _ = (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) *
      (1 - (p 1 : ℝ) * b z.1) * (1 - (p 2 : ℝ) * b z.2)) at h
    calc
      _ = (p 0 : ℝ) * ((ε : ℝ) + (1 - (ε : ℝ)) * f z) := by simpa only [f, mul_assoc] using h
      _ = _ := by ring
  simp_rw [he]
  rw [mpr_expectation_affine _ _ hf]
  dsimp only [f]
  rw [mpr_expectation_no_attempts π (fun z => b z.1) (fun z => b z.2)
    (fun z => hb z.1) (fun z => hb z.2) (p 1) (p 2)]
  ring

/-- If only two simultaneous interferers weaken reception, the physical
offered-service loss is proportional to the probability of two attempts. -/
theorem mpr_first_user_submod_potential_service (C : MprChannel 3) (ε : I)
    (hC : ∀ S, C.marginal S 0 = if 0 ∈ S then (if S.card = 3 then (ε : ℝ) else 1) else 0)
    (p : Fin 3 → I) (q : Fin 3 → ℕ) :
    mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2))
      (fun B => C.marginal (mprTransmitSet (Function.update q 0 1) B) 0) =
      (p 0 : ℝ) * (1 - (1 - (ε : ℝ)) * (p 1 : ℝ) * (p 2 : ℝ) *
        (if 0 < q 1 then 1 else 0) * (if 0 < q 2 then 1 else 0)) := by
  let f (a : Bool × Bool × Bool) := C.marginal
    (mprTransmitSet (Function.update q 0 1) (mprAccessTriple.symm a)) 0
  have hf (a : Bool × Bool × Bool) : f a ∈ Icc (0 : ℝ) 1 :=
    ⟨C.marginal_nonneg _ _, C.marginal_le_one _ _⟩
  have hchange : mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2))
      (fun B => C.marginal (mprTransmitSet (Function.update q 0 1) B) 0) =
    mprExpectation (mprIndependentPair (mprBernoulli (p 0))
      (mprIndependentPair (mprBernoulli (p 1)) (mprBernoulli (p 2)))) f := by
    rw [← mpr_attempts_three, mpr_expectation_map _ _ _ hf]
    simp [f]
  have he (a : Bool × Bool × Bool) : f a = if a.1 then
      (if (0 < q 1 ∧ a.2.1 = true) ∧ (0 < q 2 ∧ a.2.2 = true) then (ε : ℝ) else 1) else 0 := by
    obtain ⟨a₀,a₁,a₂⟩ := a
    let S := mprTransmitSet (Function.update q 0 1) (mprAccessTriple.symm (a₀,a₁,a₂))
    have h₀ : (0 : Fin 3) ∈ S ↔ a₀ = true := by simp [S, mprAccessTriple]
    have h₁ : (1 : Fin 3) ∈ S ↔ 0 < q 1 ∧ a₁ = true := by simp [S, mprAccessTriple]
    have h₂ : (2 : Fin 3) ∈ S ↔ 0 < q 2 ∧ a₂ = true := by simp [S, mprAccessTriple]
    have hAll : S.card = 3 ↔ a₀ = true ∧ (0 < q 1 ∧ a₁ = true) ∧ (0 < q 2 ∧ a₂ = true) := by
      have hUniv : S.card = 3 ↔ S = Finset.univ := by
        simpa only [Fintype.card_fin] using S.card_eq_iff_eq_univ
      rw [hUniv]
      constructor
      · intro h
        exact ⟨h₀.mp (by simp [h]), h₁.mp (by simp [h]), h₂.mp (by simp [h])⟩
      · intro h
        ext i
        fin_cases i
        · simp [h₀, h.1]
        · simp [h₁, h.2.1]
        · simp [h₂, h.2.2]
    change C.marginal S 0 = _
    by_cases h : a₀ = true <;> simp [hC, h₀, hAll, h]
  rw [hchange]
  simp only [mprExpectation, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool, he,
    mpr_independent_pair_apply, ENNReal.toReal_mul, mpr_bernoulli_apply]
  by_cases h₁ : 0 < q 1 <;> by_cases h₂ : 0 < q 2 <;>
    simp [h₁, h₂, ENNReal.toReal_ofReal ((p 0).2.1), ENNReal.toReal_ofReal ((p 1).2.1),
      ENNReal.toReal_ofReal ((p 2).2.1), ENNReal.toReal_ofReal (sub_nonneg.mpr (p 0).2.2),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (p 1).2.2), ENNReal.toReal_ofReal (sub_nonneg.mpr (p 2).2.2)] <;> ring

/-- Under two-interferer capture, the actual offered-service mean is
decreasing in the joint occupied probability. -/
theorem mpr_first_user_submod_offered_pair (C : MprChannel 3) (ε : I)
    (hC : ∀ S, C.marginal S 0 = if 0 ∈ S then (if S.card = 3 then (ε : ℝ) else 1) else 0)
    (p : Fin 3 → I) (π : PMF (ℕ × ℕ)) :
    let b (n : ℕ) : ℝ := if 0 < n then 1 else 0
    mprExpectation π (fun z => mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2))
      (fun B => C.marginal (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0)) =
      (p 0 : ℝ) * (1 - (1 - (ε : ℝ)) * (p 1 : ℝ) * (p 2 : ℝ) *
        mprExpectation π (fun z => b z.1 * b z.2)) := by
  intro b
  let f (z : ℕ × ℕ) := b z.1 * b z.2
  have hb (n : ℕ) : b n ∈ Icc (0 : ℝ) 1 := by
    dsimp only [b]
    split <;> norm_num
  have hf (z : ℕ × ℕ) : f z ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hb z.1).1 (hb z.2).1, mul_le_one₀ (hb z.1).2 (hb z.2).1 (hb z.2).2⟩
  have he (z : ℕ × ℕ) :
      mprExpectation (mprAttemptsPMF (fun i => (p i : ℝ)) (fun i => (p i).2))
        (fun B => C.marginal (mprTransmitSet (![1,z.1,z.2] : Fin 3 → ℕ) B) 0) =
      (p 0 : ℝ) + (-(p 0 : ℝ) * (1 - (ε : ℝ)) * (p 1 : ℝ) * (p 2 : ℝ)) * f z := by
    have hu : Function.update (![1,z.1,z.2] : Fin 3 → ℕ) 0 1 = ![1,z.1,z.2] := by
      funext i
      fin_cases i <;> simp
    rw [← hu, mpr_first_user_submod_potential_service C ε hC p]
    change (p 0 : ℝ) * (1 - (1 - (ε : ℝ)) * (p 1 : ℝ) * (p 2 : ℝ) * b z.1 * b z.2) = _
    dsimp only [f]
    ring
  simp_rw [he]
  rw [mpr_expectation_affine _ _ hf]
  dsimp only [f]
  ring

open Lean Elab Command in
run_cmd do
  for n in [``mpr_first_user_potential_service, ``mpr_first_user_offered_pair,
      ``mpr_first_user_submod_potential_service, ``mpr_first_user_submod_offered_pair] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
