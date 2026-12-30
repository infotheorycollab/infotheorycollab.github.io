import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererCoinProjection
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelAIActualProjection
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.ChannelBFunctionalEquation
import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererIterates
import Lean.Util.CollectAxioms

/-! The physical capture-channel projection. -/

open Set unitInterval
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def mprTriMark (q : I) (hq : (q : ℝ) ≤ 1 / 2) : PMF (Fin 3) :=
  PMF.ofFintype (fun v => ENNReal.ofReal (triWeight q v)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => triWeight_nonneg q.2.1 hq v),
      triWeight_sum, ENNReal.ofReal_one])

def channelBDecode (w : Bool × Fin 3) (S : Finset (Fin 3)) : Finset (Fin 3) :=
  S.filter fun i => if i = 0 then (S.card = 1 ∨ w.1 = true)
    else if i = 1 then w.2 = 0 else w.2 = 2

theorem channelB_marked (q ε : I) (hq : (q : ℝ) ≤ 1 / 2) :
    channelB q ε q.2.1 hq ε.2.1 ε.2.2 =
      mprChannelOfMarks (mprIndependentPair (mprBernoulli ε) (mprTriMark q hq))
        channelBDecode (fun _ _ => Finset.filter_subset _ _) := by
  unfold channelB mprChannelOfMarks channelBDecode
  congr 1
  funext w
  obtain ⟨u, v⟩ := w
  rw [mpr_independent_pair_apply, ENNReal.toReal_mul, mpr_bernoulli_apply]
  change _ = (ENNReal.ofReal (bernWeight ε u)).toReal * (ENNReal.ofReal (triWeight q v)).toReal
  rw [ENNReal.toReal_ofReal (bernWeight_nonneg ε.2.1 ε.2.2 u),
    ENNReal.toReal_ofReal (triWeight_nonneg q.2.1 hq v)]

/-- Mutually exclusive reception eligibility with two independent access bits. -/
def mprNegativeServiceMarks (p₂ p₃ q : I) (hq : (q : ℝ) ≤ 1 / 2) : PMF (Bool × Bool) :=
  (mprTriMark q hq).bind fun v =>
    (mprIndependentPair (mprBernoulli p₂) (mprBernoulli p₃)).map fun b =>
      (b.1 && decide (v = 0), b.2 && decide (v = 2))

theorem channelB_service (p : Fin 3 → I) (q ε : I) (hq : (q : ℝ) ≤ 1 / 2) :
    mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2)
      (mprIndependentPair (mprBernoulli ε) (mprTriMark q hq)) 1 2
      (fun w => decide (w.2 = 0)) (fun w => decide (w.2 = 2)) =
      mprNegativeServiceMarks (p 1) (p 2) q hq := by
  rw [mpr_mark_interferer_law _ _ _ _ _ (by decide)]
  unfold mprNegativeServiceMarks
  conv_rhs => rw [← mpr_independent_pair_snd (mprBernoulli ε) (mprTriMark q hq), PMF.bind_map]
  rfl

theorem channelB_decode_mono : ∀ w, ∀ ⦃S T : Finset (Fin 3)⦄, S ⊆ T → channelBDecode w T ∩ S ⊆ channelBDecode w S := by
  intro w S T hST i hi
  obtain ⟨hiT,hiS⟩ := Finset.mem_inter.mp hi
  have ht := (Finset.mem_filter.mp hiT).2
  refine Finset.mem_filter.mpr ⟨hiS, ?_⟩
  by_cases hi₀ : i = 0
  · have hCard : T.card = 1 → S.card = 1 := by
      have hle := Finset.card_le_card hST
      have hpos := Finset.card_pos.mpr ⟨i, hiS⟩
      omega
    have hRule : T.card = 1 ∨ w.1 = true := by simpa [hi₀] using ht
    simpa [hi₀] using hRule.imp hCard id
  · simpa [hi₀] using ht

theorem channelB_actual_interferer_kernel (q ε : I) (hq : (q : ℝ) ≤ 1 / 2)
    (p lam : Fin 3 → I) (Q : Fin 3 → ℕ) :
    (mprQueueKernel (channelB q ε q.2.1 hq ε.2.1 ε.2.2)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
      mprInterfererKernel (lam 1) (lam 2) (mprNegativeServiceMarks (p 1) (p 2) q hq)
        (mprQueuePair 1 2 Q) := by
  rw [channelB_marked, ← channelB_service p q ε hq]
  exact mpr_marked_queue_kernel_pair _ channelBDecode _ 1 2
    (fun w => decide (w.2 = 0)) (fun w => decide (w.2 = 2))
    (fun _ _ => by simp [channelBDecode]) (fun _ _ => by simp [channelBDecode])
    _ _ _ (mpr_bernoulli_product_arrivals_pair lam 1 2 (by decide)) _ _ Q

private theorem mpr_tri_mark_real (q : I) (hq : (q : ℝ) ≤ 1 / 2) (v : Fin 3) :
    (mprTriMark q hq v).toReal = triWeight q v := by
  rw [mprTriMark, PMF.ofFintype_apply, ENNReal.toReal_ofReal (triWeight_nonneg q.2.1 hq v)]

/-- The three capture outcomes give the exact effective service probabilities. -/
theorem mpr_negative_marks_mass (p₂ p₃ q : I) (hq : (q : ℝ) ≤ 1/2)
    (b c : Bool) :
    (mprNegativeServiceMarks p₂ p₃ q hq (b,c)).toReal =
    if b then (if c then 0 else (p₂ : ℝ) * q) else
      (if c then (p₃ : ℝ) * q else 1 - (p₂ : ℝ) * q - (p₃ : ℝ) * q) := by
  let P := mprTriMark q hq
  let T (v : Fin 3) := (mprIndependentPair (mprBernoulli p₂) (mprBernoulli p₃)).map
    (fun a => (a.1 && decide (v = 0), a.2 && decide (v = 2)))
  have h1 (v : Fin 3) : P v * T v (b,c) ≠ ∞ :=
    ENNReal.mul_ne_top (P.apply_ne_top v) ((T v).apply_ne_top (b,c))
  have hT (v : Fin 3) : (T v (b,c)).toReal =
      ∑ a : Bool × Bool, if (b,c) = (a.1 && decide (v = 0), a.2 && decide (v = 2))
        then (mprBernoulli p₂ a.1).toReal * (mprBernoulli p₃ a.2).toReal else 0 := by
    change (((mprIndependentPair (mprBernoulli p₂) (mprBernoulli p₃)).map
      (fun a => (a.1 && decide (v = 0), a.2 && decide (v = 2)))) (b,c)).toReal = _
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro a _
      by_cases h : (b,c) = (a.1 && decide (v = 0), a.2 && decide (v = 2))
      · simp only [if_pos h]
        obtain ⟨a₀, a₁⟩ := a
        rw [mpr_independent_pair_apply, ENNReal.toReal_mul]
      · simp only [if_neg h, ENNReal.toReal_zero]
    · intro a _
      split <;> simp [PMF.apply_ne_top]
  change ((P.bind T) (b,c)).toReal = _
  rw [PMF.bind_apply, ENNReal.tsum_toReal_eq h1, tsum_fintype, Fin.sum_univ_three]
  simp only [ENNReal.toReal_mul, hT, P, mpr_tri_mark_real, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b <;> cases c <;>
    norm_num [triWeight, mpr_bernoulli_apply, ENNReal.toReal_ofReal p₂.2.1, ENNReal.toReal_ofReal p₃.2.1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr p₂.2.2), ENNReal.toReal_ofReal (sub_nonneg.mpr p₃.2.2)] <;> ring

private theorem mpr_bernoulli_one : mprBernoulli (1 : I) = PMF.pure true := by
  ext b
  cases b <;> norm_num [mpr_bernoulli_apply, PMF.pure_apply]

/-- A fair coin determines the potential winner at half capture rate and persistent access. -/
theorem channelB_negative_marks_half :
    mprNegativeServiceMarks (1 : I) (1 : I) ⟨1/2, by norm_num, by norm_num⟩ (by norm_num) =
      channelBHalfMarks := by
  have hstep (v : Fin 3) :
      (mprIndependentPair (mprBernoulli (1 : I)) (mprBernoulli (1 : I))).map
        (fun b => (b.1 && decide (v = 0), b.2 && decide (v = 2))) =
      PMF.pure (decide (v = 0), decide (v = 2)) := by
    simp [mpr_bernoulli_one, mprIndependentPair, PMF.pure_map, PMF.pure_bind]
  simp only [mprNegativeServiceMarks, hstep]
  change (mprTriMark ⟨1/2, by norm_num, by norm_num⟩ (by norm_num)).map
    (fun v => (decide (v = 0), decide (v = 2))) = _
  ext b
  obtain ⟨x, y⟩ := b
  simp only [channelBHalfMarks, PMF.map_apply, tsum_fintype, Fin.sum_univ_three,
    Fintype.sum_bool, mprTriMark, PMF.ofFintype_apply, mpr_bernoulli_apply]
  cases x <;> cases y <;> norm_num [triWeight]

theorem channelB_actual_half_kernel (ε : I) (p lam : Fin 3 → I)
    (hp₂ : p 1 = 1) (hp₃ : p 2 = 1) (Q : Fin 3 → ℕ) :
    (mprQueueKernel (channelB ((1 : ℝ)/2) ε (by norm_num) le_rfl ε.2.1 ε.2.2)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
      channelBHalfKernel (lam 1) (lam 2) (mprQueuePair 1 2 Q) := by
  let h : I := ⟨1/2, by norm_num, by norm_num⟩
  have hq : (h : ℝ) ≤ 1/2 := le_rfl
  have hmarks : mprNegativeServiceMarks (p 1) (p 2) h hq = channelBHalfMarks := by
    rw [hp₂, hp₃]
    exact channelB_negative_marks_half
  simpa only [channelBHalfKernel, hmarks] using
    channelB_actual_interferer_kernel h ε hq p lam Q

/-- At every horizon the actual ordinary queues have the half-capture law
used in the rational stationary calculation, for any first-user access. -/
theorem channelB_actual_half_iterates (ε : I) (p lam : Fin 3 → I)
    (hp₂ : p 1 = 1) (hp₃ : p 2 = 1) (t : ℕ) :
    (mprQueueIterate (channelB ((1 : ℝ) / 2) ε (by norm_num) le_rfl ε.2.1 ε.2.2)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) t).map (mprQueuePair 1 2) =
      mprInterfererIterate (lam 1) (lam 2) channelBHalfMarks t :=
  mpr_queue_iterate_pair _ _ _ _ 1 2 (channelBHalfKernel (lam 1) (lam 2))
    (mprInterfererIterate (lam 1) (lam 2) channelBHalfMarks)
    (channelB_actual_half_kernel ε p lam hp₂ hp₃) rfl (fun _ => rfl) t

/-- The two-interferer capture decoder changes only the first user's
reception rule, preserving the two ordinary service marks. -/
def mprSubmodularDecode {Ω : Type*} (g : Ω → Finset (Fin 3) → Finset (Fin 3)) (u : Ω → Bool)
    (w : Ω) (S : Finset (Fin 3)) : Finset (Fin 3) :=
  S.filter fun i => if i = 0 then (S.card ≠ 3 ∨ u w = true) else i ∈ g w S

theorem mpr_submodular_decode_ordinary {Ω : Type*} (g : Ω → Finset (Fin 3) → Finset (Fin 3))
    (hsub : ∀ w S, g w S ⊆ S) (u : Ω → Bool) (w : Ω) (S : Finset (Fin 3))
    (i : Fin 3) (hi : i ≠ 0) : i ∈ mprSubmodularDecode g u w S ↔ i ∈ g w S := by
  simp only [mprSubmodularDecode, Finset.mem_filter, ite_eq_right hi]
  exact ⟨And.right, fun h => ⟨hsub w S h, h⟩⟩

theorem mpr_submodular_decode_monotone {Ω : Type*} (g : Ω → Finset (Fin 3) → Finset (Fin 3))
    (hsub : ∀ w S, g w S ⊆ S)
    (hMono : ∀ w, ∀ ⦃S T⦄, S ⊆ T → g w T ∩ S ⊆ g w S) (u : Ω → Bool) :
    ∀ w, ∀ ⦃S T⦄, S ⊆ T → mprSubmodularDecode g u w T ∩ S ⊆ mprSubmodularDecode g u w S := by
  intro w S T hST i hi
  obtain ⟨hT, hS⟩ := Finset.mem_inter.mp hi
  by_cases h0 : i = 0
  · have hRule : T.card ≠ 3 ∨ u w = true := by
      simpa [mprSubmodularDecode, h0] using (Finset.mem_filter.mp hT).2
    have hCard : S.card = 3 → T.card = 3 := by
      intro h
      have hle := Finset.card_le_card hST
      have hTop : T.card ≤ 3 := by simpa using Finset.card_le_univ T
      omega
    exact Finset.mem_filter.mpr ⟨hS, by simpa [h0] using hRule.imp (fun h h' => h (hCard h')) id⟩
  · rw [mpr_submodular_decode_ordinary g hsub u w S i h0]
    exact hMono w hST (Finset.mem_inter.mpr ⟨(mpr_submodular_decode_ordinary g hsub u w T i h0).mp hT, hS⟩)

theorem mpr_submodular_first_marginal {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (g : Ω → Finset (Fin 3) → Finset (Fin 3)) (u : Ω → Bool)
    (ε : I) (hU : P.map u = mprBernoulli ε) (S : Finset (Fin 3)) :
    (mprChannelOfMarks P (mprSubmodularDecode g u) (fun _ _ => Finset.filter_subset _ _)).marginal S 0 =
      if 0 ∈ S then (if S.card = 3 then (ε : ℝ) else 1) else 0 := by
  have hMass : (∑ w : Ω, (P w).toReal) = 1 := by
    calc
      _ = ∑' w : Ω, (P w).toReal := (tsum_fintype (fun w : Ω => (P w).toReal)).symm
      _ = 1 := by rw [← ENNReal.tsum_toReal_eq P.apply_ne_top, PMF.tsum_coe, ENNReal.toReal_one]
  have hHit : (∑ w ∈ Finset.univ.filter (fun w => u w = true), (P w).toReal) = ((P.map u) true).toReal := by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_filter, ENNReal.toReal_sum]
    · apply Finset.sum_congr rfl
      intro w _
      by_cases h : u w = true <;> simp [h, Eq.comm]
    · intro w _
      split <;> simp [PMF.apply_ne_top]
  have hMarg : (mprChannelOfMarks P (mprSubmodularDecode g u)
      (fun _ _ => Finset.filter_subset _ _)).marginal S 0 =
      ∑ w ∈ Finset.univ.filter (fun w => 0 ∈ mprSubmodularDecode g u w S), (P w).toReal :=
    mprOfPointwise_marginal _ _ hMass _ (fun _ _ => Finset.filter_subset _ _) S 0
  rw [hMarg]
  by_cases hi : (0 : Fin 3) ∈ S
  · by_cases hc : S.card = 3
    · have hFilter : (Finset.univ.filter (fun w => 0 ∈ mprSubmodularDecode g u w S)) =
          Finset.univ.filter (fun w => u w = true) := by
        ext w
        simp [mprSubmodularDecode, hi, hc]
      rw [hFilter, hHit, hU, mpr_bernoulli_apply]
      simp [hi, hc, ENNReal.toReal_ofReal ε.2.1]
    · simpa [mprSubmodularDecode, hi, hc] using hMass
  · simp [mprSubmodularDecode, hi]

def channelASubmodular (q ε : I) : MprChannel 3 :=
  mprChannelOfMarks (mprIndependentPair (mprBernoulli ε) (mprBernoulli q))
    (mprSubmodularDecode channelADecode Prod.fst) (fun _ _ => Finset.filter_subset _ _)

def channelISubmodular (q ε : I) : MprChannel 3 :=
  mprChannelOfMarks (mprIndependentPair (mprBernoulli ε) (mprIndependentPair (mprBernoulli q) (mprBernoulli q)))
    (mprSubmodularDecode channelIDecode Prod.fst) (fun _ _ => Finset.filter_subset _ _)

def channelBSubmodular (q ε : I) (hq : (q : ℝ) ≤ 1 / 2) : MprChannel 3 :=
  mprChannelOfMarks (mprIndependentPair (mprBernoulli ε) (mprTriMark q hq))
    (mprSubmodularDecode channelBDecode Prod.fst) (fun _ _ => Finset.filter_subset _ _)

theorem channelASubmodular_first (q ε : I) (S : Finset (Fin 3)) :
    (channelASubmodular q ε).marginal S 0 = if 0 ∈ S then (if S.card = 3 then (ε : ℝ) else 1) else 0 :=
  mpr_submodular_first_marginal _ channelADecode Prod.fst ε (mpr_independent_pair_fst _ _) S

theorem channelISubmodular_first (q ε : I) (S : Finset (Fin 3)) :
    (channelISubmodular q ε).marginal S 0 = if 0 ∈ S then (if S.card = 3 then (ε : ℝ) else 1) else 0 :=
  mpr_submodular_first_marginal _ channelIDecode Prod.fst ε (mpr_independent_pair_fst _ _) S

theorem channelBSubmodular_first (q ε : I) (hq : (q : ℝ) ≤ 1 / 2) (S : Finset (Fin 3)) :
    (channelBSubmodular q ε hq).marginal S 0 = if 0 ∈ S then (if S.card = 3 then (ε : ℝ) else 1) else 0 :=
  mpr_submodular_first_marginal _ channelBDecode Prod.fst ε (mpr_independent_pair_fst _ _) S

private theorem mpr_submodular_marked_kernel_pair {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P : PMF Ω) (g : Ω → Finset (Fin 3) → Finset (Fin 3)) (hsub : ∀ w S, g w S ⊆ S) (u : Ω → Bool)
    (e₂ e₃ : Ω → Bool) (h₂ : ∀ w S, (1 : Fin 3) ∈ g w S ↔ 1 ∈ S ∧ e₂ w = true)
    (h₃ : ∀ w S, (2 : Fin 3) ∈ g w S ↔ 2 ∈ S ∧ e₃ w = true) (p lam : Fin 3 → I) (Q : Fin 3 → ℕ) :
    (mprQueueKernel (mprChannelOfMarks P (mprSubmodularDecode g u) (fun _ _ => Finset.filter_subset _ _))
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
      mprInterfererKernel (lam 1) (lam 2)
        (mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2) P 1 2 e₂ e₃) (mprQueuePair 1 2 Q) :=
  mpr_marked_queue_kernel_pair P (mprSubmodularDecode g u) _ 1 2 e₂ e₃
    (fun w S => (mpr_submodular_decode_ordinary g hsub u w S 1 (by decide)).trans (h₂ w S))
    (fun w S => (mpr_submodular_decode_ordinary g hsub u w S 2 (by decide)).trans (h₃ w S))
    _ _ _ (mpr_bernoulli_product_arrivals_pair lam 1 2 (by decide)) _ _ Q

theorem channelASubmodular_kernel (q ε : I) (p lam : Fin 3 → I) (Q : Fin 3 → ℕ) :
    (mprQueueKernel (channelASubmodular q ε) (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
      mprInterfererKernel (lam 1) (lam 2) (mprPositiveServiceMarks (p 1) (p 2) q) (mprQueuePair 1 2 Q) := by
  rw [← channelA_service p q ε]
  exact mpr_submodular_marked_kernel_pair _ channelADecode (fun _ _ => Finset.filter_subset _ _) Prod.fst
    Prod.snd Prod.snd (fun _ _ => by simp [channelADecode]) (fun _ _ => by simp [channelADecode]) p lam Q

theorem channelISubmodular_kernel (q ε : I) (p lam : Fin 3 → I) (Q : Fin 3 → ℕ) :
    (mprQueueKernel (channelISubmodular q ε) (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
      mprInterfererKernel (lam 1) (lam 2) (mprIndependentPair
        (mprBernoulli (mprServiceProbability (p 1) q)) (mprBernoulli (mprServiceProbability (p 2) q))) (mprQueuePair 1 2 Q) := by
  rw [← channelI_service p q ε]
  exact mpr_submodular_marked_kernel_pair _ channelIDecode (fun _ _ => Finset.filter_subset _ _) Prod.fst
    (fun w => w.2.1) (fun w => w.2.2) (fun _ _ => by simp [channelIDecode])
    (fun _ _ => by simp [channelIDecode]) p lam Q

theorem channelBSubmodular_kernel (q ε : I) (hq : (q : ℝ) ≤ 1 / 2) (p lam : Fin 3 → I) (Q : Fin 3 → ℕ) :
    (mprQueueKernel (channelBSubmodular q ε hq) (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
      mprInterfererKernel (lam 1) (lam 2) (mprNegativeServiceMarks (p 1) (p 2) q hq) (mprQueuePair 1 2 Q) := by
  rw [← channelB_service p q ε hq]
  exact mpr_submodular_marked_kernel_pair _ channelBDecode (fun _ _ => Finset.filter_subset _ _) Prod.fst
    (fun w => decide (w.2 = 0)) (fun w => decide (w.2 = 2)) (fun _ _ => by simp [channelBDecode])
    (fun _ _ => by simp [channelBDecode]) p lam Q

open Lean Elab Command in
run_cmd do
  for n in [``channelB_marked, ``channelB_service, ``channelB_decode_mono, ``channelB_actual_interferer_kernel,
      ``mpr_negative_marks_mass, ``channelB_negative_marks_half,
      ``channelB_actual_half_kernel, ``channelB_actual_half_iterates, ``mpr_submodular_decode_ordinary, ``mpr_submodular_decode_monotone,
      ``mpr_submodular_first_marginal, ``channelASubmodular, ``channelISubmodular, ``channelBSubmodular,
      ``channelASubmodular_first, ``channelISubmodular_first, ``channelBSubmodular_first,
      ``channelASubmodular_kernel, ``channelISubmodular_kernel, ``channelBSubmodular_kernel] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
