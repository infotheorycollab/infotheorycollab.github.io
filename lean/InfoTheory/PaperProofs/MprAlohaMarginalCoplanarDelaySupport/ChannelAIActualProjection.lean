import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererCoinProjection
import Lean.Util.CollectAxioms

/-! The autonomous queue projections for the two channels with identical marginals. -/

open Set unitInterval
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

def channelADecode (w : Bool × Bool) (S : Finset (Fin 3)) : Finset (Fin 3) :=
  S.filter fun i => if i = 0 then (S.card = 1 ∨ w.1 = true) else w.2 = true

def channelIDecode (w : Bool × Bool × Bool) (S : Finset (Fin 3)) : Finset (Fin 3) :=
  S.filter fun i => if i = 0 then (S.card = 1 ∨ w.1 = true)
    else if i = 1 then w.2.1 = true else w.2.2 = true

private theorem mpr_bernoulli_weight (a : I) (b : Bool) :
    (mprBernoulli a b).toReal = bernWeight a b := by
  rw [mpr_bernoulli_apply]
  exact ENNReal.toReal_ofReal (bernWeight_nonneg a.2.1 a.2.2 b)

theorem channelA_marked (q ε : I) :
    channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2 =
      mprChannelOfMarks (mprIndependentPair (mprBernoulli ε) (mprBernoulli q))
        channelADecode (fun _ _ => Finset.filter_subset _ _) := by
  unfold channelA mprChannelOfMarks channelADecode
  congr 1
  funext w
  obtain ⟨u, v⟩ := w
  rw [mpr_independent_pair_apply, ENNReal.toReal_mul, mpr_bernoulli_weight, mpr_bernoulli_weight]

theorem channelI_marked (q ε : I) :
    channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2 =
      mprChannelOfMarks (mprIndependentPair (mprBernoulli ε)
        (mprIndependentPair (mprBernoulli q) (mprBernoulli q)))
        channelIDecode (fun _ _ => Finset.filter_subset _ _) := by
  unfold channelI mprChannelOfMarks channelIDecode
  congr 1
  funext w
  obtain ⟨u, v, b⟩ := w
  rw [mpr_independent_pair_apply, mpr_independent_pair_apply, ENNReal.toReal_mul, ENNReal.toReal_mul,
    mpr_bernoulli_weight, mpr_bernoulli_weight, mpr_bernoulli_weight, mul_assoc]

theorem channelA_service (p : Fin 3 → I) (q ε : I) :
    mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2)
      (mprIndependentPair (mprBernoulli ε) (mprBernoulli q)) 1 2 Prod.snd Prod.snd =
      mprPositiveServiceMarks (p 1) (p 2) q := by
  rw [mpr_mark_interferer_law _ _ _ _ _ (by decide)]
  unfold mprPositiveServiceMarks
  conv_rhs => rw [← mpr_independent_pair_snd (mprBernoulli ε) (mprBernoulli q), PMF.bind_map]
  rfl

theorem channelI_service (p : Fin 3 → I) (q ε : I) :
    mprMarkInterfererLaw (fun i => (p i : ℝ)) (fun i => (p i).2)
      (mprIndependentPair (mprBernoulli ε)
        (mprIndependentPair (mprBernoulli q) (mprBernoulli q))) 1 2
      (fun w => w.2.1) (fun w => w.2.2) =
      mprIndependentPair
        (mprBernoulli (mprServiceProbability (p 1) q)) (mprBernoulli (mprServiceProbability (p 2) q)) := by
  rw [mpr_mark_interferer_law _ _ _ _ _ (by decide)]
  let A := mprIndependentPair (mprBernoulli (p 1)) (mprBernoulli (p 2))
  let Q := mprIndependentPair (mprBernoulli q) (mprBernoulli q)
  let f (i : Fin 3) (u : Bool) := (mprBernoulli (p i)).map (fun b => b && u)
  change ((mprIndependentPair (mprBernoulli ε) Q).bind fun w => A.map
    (fun b => (b.1 && w.2.1, b.2 && w.2.2))) = _
  have h : ((mprIndependentPair (mprBernoulli ε) Q).bind fun w => A.map
      (fun b => (b.1 && w.2.1, b.2 && w.2.2))) =
      Q.bind (fun u => A.map (fun b => (b.1 && u.1, b.2 && u.2))) := by
    conv_rhs => rw [← mpr_independent_pair_snd (mprBernoulli ε) Q, PMF.bind_map]
    rfl
  rw [h]
  have hm (u : Bool × Bool) :
      A.map (fun b => (b.1 && u.1, b.2 && u.2)) = mprIndependentPair (f 1 u.1) (f 2 u.2) := by
    simp only [A, f, mprIndependentPair, PMF.map_bind, PMF.map_comp, PMF.bind_map]
    rfl
  simp_rw [hm]
  change ((mprIndependentPair (mprBernoulli q) (mprBernoulli q)).bind fun u =>
    mprIndependentPair (f 1 u.1) (f 2 u.2)) = _
  rw [mpr_independent_pair_bind (mprBernoulli q) (mprBernoulli q) (f 1) (f 2)]
  exact congrArg₂ mprIndependentPair (mpr_and_bernoulli (p 1) q) (mpr_and_bernoulli (p 2) q)

/-- Exact two-interferer transition in actual Channel A with independent Bernoulli arrivals. -/
theorem channelA_actual_interferer_kernel (q ε : I) (p lam : Fin 3 → I) (Q : Fin 3 → ℕ) :
    (mprQueueKernel (channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
      mprInterfererKernel (lam 1) (lam 2) (mprPositiveServiceMarks (p 1) (p 2) q)
        (mprQueuePair 1 2 Q) := by
  rw [channelA_marked, ← channelA_service p q ε]
  exact mpr_marked_queue_kernel_pair _ channelADecode _ 1 2 Prod.snd Prod.snd
    (fun _ _ => by simp [channelADecode]) (fun _ _ => by simp [channelADecode])
    _ _ _ (mpr_bernoulli_product_arrivals_pair lam 1 2 (by decide)) _ _ Q

/-- Exact independent two-interferer transition in actual Channel I. -/
theorem channelI_actual_interferer_kernel (q ε : I) (p lam : Fin 3 → I) (Q : Fin 3 → ℕ) :
    (mprQueueKernel (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2)
      (mprProductArrivals (fun i => (mprBernoulli (lam i)).map Bool.toNat))
      (fun i => (p i : ℝ)) (fun i => (p i).2) Q).map (mprQueuePair 1 2) =
      mprIndependentPair
        (mprGeoGeoKernel (lam 1) (mprServiceProbability (p 1) q) (Q 1))
        (mprGeoGeoKernel (lam 2) (mprServiceProbability (p 2) q) (Q 2)) := by
  calc
    _ = mprInterfererKernel (lam 1) (lam 2)
        (mprIndependentPair (mprBernoulli (mprServiceProbability (p 1) q))
          (mprBernoulli (mprServiceProbability (p 2) q))) (mprQueuePair 1 2 Q) := by
      rw [channelI_marked, ← channelI_service p q ε]
      exact mpr_marked_queue_kernel_pair _ channelIDecode _ 1 2 (fun w => w.2.1) (fun w => w.2.2)
        (fun _ _ => by simp [channelIDecode]) (fun _ _ => by simp [channelIDecode])
        _ _ _ (mpr_bernoulli_product_arrivals_pair lam 1 2 (by decide)) _ _ Q
    _ = _ := mpr_interferer_independent_kernel _ _ _ _ (mprQueuePair 1 2 Q)

theorem channelI_decode_mono :
    ∀ (w : Bool × Bool × Bool), ∀ ⦃S T : Finset (Fin 3)⦄, S ⊆ T →
      channelIDecode w T ∩ S ⊆ channelIDecode w S := by
  intro w S T hST i hi
  simp only [Finset.mem_inter, channelIDecode, Finset.mem_filter] at hi ⊢
  refine ⟨hi.2, ?_⟩
  by_cases e : i = 0
  · subst i
    simp only [↓reduceIte] at hi ⊢
    rcases hi.1.2 with hc | hw
    · left
      have h₀ := Finset.one_le_card.mpr ⟨_, hi.2⟩
      have hs := Finset.card_le_card hST
      omega
    · exact Or.inr hw
  · simpa [e] using hi.1.2

theorem channelI_full_stoch_dom (q ε : I) :
    (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2).FullStochDom := by
  rw [channelI_marked]
  unfold mprChannelOfMarks
  apply fullStochDom_of_pointwise
  exact channelI_decode_mono

theorem channelA_decode_mono :
    ∀ (w : Bool × Bool), ∀ ⦃S T : Finset (Fin 3)⦄, S ⊆ T →
      channelADecode w T ∩ S ⊆ channelADecode w S := by
  intro w S T hST i hi
  simp only [Finset.mem_inter, channelADecode, Finset.mem_filter] at hi ⊢
  refine ⟨hi.2, ?_⟩
  by_cases e : i = 0
  · subst i
    simp only [↓reduceIte] at hi ⊢
    rcases hi.1.2 with hc | hw
    · left
      have h₀ := Finset.one_le_card.mpr ⟨_, hi.2⟩
      have hs := Finset.card_le_card hST
      omega
    · exact Or.inr hw
  · simpa [e] using hi.1.2

theorem channelA_full_stoch_dom (q ε : I) :
    (channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2).FullStochDom := by
  rw [channelA_marked]
  unfold mprChannelOfMarks
  apply fullStochDom_of_pointwise
  exact channelA_decode_mono

theorem channelI_marginal_first (q ε : I) (S : Finset (Fin 3)) :
    (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2).marginal S 0 =
      if 0 ∈ S then (if S.card = 1 then 1 else (ε : ℝ)) else 0 := by
  classical
  unfold channelI
  rw [mprOfPointwise_marginal]
  by_cases hi : 0 ∈ S <;> by_cases hs : S.card = 1 <;>
    simp [hi, hs, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, bernWeight] <;> ring

theorem channelA_marginal_first (q ε : I) (S : Finset (Fin 3)) :
    (channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2).marginal S 0 =
      if 0 ∈ S then (if S.card = 1 then 1 else (ε : ℝ)) else 0 := by
  classical
  unfold channelA
  rw [mprOfPointwise_marginal]
  by_cases hi : 0 ∈ S <;> by_cases hs : S.card = 1 <;>
    simp [hi, hs, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, bernWeight] <;> ring

theorem channelI_actual_marginals (q ε : I) (S : Finset (Fin 3)) (i : Fin 3) :
    (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2).marginal S i =
      if i ∈ S then (if i = 0 then (if S.card = 1 then 1 else (ε : ℝ)) else (q : ℝ)) else 0 := by
  classical
  fin_cases i
  · simpa using channelI_marginal_first q ε S
  · unfold channelI
    rw [mprOfPointwise_marginal]
    by_cases hi : (1 : Fin 3) ∈ S <;>
      simp [hi, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, bernWeight] <;> ring
  · unfold channelI
    rw [mprOfPointwise_marginal]
    by_cases hi : (2 : Fin 3) ∈ S <;>
      simp [hi, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, bernWeight] <;> ring

theorem channelA_actual_marginals (q ε : I) (S : Finset (Fin 3)) (i : Fin 3) :
    (channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2).marginal S i =
      if i ∈ S then (if i = 0 then (if S.card = 1 then 1 else (ε : ℝ)) else (q : ℝ)) else 0 := by
  classical
  fin_cases i
  · simpa using channelA_marginal_first q ε S
  · unfold channelA
    rw [mprOfPointwise_marginal]
    by_cases hi : (1 : Fin 3) ∈ S <;>
      simp [hi, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, bernWeight] <;> ring
  · unfold channelA
    rw [mprOfPointwise_marginal]
    by_cases hi : (2 : Fin 3) ∈ S <;>
      simp [hi, Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_bool, bernWeight] <;> ring

/-- The shared and independent three-user reception laws have exactly the
same marginals throughout the full parameter interval. -/
theorem channels_AI_same_marginals (q ε : I) (S : Finset (Fin 3)) (i : Fin 3) :
    (channelA q ε q.2.1 q.2.2 ε.2.1 ε.2.2).marginal S i =
      (channelI q ε q.2.1 q.2.2 ε.2.1 ε.2.2).marginal S i :=
  (channelA_actual_marginals q ε S i).trans (channelI_actual_marginals q ε S i).symm

open Lean Elab Command in
run_cmd do
  for n in [``channelA_marked, ``channelI_marked, ``channelA_service, ``channelI_service,
      ``channelA_actual_interferer_kernel, ``channelI_actual_interferer_kernel,
      ``channelA_decode_mono, ``channelI_decode_mono,
      ``channelA_full_stoch_dom, ``channelI_full_stoch_dom,
      ``channelA_marginal_first, ``channelI_marginal_first, ``channelI_actual_marginals,
      ``channelA_actual_marginals, ``channels_AI_same_marginals] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
