import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellDecoder

/-! Theorem 1, Step 1. Two-stage deterministic pruning of a keyed book.
The exact loss from taking the floor is retained in the pair count. -/

open InfoTheory Finset Real

namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section

variable {K N n M : ℕ} {Y : Type*} [Fintype Y]

/-- A lower bound on the number retained at a closed threshold. -/
private theorem threshold_keep (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i)
    {a t : ℝ} (ht : 0 < t) (ha : ∑ i, f i ≤ a * N) :
    (1 - a / t) * N ≤ ((univ.filter fun i => f i ≤ t).card : ℝ) := by
  have h : (∑ i, (t - f i)) ≤ ∑ i, if f i ≤ t then t else 0 := by
    refine sum_le_sum fun i _ => ?_
    split
    · exact sub_le_self _ (hf i)
    · next hi => exact sub_nonpos.mpr (le_of_not_ge hi)
  rw [sum_sub_distrib, ← sum_filter, sum_const, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, nsmul_eq_mul] at h
  apply le_of_mul_le_mul_right _ ht
  calc
    _ = (N:ℝ)*t - a*N := by field_simp
    _ ≤ _ := by linarith only [ha, h]

/-- The actual threshold parameters, valid at every n ≥ 2. -/
private theorem pruning_budgets (hn : 2 ≤ n) :
    let η : ℝ := 1 / (n:ℝ)^4
    let ρ : ℝ := 1 / (n:ℝ)^6
    let τ : ℝ := (n:ℝ)^(-(1/8:ℝ))
    η ≤ 1/2 ∧ (1 / (n:ℝ)^10) / ρ = η ∧ ρ / τ ≤ η := by
  intro η ρ τ
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0:ℝ) < n := by linarith
  have hn₁ : (1:ℝ) ≤ n := by linarith
  have ht : 1 / (n:ℝ)^2 ≤ τ := by
    unfold τ
    rw [Real.rpow_neg hpos.le, one_div, inv_le_inv₀ (by positivity) (by positivity)]
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num)
      (hn'.trans (le_self_pow₀ hn₁ (by decide : 4 ≠ (0:ℕ))))
  · unfold η ρ
    field_simp
  · have ht₀ : 0 < τ := by unfold τ; positivity
    apply (div_le_iff₀ ht₀).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (show 0 ≤ η by unfold η; positivity))
    unfold η ρ
    field_simp
    exact le_rfl

/-- A key survives exactly if its mean false-pass probability does not
exceed n⁻⁶. At each surviving key count the eligible messages first, then
select exactly the prescribed integer number via an injection. -/
theorem multiExpurgation_counts (hn : 2 ≤ n) (hK : 0 < K) (hN : 2 ≤ N)
    (f : Fin K → Fin N → ℝ) (hf : ∀ k j, 0 ≤ f k j)
    (havg : (∑ k, ∑ j, f k j) / ((K:ℝ)*N) ≤ 1 / (n:ℝ)^10) :
    let η : ℝ := 1 / (n:ℝ)^4
    let ρ : ℝ := 1 / (n:ℝ)^6
    let τ : ℝ := (n:ℝ)^(-(1/8:ℝ))
    let S := univ.filter fun k => (∑ j, f k j) / N ≤ ρ
    let m := ⌊(1-η)*(N:ℝ)⌋₊
    (1-η)*K ≤ (S.card:ℝ) ∧ S.Nonempty ∧ (K = 1 → S = univ) ∧ 0 < m ∧
    (1-2*η)*K*N - K ≤ (S.card:ℝ)*m ∧
    (∀ k ∈ S, (1-ρ/τ)*N ≤ ((univ.filter fun j => f k j ≤ τ).card : ℝ)) ∧
    ∃ e : ↥S → Fin m ↪ Fin N, ∀ k j, f k.val (e k j) ≤ τ := by
  intro η ρ τ S m
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hk : (0:ℝ) < K := by exact_mod_cast hK
  have hN' : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hN₀ : (0:ℝ) < N := by linarith
  have hp : 0 < ρ := by unfold ρ; positivity
  have ht : 0 < τ := by unfold τ; positivity
  have hη : 0 ≤ η := by unfold η; positivity
  obtain ⟨hhalf, hdiv, hsmall⟩ := pruning_budgets hn
  change η ≤ 1/2 at hhalf
  change ρ / τ ≤ η at hsmall
  have hsum : ∑ k, (∑ j, f k j) / N ≤ (1 / (n:ℝ)^10)*K := by
    rw [← sum_div, div_le_iff₀ hN₀, mul_assoc]
    exact (div_le_iff₀ (mul_pos hk hN₀)).mp havg
  have hs : (1-η)*K ≤ (S.card:ℝ) := by
    have h := threshold_keep (fun k => (∑ j, f k j) / N)
      (fun k => div_nonneg (sum_nonneg fun j _ => hf k j) hN₀.le) hp hsum
    rw [hdiv] at h
    exact h
  have hs₀ : S.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (lt_of_lt_of_le (mul_pos (by linarith : 0 < 1-η) hk) hs)
  have hs₁ : K = 1 → S = univ := by
    intro h
    apply eq_of_subset_of_card_le (subset_univ S)
    rw [card_univ, Fintype.card_fin]
    exact h.le.trans (card_pos.mpr hs₀)
  have hm : 0 < m := by
    apply Nat.floor_pos.mpr
    nlinarith only [mul_le_mul_of_nonneg_right hhalf hN₀.le, hN']
  have hpair : (1-2*η)*K*N - K ≤ (S.card:ℝ)*m := by
    have hs' : (S.card:ℝ) ≤ K := by exact_mod_cast (card_le_univ S).trans_eq (Fintype.card_fin K)
    have hm' : (1-η)*N < (m:ℝ) + 1 := Nat.lt_floor_add_one _
    have hprod := mul_le_mul_of_nonneg_right hs
      (mul_nonneg (show 0 ≤ 1-η by linarith) hN₀.le)
    have hfloor := mul_le_mul_of_nonneg_left hm'.le (Nat.cast_nonneg S.card : (0:ℝ) ≤ _)
    nlinarith only [hs', hprod, hfloor, mul_nonneg (sq_nonneg η) (mul_pos hk hN₀).le]
  have hgood (k : Fin K) (hkS : k ∈ S) :
      (1-ρ/τ)*N ≤ ((univ.filter fun j => f k j ≤ τ).card : ℝ) :=
    threshold_keep (f k) (hf k) ht ((div_le_iff₀ hN₀).mp (mem_filter.mp hkS).2)
  refine ⟨hs,hs₀,hs₁,hm,hpair,hgood,?_⟩
  have he (k : ↥S) : ∃ e : Fin m ↪ Fin N, ∀ j, f k.val (e j) ≤ τ := by
    let T := univ.filter fun j => f k.val j ≤ τ
    have hcard : m ≤ T.card := Nat.floor_le_of_le
      ((mul_le_mul_of_nonneg_right (sub_le_sub_left hsmall 1) hN₀.le).trans
        (hgood _ k.property))
    let e := (Fin.castLEEmb hcard).trans T.equivFin.symm.toEmbedding
    exact ⟨e.trans (Function.Embedding.subtype _), fun j => (mem_filter.mp (e j).property).2⟩
  choose e he using he
  exact ⟨e, he⟩

/-- A decoder restricted to retained messages can map dropped answers
arbitrarily. Every retained correct decision remains correct. -/
private theorem restricted_error {m : ℕ} [Nonempty (Fin m)]
    (e : Fin m ↪ Fin N) (d : (Fin n → Y) → Fin N)
    (P : ProbDist (Fin n → Y)) (j : Fin m) :
    (∑ y, if Function.invFun e (d y) ≠ j then P.pmf y else 0) ≤
      ∑ y, if d y ≠ e j then P.pmf y else 0 := by
  refine sum_le_sum fun y _ => ?_
  by_cases h : d y = e j
  · rw [h, Function.leftInverse_invFun e.injective j]
    simp
  · rw [ite_eq_left h]
    split <;> first | exact le_rfl | exact P.nonneg y

/-- Uniform per-key, per-message reliability for the actual retained
encoder and a deterministic decoder on the new message alphabet.
No independence between the selected words is assumed. -/
theorem multiShell_expurgation (hn : 2 ≤ n) (hK : 0 < K) (hM : 2 ≤ M+1)
    (Q : ProbDist Y) (R : Fin n → ProbDist Y) (γ ε : ℝ)
    (X : Fin K → Fin (M+1) → Equiv.Perm (Fin n))
    (hmiss : multiTrueMiss Q R γ ≤ ε - (n:ℝ)^(-(1/8:ℝ)))
    (havg : (∑ k, ∑ j, multiBookFalsePass Q R γ (X k) j) /
      ((K:ℝ)*((M+1:ℕ):ℝ)) ≤ 1 / (n:ℝ)^10) :
    let η : ℝ := 1 / (n:ℝ)^4
    let ρ : ℝ := 1 / (n:ℝ)^6
    let τ : ℝ := (n:ℝ)^(-(1/8:ℝ))
    let f := fun k j => multiBookFalsePass Q R γ (X k) j
    let S := univ.filter fun k => (∑ j, f k j) / ((M+1:ℕ):ℝ) ≤ ρ
    let m := ⌊(1-η)*((M+1:ℕ):ℝ)⌋₊
    (1-η)*K ≤ (S.card:ℝ) ∧ S.Nonempty ∧ (K = 1 → S = univ) ∧ 0 < m ∧
    (1-2*η)*K*((M+1:ℕ):ℝ) - K ≤ (S.card:ℝ)*m ∧
    ∃ (e : ↥S → Fin m ↪ Fin (M+1)) (d : ↥S → (Fin n → Y) → Fin m),
      ∀ k j, f k.val (e k j) ≤ τ ∧
        multiTrueMiss Q (R ∘ X k.val (e k j)) γ = multiTrueMiss Q R γ ∧
        (∑ y, if d k y ≠ j then (trueWordLaw (R ∘ X k.val (e k j))).pmf y else 0) ≤ ε := by
  intro η ρ τ f S m
  have hf (k : Fin K) (j : Fin (M+1)) : 0 ≤ f k j := by
    unfold f multiBookFalsePass
    refine sum_nonneg fun y _ => mul_nonneg (ProbDist.nonneg _ _) ?_
    split <;> norm_num
  obtain ⟨hs,hs₀,hs₁,hm,hpair,_,e,he⟩ := multiExpurgation_counts hn hK hM f hf havg
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  let d (k : ↥S) (y : Fin n → Y) :=
    Function.invFun (e k) (multiThresholdDecoder Q R γ (X k.val) y)
  refine ⟨hs,hs₀,hs₁,hm,hpair,e,d,fun k j =>
    ⟨he k j,multiTrueMiss_perm Q R γ _,?_⟩⟩
  exact (restricted_error (e k) (multiThresholdDecoder Q R γ (X k.val))
    (trueWordLaw (R ∘ X k.val (e k j))) j).trans
    ((multiDecoderError_le Q R γ (X k.val) (e k j)).trans
      ((add_le_add hmiss (he k j)).trans_eq (sub_add_cancel ε τ)))

end

open Lean in
run_cmd do
  for decl in [``threshold_keep, ``pruning_budgets, ``multiExpurgation_counts,
      ``restricted_error, ``multiShell_expurgation] do
    let axioms ← Lean.collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
