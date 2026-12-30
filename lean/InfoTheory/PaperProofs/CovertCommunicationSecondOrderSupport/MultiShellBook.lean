import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellKLPrune
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellExpurgation
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiShellPrunedWarden
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.MultiWardenKLBudget
import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.ShellTesting

/-! Theorem 1, Step 1. Realize the composition and relabel the retained
keys. Both reliability and the output mixture refer to the same code. -/
open InfoTheory InfoTheory.Bridge Real Finset Filter
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder
noncomputable section

variable {I Z Y : Type*} [Fintype I] [DecidableEq I] [Fintype Z] [Fintype Y]
  {n K M : ℕ}

theorem multiShell_word (m : I → ℕ) (hm : (∑ i, m i) ≤ n) :
    ∃ x : Fin n → Option I, ∀ i, (univ.filter fun j => x j = some i).card = m i := by
  let w : Option I → ℕ := fun a => a.elim (n - ∑ i, m i) m
  have hw : Fintype.card (Σ a, Fin (w a)) = n := by
    rw [Fintype.card_sigma, Fintype.sum_option]
    change Fintype.card (Fin (w none)) + ∑ i, Fintype.card (Fin (w (some i))) = n
    rw [Fintype.card_fin, sum_congr rfl (fun i _ => Fintype.card_fin (w (some i)))]
    exact Nat.sub_add_cancel hm
  let e := Fintype.equivOfCardEq (show Fintype.card (Fin n) = Fintype.card (Σ a, Fin (w a))
    by rw [Fintype.card_fin, hw])
  refine ⟨fun j => (e j).1, fun i => ?_⟩
  let f : (Σ a, Fin (w a)) → ℕ := fun a => if a.1 = some i then 1 else 0
  have h : (∑ j, f (e j)) = m i := by
    rw [Equiv.sum_comp, Fintype.sum_sigma]
    have he (a : Option I) : (∑ j : Fin (w a), f ⟨a,j⟩) =
        if a = some i then w a else 0 := by
      change (∑ _ : Fin (w a), if a = some i then (1:ℕ) else 0) = _
      rw [sum_const, card_univ, Fintype.card_fin]
      split <;> simp
    exact (sum_congr rfl (fun a _ => he a)).trans (Fintype.sum_ite_eq' (some i) w)
  simpa [f] using h

theorem multiShell_book (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (x : Fin n → Option I) (hn : 2 ≤ n) (hK : 0 < K) (hM : 2 ≤ M+1)
    (hM' : (n:ℝ)^4 ≤ ((M+1:ℕ):ℝ)) (γ ε : ℝ)
    (X : Fin K → Fin (M+1) → Equiv.Perm (Fin n))
    (hmiss : multiTrueMiss (P none) (P ∘ x) γ ≤ ε - (n:ℝ)^(-(1/8:ℝ)))
    (havg : (∑ k, ∑ j, multiBookFalsePass (P none) (P ∘ x) γ (X k) j) /
      ((K:ℝ)*((M+1:ℕ):ℝ)) ≤ 1 / (n:ℝ)^10)
    (hsel : finiteTV (multiEmpirical (Q ∘ x) (Function.uncurry X))
      (permutedRows (Q ∘ x)).pmf ≤ 1 / (n:ℝ)^10) :
    ∃ k m : ℕ, k+1 ≤ K ∧ m+1 = ⌊(1-1/(n:ℝ)^4)*((M+1:ℕ):ℝ)⌋₊ ∧
      ∃ (enc : Fin (k+1) → Fin (m+1) → Fin n → Option I)
        (dec : Fin (k+1) → (Fin n → Y) → Fin (m+1)),
        (∀ a j, (∑ y, if dec a y ≠ j then (trueWordLaw (P ∘ enc a j)).pmf y else 0) ≤ ε) ∧
        finiteTV (multiWardenMixture Q (Function.uncurry enc)).pmf
          (permutedRows (Q ∘ x)).pmf ≤ 4 / (n:ℝ)^4 := by
  obtain ⟨_,hS,_,hm,hpair,e,d,hd⟩ :=
    multiShell_expurgation hn hK hM (P none) (P ∘ x) γ ε X hmiss havg
  let S := univ.filter fun k => (∑ j, multiBookFalsePass (P none) (P ∘ x) γ (X k) j) /
    ((M+1:ℕ):ℝ) ≤ 1/(n:ℝ)^6
  let N := ⌊(1-1/(n:ℝ)^4)*((M+1:ℕ):ℝ)⌋₊
  change S.Nonempty at hS
  change 0 < N at hm
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (card_pos.mpr hS).ne'
  obtain ⟨m,hNm⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  change S.card = k+1 at hk
  change N = m+1 at hNm
  have hk' : k+1 ≤ K := by rw [← hk]; exact (card_le_univ S).trans_eq (Fintype.card_fin _)
  refine ⟨k,m,hk',hNm.symm,?_⟩
  let f := (finCongr hk.symm).trans S.equivFin.symm
  let g := finCongr hNm.symm
  let B := fun a : ↥S => fun j : Fin N => X a.val (e a j)
  let W := fun a j => B (f a) (g j)
  let enc := fun a j => x ∘ W a j
  refine ⟨enc, fun a y => g.symm (d (f a) y), ?_, ?_⟩
  · intro a j
    simp only [ne_eq, Equiv.symm_apply_eq]
    exact (hd (f a) (g j)).2.2
  letI : NeZero K := ⟨hK.ne'⟩
  let R := Q ∘ x
  let P₀ := multiEmpiricalLaw R (Function.uncurry X)
  let P₁ := multiWardenMixture Q (Function.uncurry enc)
  have hp₀ : P₀.pmf = multiEmpirical R (Function.uncurry X) := multiEmpiricalLaw_pmf _ _
  have hp₁ : P₁.pmf = multiEmpirical R (Function.uncurry B) := by
    change (multiEmpiricalLaw R (Function.uncurry W)).pmf = _
    rw [multiEmpiricalLaw_pmf]
    funext z
    let F := f.prodCongr g
    unfold multiEmpirical
    rw [Fintype.card_congr F]
    congr 1
    exact Fintype.sum_equiv F _ _ (fun _ => rfl)
  have htv := (abs_le.mp (finiteTV_change_alternative (permutedRows R) P₁ P₀)).2
  rw [hp₀, hp₁] at htv
  have hpr := multiPrunedWarden_tv R X hS e hm hK (η := 1/(n:ℝ)^4) hpair
  change finiteTV (multiEmpirical R (Function.uncurry B))
    (multiEmpirical R (Function.uncurry X)) ≤ _ at hpr
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have h1 := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (n:ℝ)^4) hM'
  have h2 := div_le_div_of_nonneg_left zero_le_one (by positivity : 0 < (n:ℝ)^4)
    (pow_le_pow_right₀ hn' (by decide : 4 ≤ 10))
  change finiteTV P₁.pmf (permutedRows R).pmf ≤ _
  rw [hp₁]
  change finiteTV (multiEmpirical R (Function.uncurry X)) (permutedRows R).pmf ≤ _ at hsel
  rw [show (4:ℝ) / (n:ℝ)^4 = 4 * (1/(n:ℝ)^4) by ring]
  linarith only [htv,hpr,hsel,h1,h2]

theorem multiShell_book_kl (P : Option I → ProbDist Y) (Q : Option I → ProbDist Z)
    (hQ : ∀ z, 0 < (Q none).pmf z)
    (H : Submodule ℝ (EuclideanSpace ℝ Z)) (u : I → H)
    (hu : ∀ i, multiWardenU (Q none) (Q (some i)) = (u i : EuclideanSpace ℝ Z))
    {d b : I → ℝ} {c s : ℝ} {g : H}
    (hs : 0 < s) (hg : ‖g‖ = 1) (hb : b ∈ compositionFace u d c g s) :
    ∀ᶠ n : ℕ in atTop, ∀ (x : Fin n → Option I),
    (∀ i, (univ.filter fun j => x j = some i).card = multiRoundedCount b n i) →
    ∀ {K M : ℕ} (hn : 2 ≤ n) (hK : 0 < K) (hM : 2 ≤ M+1)
    (hM' : (n:ℝ)^4 ≤ ((M+1:ℕ):ℝ)) (γ ε : ℝ)
    (X : Fin K → Fin (M+1) → Equiv.Perm (Fin n))
    (hmiss : multiTrueMiss (P none) (P ∘ x) γ ≤ ε - (n:ℝ)^(-(1/8:ℝ)))
    (havg : (∑ k, ∑ j, multiBookFalsePass (P none) (P ∘ x) γ (X k) j) /
      ((K:ℝ)*((M+1:ℕ):ℝ)) ≤ 1 / (n:ℝ)^10)
    (hsel : finiteTV (multiEmpirical (Q ∘ x) (Function.uncurry X))
      (permutedRows (Q ∘ x)).pmf ≤ 1 / (n:ℝ)^10),
    ∃ k m : ℕ, k+1 ≤ K ∧ m+1 = ⌊(1-1/(n:ℝ)^4)*((M+1:ℕ):ℝ)⌋₊ ∧
      ∃ (enc : Fin (k+1) → Fin (m+1) → Fin n → Option I)
        (dec : Fin (k+1) → (Fin n → Y) → Fin (m+1)),
        (∀ a j, (∑ y, if dec a y ≠ j then (trueWordLaw (P ∘ enc a j)).pmf y else 0) ≤ ε) ∧
        klNats (multiWardenMixture Q (Function.uncurry enc)) (iidDist (Q none) n) ≤ s^2/2 := by
  filter_upwards [multiShell_kl_after_pruning Q hQ H u hu hs hg hb] with n hkl
  intro x hx K M hn hK hM hM' γ ε X hmiss havg hsel
  obtain ⟨k,m,hk,hm,enc,dec,herr,hcov⟩ :=
    multiShell_book P Q x hn hK hM hM' γ ε X hmiss havg hsel
  exact ⟨k,m,hk,hm,enc,dec,herr,hkl x hx _ hcov⟩

end
open Lean in
run_cmd do
  for decl in [``multiShell_word, ``multiShell_book, ``multiShell_book_kl] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
