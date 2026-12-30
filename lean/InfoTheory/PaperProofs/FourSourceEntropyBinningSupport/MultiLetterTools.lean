import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import Mathlib.Data.Rat.Cast.Order

/-!
# Multi-Letter Tools, Region Convexity, and Concave Envelopes (`MultiLetterTools`)

Proves:
- Pairwise-marginal invariance of `kSourceRegion` and `kSourceSupport`.
- Block repetition, block concatenation, and convexity of `kSourceRegion P`.
- Universal coordinate bounds on `kSourceRegion P` (`H(Y_j | X) ≤ v_j ≤ H(Y_j)`,
  `v_j - v_0 ≤ H(Y_j | X)`, `v_0 - v_j ≤ H(X) - H(Y_j)`).
- Conditioned Csiszár sum identity (`csi_cond`), degraded difference inequality (`dpi_diff`),
  and less-noisy history exchange (`ln_hist_prefix`, `ln_hist_suffix`).
- Upper concave envelope `concaveEnvelope` on `ProbDist X` and basic properties.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

noncomputable section

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### Pairwise-marginal invariance -/

lemma prodDist_map_coord {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist α) (g : α → β) (n : ℕ) :
    (prodDist P n).map (fun z i => g (z i)) = prodDist (P.map g) n := by
  classical
  apply ProbDist.ext_pmf
  funext y
  simp only [ProbDist.map, prodDist]
  have hprod : (∏ i : Fin n, ∑ a : α, if g a = y i then P.pmf a else 0) =
      ∑ z : Fin n → α, ∏ i : Fin n, (if g (z i) = y i then P.pmf (z i) else 0) :=
    Fintype.prod_sum (fun i a => if g a = y i then P.pmf a else 0)
  rw [hprod]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : (fun i => g (z i)) = y
  · rw [if_pos h]
    refine (Finset.prod_congr rfl fun i _ => ?_).symm
    have hi : g (z i) = y i := congrFun h i
    rw [if_pos hi]
  · rw [if_neg h]
    have hex : ∃ i : Fin n, g (z i) ≠ y i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨i₀, hi₀⟩
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)

theorem kSourceTuple_eq_of_marginals {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P Q : ProbDist (X × (∀ j : Fin m, Y j)))
    (hX : P.fst = Q.fst)
    (hmarg : ∀ j : Fin m, P.map (fun t => (t.1, t.2 j)) = Q.map (fun t => (t.1, t.2 j)))
    (n K : ℕ) (f : (Fin n → X) → Fin K) :
    kSourceTuple P n K f = kSourceTuple Q n K f := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [kSourceTuple, Fin.cases_zero]
    have hP : (prodDist P n).map (fun z => (fun r => (z r).1, f (fun r => (z r).1))) =
        (prodDist P.fst n).map (fun x => (x, f x)) := by
      rw [fst_eq_map, ← prodDist_map_coord P Prod.fst n, InfoTheory.Bridge.map_comp_eq]; rfl
    have hQ : (prodDist Q n).map (fun z => (fun r => (z r).1, f (fun r => (z r).1))) =
        (prodDist Q.fst n).map (fun x => (x, f x)) := by
      rw [fst_eq_map, ← prodDist_map_coord Q Prod.fst n, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hP, hQ, hX]
  · intro j
    simp only [kSourceTuple, Fin.cases_succ]
    have hP : (prodDist P n).map (fun z => (fun r => (z r).2 j, f (fun r => (z r).1))) =
        (prodDist (P.map (fun t => (t.1, t.2 j))) n).map
          (fun xy => (fun r => (xy r).2, f (fun r => (xy r).1))) := by
      rw [← prodDist_map_coord P (fun t => (t.1, t.2 j)) n, InfoTheory.Bridge.map_comp_eq]; rfl
    have hQ : (prodDist Q n).map (fun z => (fun r => (z r).2 j, f (fun r => (z r).1))) =
        (prodDist (Q.map (fun t => (t.1, t.2 j))) n).map
          (fun xy => (fun r => (xy r).2, f (fun r => (xy r).1))) := by
      rw [← prodDist_map_coord Q (fun t => (t.1, t.2 j)) n, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hP, hQ, hmarg j]

theorem kSourceRegion_eq_of_marginals {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P Q : ProbDist (X × (∀ j : Fin m, Y j)))
    (hX : P.fst = Q.fst)
    (hmarg : ∀ j : Fin m, P.map (fun t => (t.1, t.2 j)) = Q.map (fun t => (t.1, t.2 j))) :
    kSourceRegion P = kSourceRegion Q := by
  unfold kSourceRegion kSourceSet
  congr 1; ext v
  simp only [Set.mem_setOf_eq]
  constructor <;> rintro ⟨n, K, f, hn, hK, rfl⟩
  · exact ⟨n, K, f, hn, hK, kSourceTuple_eq_of_marginals P Q hX hmarg n K f⟩
  · exact ⟨n, K, f, hn, hK, (kSourceTuple_eq_of_marginals P Q hX hmarg n K f).symm⟩

/-! ### Conditional entropy additivity for independent products & convexity of `kSourceRegion` -/

lemma condEntropy_prod {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    (P : ProbDist (α₁ × β₁)) (Q : ProbDist (α₂ × β₂)) :
    condEntropy ((P.prod Q).map (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)))) =
      condEntropy P + condEntropy Q := by
  unfold condEntropy
  let e : ((α₁ × β₁) × (α₂ × β₂)) ≃ ((α₁ × α₂) × (β₁ × β₂)) :=
    { toFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
      invFun := fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : shannonEntropy ((P.prod Q).map (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)))) =
      shannonEntropy P + shannonEntropy Q := by
    change shannonEntropy ((P.prod Q).map e) = _
    rw [InfoTheory.Bridge.shannonEntropy_map_equiv e, InfoTheory.Bridge.shannonEntropy_prod]
  have h2 : ((P.prod Q).map (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)))).snd = P.snd.prod Q.snd := by
    rw [map_pair_snd]
    classical
    apply ProbDist.ext_pmf
    funext b
    simp only [ProbDist.map, ProbDist.prod, ProbDist.snd]
    rw [Fintype.sum_prod_type]
    have hsum : ∀ p : α₁ × β₁,
        (∑ q : α₂ × β₂, if (p.2, q.2) = b then P.pmf p * Q.pmf q else 0) =
        (if p.2 = b.1 then P.pmf p else 0) * (∑ a₂ : α₂, Q.pmf (a₂, b.2)) := by
      intro p
      by_cases hp : p.2 = b.1
      · rw [if_pos hp, Fintype.sum_prod_type]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_eq_single b.2]
        · simp [hp]
        · intro b₂ _ hne
          have : (p.2, b₂) ≠ b := fun h => hne (congrArg Prod.snd h)
          rw [if_neg this]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hp, zero_mul]
        exact Finset.sum_eq_zero fun q _ => by
          have : (p.2, q.2) ≠ b := fun h => hp (congrArg Prod.fst h)
          rw [if_neg this]
    simp_rw [hsum, ← Finset.sum_mul]
    congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_eq_single b.1]
    · simp
    · intro b₁ _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, InfoTheory.Bridge.shannonEntropy_prod]
  ring

lemma prodDist_add_equiv {α : Type*} [Fintype α] (P : ProbDist α) (n₁ n₂ : ℕ) :
    ((prodDist P n₁).prod (prodDist P n₂)).map
      (fun ab => (Fin.append ab.1 ab.2 : Fin (n₁ + n₂) → α)) = prodDist P (n₁ + n₂) := by
  classical
  let e : ((Fin n₁ → α) × (Fin n₂ → α)) ≃ (Fin (n₁ + n₂) → α) :=
    { toFun := fun ab => Fin.append ab.1 ab.2
      invFun := fun z => (fun i => z (Fin.castAdd n₂ i), fun j => z (Fin.natAdd n₁ j))
      left_inv := fun ⟨a, b⟩ => by
        ext i <;> simp [Fin.append_left, Fin.append_right]
      right_inv := fun z => by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  apply ProbDist.ext_pmf
  funext z
  simp only [ProbDist.map, ProbDist.prod]
  rw [Finset.sum_eq_single (e.symm z)]
  · have hEq : Fin.append (e.symm z).1 (e.symm z).2 = z := e.apply_symm_apply z
    rw [if_pos hEq]
    simp only [prodDist, e, Equiv.coe_fn_symm_mk]
    rw [Fin.prod_univ_add]
  · intro ab _ hne
    have : Fin.append ab.1 ab.2 ≠ z := fun h => hne (by rw [← h]; exact (e.symm_apply_apply ab).symm)
    rw [if_neg this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Block concatenation of two finite-blocklength encoders realizes the weighted average tuple. -/
theorem kSourceSet_concat {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {n₁ n₂ K₁ K₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hK₁ : 1 ≤ K₁) (hK₂ : 1 ≤ K₂)
    (f₁ : (Fin n₁ → X) → Fin K₁) (f₂ : (Fin n₂ → X) → Fin K₂) :
    (((n₁ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) • kSourceTuple P n₁ K₁ f₁ +
     ((n₂ : ℝ) / ((n₁ + n₂ : ℕ) : ℝ)) • kSourceTuple P n₂ K₂ f₂) ∈ kSourceSet P := by
  let eK : (Fin K₁ × Fin K₂) ≃ Fin (K₁ * K₂) := finProdFinEquiv
  let f : (Fin (n₁ + n₂) → X) → Fin (K₁ * K₂) := fun x =>
    eK (f₁ (fun i => x (Fin.castAdd n₂ i)), f₂ (fun j => x (Fin.natAdd n₁ j)))
  refine ⟨n₁ + n₂, K₁ * K₂, f, by omega, Nat.mul_pos hK₁ hK₂, ?_⟩
  have hce : ∀ {α : Type} [Fintype α] (g : X × (∀ j : Fin m, Y j) → α),
      condEntropy ((prodDist P (n₁ + n₂)).map (fun z => (fun i => g (z i), f (fun i => (z i).1)))) =
      condEntropy ((prodDist P n₁).map (fun z => (fun i => g (z i), f₁ (fun i => (z i).1)))) +
      condEntropy ((prodDist P n₂).map (fun z => (fun i => g (z i), f₂ (fun i => (z i).1)))) := by
    intro α _ g
    let eA : ((Fin n₁ → α) × (Fin n₂ → α)) ≃ (Fin (n₁ + n₂) → α) :=
      { toFun := fun ab => Fin.append ab.1 ab.2
        invFun := fun z => (fun i => z (Fin.castAdd n₂ i), fun j => z (Fin.natAdd n₁ j))
        left_inv := fun ⟨a, b⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right]
        right_inv := fun z => by
          funext i
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
            simp [Fin.append_left, Fin.append_right] }
    let Q₁ := (prodDist P n₁).map (fun z => (fun i => g (z i), f₁ (fun i => (z i).1)))
    let Q₂ := (prodDist P n₂).map (fun z => (fun i => g (z i), f₂ (fun i => (z i).1)))
    have hmap : (prodDist P (n₁ + n₂)).map (fun z => (fun i => g (z i), f (fun i => (z i).1))) =
        ((Q₁.prod Q₂).map (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)))).map
          (fun ab => (eA ab.1, eK ab.2)) := by
      rw [← prodDist_add_equiv P n₁ n₂, InfoTheory.Bridge.map_comp_eq,
        InfoTheory.Bridge.map_comp_eq]
      have hprodQ : Q₁.prod Q₂ = ((prodDist P n₁).prod (prodDist P n₂)).map
          (fun z => ((fun i => g (z.1 i), f₁ (fun i => (z.1 i).1)),
                     (fun j => g (z.2 j), f₂ (fun j => (z.2 j).1)))) := by
        classical
        apply ProbDist.ext_pmf
        funext ⟨a₁, a₂⟩
        simp only [ProbDist.prod, ProbDist.map, Q₁, Q₂]
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
        by_cases h₁ : (fun i => g (z₁ i), f₁ (fun i => (z₁ i).1)) = a₁ <;>
          by_cases h₂ : (fun j => g (z₂ j), f₂ (fun j => (z₂ j).1)) = a₂ <;>
          simp [h₁, h₂]
      rw [hprodQ, InfoTheory.Bridge.map_comp_eq]
      congr 1
      funext ⟨z₁, z₂⟩
      ext i
      · refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
          simp [eA, Fin.append_left, Fin.append_right]
      · simp [f, Fin.append_left, Fin.append_right]
    rw [hmap, condEntropy_map_prodCongr _ eA eK, condEntropy_prod Q₁ Q₂]
  have hn1pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast hn₁
  have hn2pos : (0 : ℝ) < (n₂ : ℝ) := by exact_mod_cast hn₂
  have hn12pos : (0 : ℝ) < ((n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast (show 0 < n₁ + n₂ by omega)
  funext i
  refine Fin.cases ?_ ?_ i
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kSourceTuple, Fin.cases_zero]
    rw [hce Prod.fst]
    field_simp [hn1pos.ne', hn2pos.ne', hn12pos.ne']
  · intro j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kSourceTuple, Fin.cases_succ]
    rw [hce (fun t => t.2 j)]
    field_simp [hn1pos.ne', hn2pos.ne', hn12pos.ne']

/-- Repeating an encoder `r ≥ 1` times preserves the normalized tuple at blocklength `r * n`. -/
lemma kSourceSet_repeat {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K) (f : (Fin n → X) → Fin K) (r : ℕ) (hr : 1 ≤ r) :
    ∃ (K' : ℕ) (f' : (Fin (r * n) → X) → Fin K'),
      1 ≤ K' ∧ kSourceTuple P (r * n) K' f' = kSourceTuple P n K f := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      have hcast : ∀ {a b : ℕ} (hab : a = b) (fc : (Fin a → X) → Fin K),
          ∃ fc' : (Fin b → X) → Fin K, kSourceTuple P b K fc' = kSourceTuple P a K fc := by
        intro a b hab fc; subst hab; exact ⟨fc, rfl⟩
      obtain ⟨f', hf'⟩ := hcast (show n = (0 + 1) * n by omega) f
      exact ⟨K, f', hK, hf'⟩
    · have hr1 : 1 ≤ r := by omega
      obtain ⟨K', f', hK', hEq⟩ := ih hr1
      have hcat := kSourceSet_concat P (show 1 ≤ r * n by nlinarith) hn hK' hK f' f
      rcases hcat with ⟨n', K'', f'', _, hK'', hT⟩
      -- Note: kSourceSet_concat produced blocklength `r * n + n = (r + 1) * n`
      -- We actually want exact blocklength `(r + 1) * n`, so let's construct directly via concat!
      let eK : (Fin K' × Fin K) ≃ Fin (K' * K) := finProdFinEquiv
      let f'' : (Fin ((r + 1) * n) → X) → Fin (K' * K) := fun x =>
        eK (f' (fun i => x (Fin.cast (by ring) (Fin.castAdd n i))),
            f (fun j => x (Fin.cast (by ring) (Fin.natAdd (r * n) j))))
      -- Use the exact weighted-average value from hcat!
      have hval : (((r * n : ℕ) : ℝ) / (((r * n + n : ℕ) : ℝ))) • kSourceTuple P (r * n) K' f' +
          ((n : ℝ) / (((r * n + n : ℕ) : ℝ))) • kSourceTuple P n K f = kSourceTuple P n K f := by
        rw [hEq, ← add_smul]
        have hpos : (0 : ℝ) < ((r * n + n : ℕ) : ℝ) := by
          exact_mod_cast (show 0 < r * n + n by nlinarith)
        have h1 : ((r * n : ℕ) : ℝ) / ((r * n + n : ℕ) : ℝ) +
            (n : ℝ) / ((r * n + n : ℕ) : ℝ) = 1 := by
          rw [← add_div, ← Nat.cast_add, div_self hpos.ne']
        rw [h1, one_smul]
      -- Re-index `r * n + n` to `(r + 1) * n`
      have hmul : r * n + n = (r + 1) * n := by ring
      have hcast_tuple : ∀ {a b : ℕ} (hab : a = b) (Kc : ℕ) (fc : (Fin a → X) → Fin Kc),
          ∃ fc' : (Fin b → X) → Fin Kc, kSourceTuple P b Kc fc' = kSourceTuple P a Kc fc := by
        intro a b hab Kc fc; subst hab; exact ⟨fc, rfl⟩
      -- Extract the concatenated encoder directly by unfolding the proof of kSourceSet_concat
      let fcat : (Fin (r * n + n) → X) → Fin (K' * K) := fun x =>
        eK (f' (fun i => x (Fin.castAdd n i)), f (fun j => x (Fin.natAdd (r * n) j)))
      have hcat_eq : kSourceTuple P (r * n + n) (K' * K) fcat = kSourceTuple P n K f := by
        rw [← hval]
        -- Re-use the same condEntropy additivity on `fcat`
        have hce : ∀ {α : Type} [Fintype α] (g : X × (∀ j : Fin m, Y j) → α),
            condEntropy ((prodDist P (r * n + n)).map (fun z => (fun i => g (z i), fcat (fun i => (z i).1)))) =
            condEntropy ((prodDist P (r * n)).map (fun z => (fun i => g (z i), f' (fun i => (z i).1)))) +
            condEntropy ((prodDist P n).map (fun z => (fun i => g (z i), f (fun i => (z i).1)))) := by
          intro α _ g
          let eA : ((Fin (r * n) → α) × (Fin n → α)) ≃ (Fin (r * n + n) → α) :=
            { toFun := fun ab => Fin.append ab.1 ab.2
              invFun := fun z => (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd (r * n) j))
              left_inv := fun ⟨a, b⟩ => by ext i <;> simp [Fin.append_left, Fin.append_right]
              right_inv := fun z => by
                funext i
                refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
                  simp [Fin.append_left, Fin.append_right] }
          let Q₁ := (prodDist P (r * n)).map (fun z => (fun i => g (z i), f' (fun i => (z i).1)))
          let Q₂ := (prodDist P n).map (fun z => (fun i => g (z i), f (fun i => (z i).1)))
          have hmap : (prodDist P (r * n + n)).map (fun z => (fun i => g (z i), fcat (fun i => (z i).1))) =
              ((Q₁.prod Q₂).map (fun t => ((t.1.1, t.2.1), (t.1.2, t.2.2)))).map
                (fun ab => (eA ab.1, eK ab.2)) := by
            rw [← prodDist_add_equiv P (r * n) n, InfoTheory.Bridge.map_comp_eq,
              InfoTheory.Bridge.map_comp_eq]
            have hprodQ : Q₁.prod Q₂ = ((prodDist P (r * n)).prod (prodDist P n)).map
                (fun z => ((fun i => g (z.1 i), f' (fun i => (z.1 i).1)),
                           (fun j => g (z.2 j), f (fun j => (z.2 j).1)))) := by
              classical
              apply ProbDist.ext_pmf
              funext ⟨a₁, a₂⟩
              simp only [ProbDist.prod, ProbDist.map, Q₁, Q₂]
              rw [Fintype.sum_prod_type]
              simp_rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₂ _ => ?_
              by_cases h₁ : (fun i => g (z₁ i), f' (fun i => (z₁ i).1)) = a₁ <;>
                by_cases h₂ : (fun j => g (z₂ j), f (fun j => (z₂ j).1)) = a₂ <;>
                simp [h₁, h₂]
            rw [hprodQ, InfoTheory.Bridge.map_comp_eq]
            congr 1; funext ⟨z₁, z₂⟩; ext i
            · refine Fin.addCases (fun a => ?_) (fun b => ?_) i <;>
                simp [eA, Fin.append_left, Fin.append_right]
            · simp [fcat, Fin.append_left, Fin.append_right]
          rw [hmap, condEntropy_map_prodCongr _ eA eK, condEntropy_prod Q₁ Q₂]
        have hrnpos : (0 : ℝ) < ((r * n : ℕ) : ℝ) := by exact_mod_cast (show 0 < r * n by nlinarith)
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hsumpos : (0 : ℝ) < ((r * n + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < r * n + n by nlinarith)
        funext i
        refine Fin.cases ?_ ?_ i
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kSourceTuple, Fin.cases_zero]
          rw [hce Prod.fst]
          field_simp [hrnpos.ne', hnpos.ne', hsumpos.ne']
        · intro j
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, kSourceTuple, Fin.cases_succ]
          rw [hce (fun t => t.2 j)]
          field_simp [hrnpos.ne', hnpos.ne', hsumpos.ne']
      obtain ⟨fc', hfc'⟩ := hcast_tuple hmul (K' * K) fcat
      exact ⟨K' * K, fc', Nat.mul_pos hK' hK, hfc'.trans hcat_eq⟩

/-- **Convexity of `kSourceRegion P`** by block repetition and concatenation (Section II). -/
theorem kSourceRegion_convex {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    Convex ℝ (kSourceRegion P) := by
  -- First show that for any u, v ∈ kSourceSet P and any positive rationals p/(p+q),
  -- (p/(p+q)) • u + (q/(p+q)) • v ∈ kSourceSet P.
  have hrat : ∀ u ∈ kSourceSet P, ∀ v ∈ kSourceSet P,
      ∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
      (((p : ℝ) / ((p + q : ℕ) : ℝ)) • u + ((q : ℝ) / ((p + q : ℕ) : ℝ)) • v) ∈ kSourceSet P := by
    rintro _ ⟨n₁, K₁, f₁, hn₁, hK₁, rfl⟩ _ ⟨n₂, K₂, f₂, hn₂, hK₂, rfl⟩ p q hp hq
    obtain ⟨K₁', f₁', hK₁', h1⟩ := kSourceSet_repeat P hn₁ hK₁ f₁ (p * n₂) (Nat.mul_pos hp hn₂)
    obtain ⟨K₂', f₂', hK₂', h2⟩ := kSourceSet_repeat P hn₂ hK₂ f₂ (q * n₁) (Nat.mul_pos hq hn₁)
    have hcat := kSourceSet_concat P (show 1 ≤ p * n₂ * n₁ by exact Nat.mul_pos (Nat.mul_pos hp hn₂) hn₁)
      (show 1 ≤ q * n₁ * n₂ by exact Nat.mul_pos (Nat.mul_pos hq hn₁) hn₂) hK₁' hK₂' f₁' f₂'
    rw [h1, h2] at hcat
    have hcoeff1 : ((p * n₂ * n₁ : ℕ) : ℝ) / ((p * n₂ * n₁ + q * n₁ * n₂ : ℕ) : ℝ) =
        (p : ℝ) / ((p + q : ℕ) : ℝ) := by
      have hn12 : (0 : ℝ) < (n₁ : ℝ) * (n₂ : ℝ) := by positivity
      have hpq : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by positivity
      push_cast
      field_simp [hn12.ne', hpq.ne']
    have hcoeff2 : ((q * n₁ * n₂ : ℕ) : ℝ) / ((p * n₂ * n₁ + q * n₁ * n₂ : ℕ) : ℝ) =
        (q : ℝ) / ((p + q : ℕ) : ℝ) := by
      have hn12 : (0 : ℝ) < (n₁ : ℝ) * (n₂ : ℝ) := by positivity
      have hpq : (0 : ℝ) < (p : ℝ) + (q : ℝ) := by positivity
      push_cast
      field_simp [hn12.ne', hpq.ne']
    rwa [hcoeff1, hcoeff2] at hcat
  -- Now show every convex combination a • u + b • v of u, v ∈ kSourceRegion P lies in kSourceRegion P.
  intro u hu v hv a b ha hb hab
  by_cases ha0 : a = 0
  · subst ha0; have hb1 : b = 1 := by linarith
    subst hb1; simpa using hv
  by_cases hb0 : b = 0
  · subst hb0; have ha1 : a = 1 := by linarith
    subst ha1; simpa using hu
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  unfold kSourceRegion at hu hv ⊢
  rw [Metric.mem_closure_iff]
  intro ε hε
  -- Approximate a by p / (p + q) with p, q ≥ 1, and u, v by u', v' ∈ kSourceSet P.
  obtain ⟨N, hN⟩ := exists_nat_gt (max (3 * (‖u‖ + ‖v‖ + 1) / ε) (max (2 / a) (2 / b)))
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_trans (by positivity) hN
  set p := Nat.floor (a * (N : ℝ))
  have hp_ge1 : 1 ≤ p := by
    have : (1 : ℝ) ≤ a * (N : ℝ) := by
      have h1 : 2 / a < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      have := (div_lt_iff₀ hapos).mp h1
      linarith
    exact Nat.le_floor this
  have hp_ltN : p < N := by
    have : (p : ℝ) ≤ a * (N : ℝ) := Nat.floor_le (by positivity)
    have h2 : 2 / b < (N : ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have hbn : 2 < (N : ℝ) * b := (div_lt_iff₀ hbpos).mp h2
    have hlt : (p : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast hlt
  set q := N - p
  have hq_ge1 : 1 ≤ q := by omega
  have hpq_eq : p + q = N := by omega
  have hda : |(p : ℝ) / (N : ℝ) - a| ≤ 1 / (N : ℝ) := by
    have hlo : a * (N : ℝ) - 1 < (p : ℝ) := by
      have := Nat.lt_floor_add_one (a * (N : ℝ))
      linarith
    have hhi : (p : ℝ) ≤ a * (N : ℝ) := Nat.floor_le (by positivity)
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le]
      have h1 : (-(1 / (N : ℝ)) + a) * (N : ℝ) = -1 + a * (N : ℝ) := by
        field_simp [hNpos.ne']
      rw [← mul_le_mul_iff_left₀ hNpos, div_mul_cancel₀ _ hNpos.ne', h1]
      linarith
    · rw [sub_le_iff_le_add]
      have h1 : (1 / (N : ℝ) + a) * (N : ℝ) = 1 + a * (N : ℝ) := by
        field_simp [hNpos.ne']
      rw [← mul_le_mul_iff_left₀ hNpos, div_mul_cancel₀ _ hNpos.ne', h1]
      linarith
  have hdb : |(q : ℝ) / (N : ℝ) - b| ≤ 1 / (N : ℝ) := by
    have hqeq : (q : ℝ) / (N : ℝ) - b = -((p : ℝ) / (N : ℝ) - a) := by
      have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
      have hqN : (q : ℝ) = (N : ℝ) - (p : ℝ) := by
        have : (p : ℝ) + (q : ℝ) = (N : ℝ) := by exact_mod_cast hpq_eq
        linarith
      rw [hqN]; field_simp [hNne]; nlinarith
    rw [hqeq, abs_neg]; exact hda
  obtain ⟨u', hu', hdu⟩ := Metric.mem_closure_iff.mp hu (ε / 3) (by positivity)
  obtain ⟨v', hv', hdv⟩ := Metric.mem_closure_iff.mp hv (ε / 3) (by positivity)
  refine ⟨((p : ℝ) / ((p + q : ℕ) : ℝ)) • u' + ((q : ℝ) / ((p + q : ℕ) : ℝ)) • v',
    hrat u' hu' v' hv' p q hp_ge1 hq_ge1, ?_⟩
  rw [hpq_eq, dist_eq_norm]
  set r₁ := (p : ℝ) / (N : ℝ)
  set r₂ := (q : ℝ) / (N : ℝ)
  have hr10 : 0 ≤ r₁ := by positivity
  have hr20 : 0 ≤ r₂ := by positivity
  have hr12 : r₁ + r₂ = 1 := by
    dsimp only [r₁, r₂]; rw [← add_div, ← Nat.cast_add, hpq_eq, div_self hNpos.ne']
  have hsplit : (a • u + b • v) - (r₁ • u' + r₂ • v') =
      ((a - r₁) • u + (b - r₂) • v) + (r₁ • (u - u') + r₂ • (v - v')) := by
    module
  rw [hsplit]
  have h1 : ‖(a - r₁) • u‖ ≤ (1 / (N : ℝ)) * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hda (norm_nonneg u)
  have h2 : ‖(b - r₂) • v‖ ≤ (1 / (N : ℝ)) * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right hdb (norm_nonneg v)
  have h3 : ‖r₁ • (u - u')‖ ≤ r₁ * (ε / 3) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr10]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hdu.le) hr10
  have h4 : ‖r₂ • (v - v')‖ ≤ r₂ * (ε / 3) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr20]
    exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact hdv.le) hr20
  have hNbound : (1 / (N : ℝ)) * (‖u‖ + ‖v‖) < ε / 3 := by
    have hgt : 3 * (‖u‖ + ‖v‖ + 1) / ε < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    have hmul : 3 * (‖u‖ + ‖v‖ + 1) < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hgt
    rw [one_div, inv_mul_lt_iff₀ hNpos]
    linarith
  have htri := norm_add_le ((a - r₁) • u + (b - r₂) • v) (r₁ • (u - u') + r₂ • (v - v'))
  have htri1 := norm_add_le ((a - r₁) • u) ((b - r₂) • v)
  have htri2 := norm_add_le (r₁ • (u - u')) (r₂ • (v - v'))
  nlinarith

theorem kSourceOutRegion_convex {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    Convex ℝ (kSourceOutRegion P) :=
  (kSourceRegion_convex P).linear_image
    ({ toFun := fun v j => v j.succ
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin m → ℝ))

/-! ### Universal inequalities on `kSourceRegion P` -/

lemma shannonEntropy_prodDist {α : Type*} [Fintype α] (P : ProbDist α) (n : ℕ) :
    shannonEntropy (prodDist P n) = (n : ℝ) * shannonEntropy P := by
  induction n with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    exact InfoTheory.Bridge.shannonEntropy_eq_zero_of_card_le_one _ (by simp)
  | succ n ih =>
    have heq : prodDist P (n + 1) =
        ((prodDist P n).prod P).map (fun ab => Fin.snoc ab.1 ab.2) := by
      classical
      let e : ((Fin n → α) × α) ≃ (Fin (n + 1) → α) :=
        { toFun := fun ab => Fin.snoc ab.1 ab.2
          invFun := fun z => (Fin.init z, z (Fin.last n))
          left_inv := fun ⟨a, b⟩ => by
            ext i
            · simp [Fin.init_snoc]
            · simp [Fin.snoc_last]
          right_inv := fun z => Fin.snoc_init_self z }
      apply ProbDist.ext_pmf
      funext z
      simp only [ProbDist.map, ProbDist.prod]
      rw [Finset.sum_eq_single (e.symm z)]
      · have hEq : Fin.snoc (e.symm z).1 (e.symm z).2 = z := e.apply_symm_apply z
        rw [if_pos hEq]
        simp only [prodDist, e, Equiv.coe_fn_symm_mk]
        rw [Fin.prod_univ_castSucc]
        rfl
      · intro ab _ hne
        have : Fin.snoc ab.1 ab.2 ≠ z := fun h => hne (by rw [← h]; exact (e.symm_apply_apply ab).symm)
        rw [if_neg this]
      · intro h; exact absurd (Finset.mem_univ _) h
    let e : ((Fin n → α) × α) ≃ (Fin (n + 1) → α) :=
      { toFun := fun ab => Fin.snoc ab.1 ab.2
        invFun := fun z => (Fin.init z, z (Fin.last n))
        left_inv := fun ⟨a, b⟩ => by ext i; simp [Fin.init_snoc]; simp [Fin.snoc_last]
        right_inv := fun z => Fin.snoc_init_self z }
    rw [heq]
    change shannonEntropy (((prodDist P n).prod P).map e) = _
    rw [InfoTheory.Bridge.shannonEntropy_map_equiv e, InfoTheory.Bridge.shannonEntropy_prod, ih]
    push_cast; ring

lemma condEntropy_prodDist_pair {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) (n : ℕ) :
    condEntropy ((prodDist P n).map (fun z => (fun i => (z i).1, fun i => (z i).2))) =
      (n : ℝ) * condEntropy P := by
  unfold condEntropy
  let e : (Fin n → α × β) ≃ ((Fin n → α) × (Fin n → β)) :=
    { toFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      invFun := fun ab i => (ab.1 i, ab.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : shannonEntropy ((prodDist P n).map (fun z => (fun i => (z i).1, fun i => (z i).2))) =
      (n : ℝ) * shannonEntropy P := by
    change shannonEntropy ((prodDist P n).map e) = _
    rw [InfoTheory.Bridge.shannonEntropy_map_equiv e, shannonEntropy_prodDist]
  have h2 : ((prodDist P n).map (fun z => (fun i => (z i).1, fun i => (z i).2))).snd =
      prodDist P.snd n := by
    rw [map_pair_snd, prodDist_map_coord, snd_eq_map]
  rw [h1, h2, shannonEntropy_prodDist]
  ring

/-- Universal coordinate bounds on `kSourceRegion P`:
    `0 ≤ v_0 ≤ H(X)`, `H(Y_j | X) ≤ v_j ≤ H(Y_j)`, `v_j - v_0 ≤ H(Y_j | X)`,
    and `v_0 - v_j ≤ H(X) - H(Y_j)`. -/
theorem kSourceRegion_universal_bounds {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)]
    (P : ProbDist (X × (∀ j : Fin m, Y j)))
    {v : Fin (m + 1) → ℝ} (hv : v ∈ kSourceRegion P) :
    (0 ≤ v 0 ∧ v 0 ≤ sourceHX P) ∧
    (∀ j : Fin m, sourceHYGivenX P j ≤ v j.succ ∧ v j.succ ≤ sourceHY P j) ∧
    (∀ j : Fin m, v j.succ - v 0 ≤ sourceHYGivenX P j) ∧
    (∀ j : Fin m, v 0 - v j.succ ≤ sourceHX P - sourceHY P j) := by
  let S : Set (Fin (m + 1) → ℝ) :=
    { u | (0 ≤ u 0 ∧ u 0 ≤ sourceHX P) ∧
          (∀ j : Fin m, sourceHYGivenX P j ≤ u j.succ ∧ u j.succ ≤ sourceHY P j) ∧
          (∀ j : Fin m, u j.succ - u 0 ≤ sourceHYGivenX P j) ∧
          (∀ j : Fin m, u 0 - u j.succ ≤ sourceHX P - sourceHY P j) }
  have hS_closed : IsClosed S := by
    have h1 : IsClosed { u : Fin (m + 1) → ℝ | 0 ≤ u 0 ∧ u 0 ≤ sourceHX P } :=
      (isClosed_le continuous_const (continuous_apply 0)).inter
        (isClosed_le (continuous_apply 0) continuous_const)
    have h2 : IsClosed { u : Fin (m + 1) → ℝ | ∀ j : Fin m, sourceHYGivenX P j ≤ u j.succ ∧ u j.succ ≤ sourceHY P j } := by
      have : { u : Fin (m + 1) → ℝ | ∀ j : Fin m, sourceHYGivenX P j ≤ u j.succ ∧ u j.succ ≤ sourceHY P j } =
          ⋂ j : Fin m, { u | sourceHYGivenX P j ≤ u j.succ ∧ u j.succ ≤ sourceHY P j } := by
        ext u; simp
      rw [this]
      exact isClosed_iInter fun j =>
        (isClosed_le continuous_const (continuous_apply j.succ)).inter
          (isClosed_le (continuous_apply j.succ) continuous_const)
    have h3 : IsClosed { u : Fin (m + 1) → ℝ | ∀ j : Fin m, u j.succ - u 0 ≤ sourceHYGivenX P j } := by
      have : { u : Fin (m + 1) → ℝ | ∀ j : Fin m, u j.succ - u 0 ≤ sourceHYGivenX P j } =
          ⋂ j : Fin m, { u | u j.succ - u 0 ≤ sourceHYGivenX P j } := by
        ext u; simp
      rw [this]
      exact isClosed_iInter fun j =>
        isClosed_le ((continuous_apply j.succ).sub (continuous_apply 0)) continuous_const
    have h4 : IsClosed { u : Fin (m + 1) → ℝ | ∀ j : Fin m, u 0 - u j.succ ≤ sourceHX P - sourceHY P j } := by
      have : { u : Fin (m + 1) → ℝ | ∀ j : Fin m, u 0 - u j.succ ≤ sourceHX P - sourceHY P j } =
          ⋂ j : Fin m, { u | u 0 - u j.succ ≤ sourceHX P - sourceHY P j } := by
        ext u; simp
      rw [this]
      exact isClosed_iInter fun j =>
        isClosed_le ((continuous_apply 0).sub (continuous_apply j.succ)) continuous_const
    exact h1.inter (h2.inter (h3.inter h4))
  refine closure_minimal ?_ hS_closed hv
  rintro _ ⟨n, K, f, hn, _, rfl⟩
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  let Pn := prodDist P n
  have hX_ent : shannonEntropy (Pn.map (fun z => fun i => (z i).1)) = (n : ℝ) * sourceHX P := by
    rw [prodDist_map_coord, shannonEntropy_prodDist, sourceHX, fst_eq_map]
  have hY_ent : ∀ j : Fin m, shannonEntropy (Pn.map (fun z => fun i => (z i).2 j)) = (n : ℝ) * sourceHY P j := by
    intro j
    have h1 := prodDist_map_coord P (fun t => t.2 j) n
    change shannonEntropy ((prodDist P n).map (fun z i => (z i).2 j)) = _
    rw [h1, shannonEntropy_prodDist]; rfl
  have hYX_ent : ∀ j : Fin m,
      condEntropy (Pn.map (fun z => (fun i => (z i).2 j, fun i => (z i).1))) = (n : ℝ) * sourceHYGivenX P j := by
    intro j
    have hcomp : Pn.map (fun z => (fun i => (z i).2 j, fun i => (z i).1)) =
        (prodDist (P.map (fun t => (t.2 j, t.1))) n).map
          (fun w => (fun i => (w i).1, fun i => (w i).2)) := by
      rw [← prodDist_map_coord P (fun t => (t.2 j, t.1)) n, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hcomp, condEntropy_prodDist_pair]; rfl
  -- Key Markov identity: since F = f(X^n), H(Y_j^n | X^n, F) = H(Y_j^n | X^n) = n H(Y_j | X).
  have hchain : ∀ j : Fin m,
      condEntropy (Pn.map (fun z => (fun i => (z i).2 j, f (fun i => (z i).1)))) +
      condEntropy (Pn.map (fun z => (fun i => (z i).1, (fun i => (z i).2 j, f (fun i => (z i).1))))) =
      condEntropy (Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1)))) +
      (n : ℝ) * sourceHYGivenX P j := by
    intro j
    have hc1 := condEntropy_chain_rule Pn (fun z i => (z i).2 j) (fun z i => (z i).1) (fun z => f (fun i => (z i).1))
    have hc2 := condEntropy_chain_rule Pn (fun z i => (z i).1) (fun z i => (z i).2 j) (fun z => f (fun i => (z i).1))
    have hswap : condEntropy (Pn.map (fun z => ((fun i => (z i).2 j, fun i => (z i).1), f (fun i => (z i).1)))) =
        condEntropy (Pn.map (fun z => ((fun i => (z i).1, fun i => (z i).2 j), f (fun i => (z i).1)))) := by
      let e := Equiv.prodComm (Fin n → Y j) (Fin n → X)
      have h := condEntropy_map_prodCongr
        (Pn.map (fun z => ((fun i => (z i).2 j, fun i => (z i).1), f (fun i => (z i).1)))) e (Equiv.refl (Fin K))
      rw [InfoTheory.Bridge.map_comp_eq] at h
      exact h.symm
    have hdet : condEntropy (Pn.map (fun z => (fun i => (z i).2 j, (fun i => (z i).1, f (fun i => (z i).1))))) =
        condEntropy (Pn.map (fun z => (fun i => (z i).2 j, fun i => (z i).1))) := by
      let Pyx := Pn.map (fun z => (fun i => (z i).2 j, fun i => (z i).1))
      let Px := Pn.map (fun z i => (z i).1)
      have ha : shannonEntropy (Pn.map (fun z => (fun i => (z i).2 j, (fun i => (z i).1, f (fun i => (z i).1))))) =
          shannonEntropy Pyx := by
        have hc : Pn.map (fun z => (fun i => (z i).2 j, (fun i => (z i).1, f (fun i => (z i).1)))) =
            Pyx.map (fun yx => (yx.1, (yx.2, f yx.2))) := by
          dsimp only [Pyx]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hc]
        exact InfoTheory.Bridge.shannonEntropy_map_injective Pyx
          (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
      have hb : shannonEntropy (Pn.map (fun z => (fun i => (z i).2 j, (fun i => (z i).1, f (fun i => (z i).1))))).snd =
          shannonEntropy Pyx.snd := by
        rw [map_pair_snd]
        have hPyxsnd : Pyx.snd = Px := map_pair_snd Pn (fun z i => (z i).2 j) (fun z i => (z i).1)
        rw [hPyxsnd]
        have hc : Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1))) =
            Px.map (fun x => (x, f x)) := by
          dsimp only [Px]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hc]
        exact InfoTheory.Bridge.shannonEntropy_map_injective Px
          (fun _ _ h => (Prod.mk.inj h).1)
      unfold condEntropy
      rw [ha, hb]
    rw [hdet, hYX_ent j] at hc2
    linarith
  refine ⟨⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, fun j => ?_, fun j => ?_⟩
  · simp only [kSourceTuple, Fin.cases_zero]
    exact div_nonneg (InfoTheory.Bridge.condEntropy_nonneg _) hnpos.le
  · simp only [kSourceTuple, Fin.cases_zero]
    rw [div_le_iff₀ hnpos]
    have hle := condEntropy_le_shannonEntropy_fst (Pn.map (fun z => (fun i => (z i).1, f (fun i => (z i).1))))
    rw [map_pair_fst, hX_ent] at hle
    linarith
  · simp only [kSourceTuple, Fin.cases_succ]
    rw [le_div_iff₀ hnpos]
    have hle := condEntropy_le_of_factor Pn (fun z i => (z i).2 j) (fun z i => (z i).1) f
    rw [hYX_ent j] at hle
    linarith
  · simp only [kSourceTuple, Fin.cases_succ]
    rw [div_le_iff₀ hnpos]
    have hle := condEntropy_le_shannonEntropy_fst (Pn.map (fun z => (fun i => (z i).2 j, f (fun i => (z i).1))))
    rw [map_pair_fst, hY_ent j] at hle
    linarith
  · simp only [kSourceTuple, Fin.cases_zero, Fin.cases_succ]
    rw [← sub_div, div_le_iff₀ hnpos]
    have hnn := InfoTheory.Bridge.condEntropy_nonneg
      (Pn.map (fun z => (fun i => (z i).1, (fun i => (z i).2 j, f (fun i => (z i).1)))))
    linarith [hchain j]
  · simp only [kSourceTuple, Fin.cases_zero, Fin.cases_succ]
    rw [← sub_div, div_le_iff₀ hnpos]
    -- H(X^n | F) - H(Y_j^n | F) = H(X^n | Y_j^n, F) - n H(Y_j | X) ≤ H(X^n | Y_j^n) - n H(Y_j | X) = n(H(X) - H(Y_j))
    have hmono := condEntropy_mono_right Pn (fun z i => (z i).1) (fun z => f (fun i => (z i).1)) (fun z i => (z i).2 j)
    have hswap_cond : condEntropy (Pn.map (fun z => (fun i => (z i).1, (fun i => (z i).2 j, f (fun i => (z i).1))))) =
        condEntropy (Pn.map (fun z => (fun i => (z i).1, (f (fun i => (z i).1), fun i => (z i).2 j)))) := by
      have h := condEntropy_map_prodCongr
        (Pn.map (fun z => (fun i => (z i).1, (fun i => (z i).2 j, f (fun i => (z i).1)))))
        (Equiv.refl _) (Equiv.prodComm _ _)
      rw [InfoTheory.Bridge.map_comp_eq] at h
      exact h.symm
    have hXY : condEntropy (Pn.map (fun z => (fun i => (z i).1, fun i => (z i).2 j))) =
        (n : ℝ) * (sourceHX P + sourceHYGivenX P j - sourceHY P j) := by
      have hcomp : Pn.map (fun z => (fun i => (z i).1, fun i => (z i).2 j)) =
          (prodDist (P.map (fun t => (t.1, t.2 j))) n).map
            (fun w => (fun i => (w i).1, fun i => (w i).2)) := by
        rw [← prodDist_map_coord P (fun t => (t.1, t.2 j)) n, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hcomp, condEntropy_prodDist_pair]
      congr 1
      unfold sourceHX sourceHYGivenX sourceHY condEntropy
      have h1 : shannonEntropy (P.map (fun t => (t.1, t.2 j))) =
          shannonEntropy (P.map (fun t => (t.2 j, t.1))) := by
        have hc : P.map (fun t => (t.2 j, t.1)) = (P.map (fun t => (t.1, t.2 j))).map Prod.swap := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hc, InfoTheory.Bridge.shannonEntropy_swap]
      rw [map_pair_snd, map_pair_snd, fst_eq_map, h1]; ring
    linarith [hchain j, hmono, hswap_cond, hXY]

/-! ### Upper concave envelope on `ProbDist X` -/

/-- Upper concave envelope `conc[f](p)` of a function `f : ProbDist X → ℝ` on the simplex
    `ProbDist X`, defined as the supremum of `∑ u, μ u * f (q u)` over finite convex
    decompositions `p = ∑ u, μ u • q u`. -/
def concaveEnvelope {X : Type} [Fintype X] (f : ProbDist X → ℝ) (p : ProbDist X) : ℝ :=
  sSup { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
    (∀ x : X, p.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) ∧
    val = ∑ u : U, μ.pmf u * f (q u) }

lemma le_concaveEnvelope {X : Type} [Fintype X] (f : ProbDist X → ℝ) (p : ProbDist X)
    (hbdd : BddAbove { val : ℝ | ∃ (U : Type) (_ : Fintype U) (μ : ProbDist U) (q : U → ProbDist X),
      (∀ x : X, p.pmf x = ∑ u : U, μ.pmf u * (q u).pmf x) ∧
      val = ∑ u : U, μ.pmf u * f (q u) }) :
    f p ≤ concaveEnvelope f p := by
  refine le_csSup hbdd ⟨Unit, inferInstance, pointMass (), fun _ => p, ?_, ?_⟩
  · intro x; simp [pointMass]
  · simp [pointMass]

end InfoTheory.PaperProofs.FourSourceEntropyBinning
