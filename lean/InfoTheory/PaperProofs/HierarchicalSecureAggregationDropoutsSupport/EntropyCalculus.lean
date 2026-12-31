import InfoTheory.Bridge.CoverThomas
import InfoTheory.Bridge.ContinuityAndShearer

/-!
# Discrete Shannon Entropy Calculus for Random Variables on a Finite Space

Provides clean, reusable Shannon entropy, conditional entropy, mutual information,
conditional mutual information, multi-information data processing, conditional Han's
inequality, and finite-field linear-combination independence lemmas on a common finite
probability space `(Ω, P : ProbDist Ω)`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

section BasicRV

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Shannon entropy `H(f)` in bits of a random variable `f : Ω → α` under `P : ProbDist Ω`. -/
noncomputable def rvH (P : ProbDist Ω) (f : Ω → α) : ℝ :=
  shannonEntropy (P.map f)

/-- Conditional Shannon entropy `H(f | g) = H(f, g) - H(g)` in bits. -/
noncomputable def rvHc (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  rvH P (fun ω => (f ω, g ω)) - rvH P g

/-- Mutual information `I(f; g) = H(f) + H(g) - H(f, g)` in bits. -/
noncomputable def rvI (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  rvH P f + rvH P g - rvH P (fun ω => (f ω, g ω))

/-- Conditional mutual information `I(f; g | h)` in bits. -/
noncomputable def rvIc (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) : ℝ :=
  rvH P (fun ω => (f ω, h ω)) + rvH P (fun ω => (g ω, h ω)) -
    rvH P (fun ω => (f ω, g ω, h ω)) - rvH P h

/-- Base-`q` entropy `H_q(f) = H(f) / log₂ q`. -/
noncomputable def Hq (q : ℝ) (P : ProbDist Ω) (f : Ω → α) : ℝ :=
  rvH P f / log2 q

/-- Base-`q` conditional entropy `H_q(f | g) = H(f | g) / log₂ q`. -/
noncomputable def Hqc (q : ℝ) (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  rvHc P f g / log2 q

/-- Base-`q` conditional mutual information `I_q(f; g | h) = I(f; g | h) / log₂ q`. -/
noncomputable def Iqc (q : ℝ) (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) : ℝ :=
  rvIc P f g h / log2 q

private lemma probDist_ext {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; congr; funext a; exact h a

lemma probDist_map_fst (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    (P.map (fun ω => (f ω, g ω))).fst = P.map f := by
  classical
  apply probDist_ext; intro a
  simp only [ProbDist.fst, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hfa : f ω = a
  · subst hfa; simp
  · simp [hfa]

lemma probDist_map_snd (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    (P.map (fun ω => (f ω, g ω))).snd = P.map g := by
  classical
  apply probDist_ext; intro b
  simp only [ProbDist.snd, ProbDist.map]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hgb : g ω = b
  · subst hgb; simp
  · simp [hgb]

lemma rvHc_eq_condEntropy (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    rvHc P f g = condEntropy (P.map (fun ω => (f ω, g ω))) := by
  unfold rvHc rvH condEntropy
  rw [probDist_map_snd]

lemma rvIc_eq_condMutualInfo (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    rvIc P f g h = condMutualInfo (P.map (fun ω => (f ω, g ω, h ω))) := by
  unfold rvIc rvH condMutualInfo
  simp only [map_comp_eq]
  rfl

lemma rvH_nonneg (P : ProbDist Ω) (f : Ω → α) : 0 ≤ rvH P f := by
  unfold rvH shannonEntropy
  refine Finset.sum_nonneg fun a _ => negPLogP_nonneg ?_
  have hle : (P.map f).pmf a ≤ ∑ x : α, (P.map f).pmf x :=
    Finset.single_le_sum (fun x _ => (P.map f).nonneg x) (Finset.mem_univ a)
  linarith [(P.map f).sum_one]

lemma rvH_comp_le (P : ProbDist Ω) (f : Ω → α) (φ : α → β) :
    rvH P (fun ω => φ (f ω)) ≤ rvH P f := by
  unfold rvH
  change shannonEntropy (P.map (φ ∘ f)) ≤ shannonEntropy (P.map f)
  rw [← map_comp_eq]
  exact shannonEntropy_map_le φ (P.map f)

lemma rvH_equiv (P : ProbDist Ω) (f : Ω → α) (e : α ≃ β) :
    rvH P (fun ω => e (f ω)) = rvH P f := by
  unfold rvH
  change shannonEntropy (P.map (e ∘ f)) = shannonEntropy (P.map f)
  rw [← map_comp_eq]
  exact shannonEntropy_map_equiv e (P.map f)

lemma rvH_congr {P : ProbDist Ω} {f g : Ω → α} (h : ∀ ω, f ω = g ω) :
    rvH P f = rvH P g := by
  have : f = g := funext h
  rw [this]

lemma rvH_pair_comm (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    rvH P (fun ω => (f ω, g ω)) = rvH P (fun ω => (g ω, f ω)) :=
  rvH_equiv P (fun ω => (g ω, f ω)) (Equiv.prodComm β α)

lemma rvH_pair_assoc (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    rvH P (fun ω => ((f ω, g ω), h ω)) = rvH P (fun ω => (f ω, (g ω, h ω))) :=
  rvH_equiv P (fun ω => (f ω, (g ω, h ω))) (Equiv.prodAssoc α β γ).symm

lemma rvH_pair_det_right (P : ProbDist Ω) (f : Ω → α) (φ : α → β) :
    rvH P (fun ω => (f ω, φ (f ω))) = rvH P f := by
  apply le_antisymm
  · exact rvH_comp_le P f (fun a => (a, φ a))
  · exact rvH_comp_le P (fun ω => (f ω, φ (f ω))) Prod.fst

lemma rvH_pair_det_left (P : ProbDist Ω) (f : Ω → α) (φ : α → β) :
    rvH P (fun ω => (φ (f ω), f ω)) = rvH P f := by
  rw [rvH_pair_comm, rvH_pair_det_right]

lemma rvH_le_log2_card [Nonempty α] (P : ProbDist Ω) (f : Ω → α) :
    rvH P f ≤ log2 (Fintype.card α) := by
  have h1 := condEntropy_le_log2_card (P.map (fun ω => (f ω, ())))
  have h2 : shannonEntropy (P.map (fun _ : Ω => ())) = 0 := by
    have hpmf : (P.map (fun _ : Ω => ())).pmf () = 1 := by
      simp [ProbDist.map, P.sum_one]
    simp [shannonEntropy, hpmf, negPLogP, log2]
  unfold condEntropy at h1
  rw [probDist_map_snd, h2, sub_zero] at h1
  have h3 : rvH P (fun ω => (f ω, ())) = rvH P f :=
    rvH_equiv P f (Equiv.prodPUnit α).symm
  unfold rvH at h3 ⊢
  linarith

lemma rvH_const (P : ProbDist Ω) (c : α) : rvH P (fun _ => c) = 0 := by
  classical
  unfold rvH shannonEntropy
  have hpmf : ∀ a : α, (P.map (fun _ : Ω => c)).pmf a = if c = a then 1 else 0 := by
    intro a
    simp only [ProbDist.map]
    by_cases h : c = a
    · subst h; simp [P.sum_one]
    · simp [h]
  simp_rw [hpmf]
  rw [Finset.sum_eq_single c]
  · simp [negPLogP, log2]
  · intro b _ hbc; simp [Ne.symm hbc, negPLogP]
  · intro h; exact absurd (Finset.mem_univ c) h

lemma rvH_uniform [Nonempty α] :
    rvH (ProbDist.uniform : ProbDist α) id = log2 (Fintype.card α) := by
  have hmap : (ProbDist.uniform : ProbDist α).map id = ProbDist.uniform := by
    classical
    apply probDist_ext; intro a
    simp [ProbDist.map]
  unfold rvH
  rw [hmap]
  unfold shannonEntropy ProbDist.uniform
  have hcard_pos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hinv_pos : (0 : ℝ) < 1 / (Fintype.card α : ℝ) := by positivity
  simp only [negPLogP, not_le.mpr hinv_pos, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  rw [log2_div_pos zero_lt_one hcard_pos]
  have hlog1 : log2 1 = 0 := by simp [log2]
  rw [hlog1, zero_sub]
  field_simp [ne_of_gt hcard_pos]

lemma rvHc_nonneg (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : 0 ≤ rvHc P f g := by
  rw [rvHc_eq_condEntropy]
  exact condEntropy_nonneg _

lemma rvHc_le_log2_card [Nonempty α] (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    rvHc P f g ≤ log2 (Fintype.card α) := by
  rw [rvHc_eq_condEntropy]
  exact condEntropy_le_log2_card _

lemma rvIc_nonneg (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    0 ≤ rvIc P f g h := by
  rw [rvIc_eq_condMutualInfo]
  exact condMutualInfo_nonneg _

lemma rvIc_eq_sub (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    rvIc P f g h = rvHc P f h - rvHc P f (fun ω => (g ω, h ω)) := by
  unfold rvIc rvHc
  linarith

lemma rvIc_symm (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    rvIc P f g h = rvIc P g f h := by
  unfold rvIc
  have hswap : rvH P (fun ω => (f ω, g ω, h ω)) = rvH P (fun ω => (g ω, f ω, h ω)) := by
    let e : α × β × γ ≃ β × α × γ :=
      { toFun := fun t => (t.2.1, t.1, t.2.2)
        invFun := fun t => (t.2.1, t.1, t.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (rvH_equiv P (fun ω => (f ω, g ω, h ω)) e).symm
  linarith

lemma rvIc_eq_sub_right (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    rvIc P f g h = rvHc P g h - rvHc P g (fun ω => (f ω, h ω)) := by
  rw [rvIc_symm, rvIc_eq_sub]

lemma rvHc_conditioning_reduces (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    rvHc P f (fun ω => (g ω, h ω)) ≤ rvHc P f h := by
  have hnn := rvIc_nonneg P f g h
  rw [rvIc_eq_sub] at hnn
  linarith

lemma rvHc_le_rvH (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    rvHc P f g ≤ rvH P f := by
  have h1 := rvHc_conditioning_reduces P f g (fun _ => ())
  have h2 : rvHc P f (fun _ => ()) = rvH P f := by
    unfold rvHc
    rw [rvH_const, sub_zero]
    exact rvH_equiv P f (Equiv.prodPUnit α).symm
  have h3 : rvHc P f (fun ω => (g ω, ())) = rvHc P f g := by
    unfold rvHc
    have ha : rvH P (fun ω => (f ω, (g ω, ()))) = rvH P (fun ω => (f ω, g ω)) :=
      rvH_equiv P (fun ω => (f ω, g ω))
        ((Equiv.refl α).prodCongr (Equiv.prodPUnit β).symm)
    have hb : rvH P (fun ω => (g ω, ())) = rvH P g :=
      rvH_equiv P g (Equiv.prodPUnit β).symm
    linarith
  linarith

lemma rvHc_chain_rule (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    rvHc P (fun ω => (f ω, g ω)) h = rvHc P f h + rvHc P g (fun ω => (f ω, h ω)) := by
  unfold rvHc
  have ha : rvH P (fun ω => ((f ω, g ω), h ω)) = rvH P (fun ω => (g ω, (f ω, h ω))) := by
    let e : (α × β) × γ ≃ β × α × γ :=
      { toFun := fun t => (t.1.2, t.1.1, t.2)
        invFun := fun t => ((t.2.1, t.1), t.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (rvH_equiv P (fun ω => ((f ω, g ω), h ω)) e).symm
  linarith

lemma rvHc_subadd (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    rvHc P (fun ω => (f ω, g ω)) h ≤ rvHc P f h + rvHc P g h := by
  rw [rvHc_chain_rule]
  linarith [rvHc_conditioning_reduces P g f h]

lemma rvHc_eq_zero_of_det (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (φ : β → α)
    (hdet : ∀ ω, f ω = φ (g ω)) :
    rvHc P f g = 0 := by
  unfold rvHc
  have heq : rvH P (fun ω => (f ω, g ω)) = rvH P g := by
    rw [rvH_congr (f := fun ω => (f ω, g ω)) (g := fun ω => (φ (g ω), g ω))
      (fun ω => Prod.ext (hdet ω) rfl)]
    exact rvH_pair_det_left P g φ
  linarith

lemma rvHc_comp_le (P : ProbDist Ω) (f : Ω → α) (φ : α → δ) (g : Ω → β) :
    rvHc P (fun ω => φ (f ω)) g ≤ rvHc P f g := by
  unfold rvHc
  have h1 : rvH P (fun ω => (φ (f ω), g ω)) ≤ rvH P (fun ω => (f ω, g ω)) :=
    rvH_comp_le P (fun ω => (f ω, g ω)) (fun t => (φ t.1, t.2))
  linarith

lemma rvHc_cond_comp_le (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (φ : β → δ) :
    rvHc P f g ≤ rvHc P f (fun ω => φ (g ω)) := by
  have h1 : rvHc P f (fun ω => (g ω, φ (g ω))) ≤ rvHc P f (fun ω => φ (g ω)) :=
    rvHc_conditioning_reduces P f g (fun ω => φ (g ω))
  have h2 : rvHc P f (fun ω => (g ω, φ (g ω))) = rvHc P f g := by
    unfold rvHc
    have ha : rvH P (fun ω => (f ω, (g ω, φ (g ω)))) = rvH P (fun ω => (f ω, g ω)) := by
      apply le_antisymm
      · exact rvH_comp_le P (fun ω => (f ω, g ω)) (fun t => (t.1, (t.2, φ t.2)))
      · exact rvH_comp_le P (fun ω => (f ω, (g ω, φ (g ω)))) (fun t => (t.1, t.2.1))
    rw [ha, rvH_pair_det_right]
  linarith

lemma rvHc_cond_equiv (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (e : β ≃ δ) :
    rvHc P f (fun ω => e (g ω)) = rvHc P f g := by
  apply le_antisymm
  · have h := rvHc_cond_comp_le P f (fun ω => e (g ω)) e.symm
    simpa using h
  · exact rvHc_cond_comp_le P f g e

lemma rvHc_equiv_left (P : ProbDist Ω) (f : Ω → α) (e : α ≃ δ) (g : Ω → β) :
    rvHc P (fun ω => e (f ω)) g = rvHc P f g := by
  apply le_antisymm
  · exact rvHc_comp_le P f e g
  · have h := rvHc_comp_le P (fun ω => e (f ω)) e.symm g
    simpa using h

lemma rvHc_det_drop (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) (φ : γ → β)
    (hdet : ∀ ω, g ω = φ (h ω)) :
    rvHc P f (fun ω => (g ω, h ω)) = rvHc P f h := by
  apply le_antisymm
  · exact rvHc_conditioning_reduces P f g h
  · have h1 := rvHc_cond_comp_le P f h (fun c => (φ c, c))
    simpa [← hdet] using h1

lemma rvHc_zero_drop_cond (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (hg : rvHc P g h = 0) :
    rvHc P f (fun ω => (g ω, h ω)) = rvHc P f h := by
  have h1 : rvHc P (fun ω => (f ω, g ω)) h = rvHc P f h + rvHc P g (fun ω => (f ω, h ω)) :=
    rvHc_chain_rule P f g h
  have h2 : rvHc P (fun ω => (g ω, f ω)) h = rvHc P g h + rvHc P f (fun ω => (g ω, h ω)) :=
    rvHc_chain_rule P g f h
  have h3 : rvHc P (fun ω => (f ω, g ω)) h = rvHc P (fun ω => (g ω, f ω)) h :=
    (rvHc_equiv_left P (fun ω => (f ω, g ω)) (Equiv.prodComm α β) h).symm
  have h4 : 0 ≤ rvHc P g (fun ω => (f ω, h ω)) := rvHc_nonneg P g _
  have h5 : rvHc P g (fun ω => (f ω, h ω)) ≤ rvHc P g h := rvHc_conditioning_reduces P g f h
  linarith

lemma rvHc_zero_drop_left (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (hf : rvHc P f h = 0) :
    rvHc P (fun ω => (f ω, g ω)) h = rvHc P g h := by
  rw [rvHc_chain_rule, hf, zero_add, rvHc_zero_drop_cond P g f h hf]

lemma rvHc_zero_of_trans (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (h1 : rvHc P f (fun ω => (g ω, h ω)) = 0) (h2 : rvHc P g h = 0) :
    rvHc P f h = 0 := by
  have hle : rvHc P f h ≤ rvHc P (fun ω => (f ω, g ω)) h := by
    have := rvHc_comp_le P (fun ω => (f ω, g ω)) Prod.fst h
    exact this
  have hcr : rvHc P (fun ω => (g ω, f ω)) h = rvHc P g h + rvHc P f (fun ω => (g ω, h ω)) :=
    rvHc_chain_rule P g f h
  have hsw : rvHc P (fun ω => (f ω, g ω)) h = rvHc P (fun ω => (g ω, f ω)) h :=
    (rvHc_equiv_left P (fun ω => (f ω, g ω)) (Equiv.prodComm α β) h).symm
  linarith [rvHc_nonneg P f h]

lemma rvIc_chain_rule (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (k : Ω → δ) (h : Ω → γ) :
    rvIc P f (fun ω => (g ω, k ω)) h = rvIc P f g h + rvIc P f k (fun ω => (g ω, h ω)) := by
  rw [rvIc_eq_sub, rvIc_eq_sub, rvIc_eq_sub]
  have heq : rvHc P f (fun ω => ((g ω, k ω), h ω)) = rvHc P f (fun ω => (k ω, (g ω, h ω))) := by
    let e : (β × δ) × γ ≃ δ × β × γ :=
      { toFun := fun t => (t.1.2, t.1.1, t.2)
        invFun := fun t => ((t.2.1, t.1), t.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (rvHc_cond_equiv P f (fun ω => ((g ω, k ω), h ω)) e).symm
  linarith

lemma rvIc_data_proc_right (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (φ : β → δ) (h : Ω → γ) :
    rvIc P f (fun ω => φ (g ω)) h ≤ rvIc P f g h := by
  rw [rvIc_eq_sub, rvIc_eq_sub]
  have h1 : rvHc P f (fun ω => (g ω, h ω)) ≤ rvHc P f (fun ω => (φ (g ω), h ω)) :=
    rvHc_cond_comp_le P f (fun ω => (g ω, h ω)) (fun t => (φ t.1, t.2))
  linarith

lemma rvIc_data_proc_left (P : ProbDist Ω) (f : Ω → α) (φ : α → δ) (g : Ω → β) (h : Ω → γ) :
    rvIc P (fun ω => φ (f ω)) g h ≤ rvIc P f g h := by
  rw [rvIc_symm, rvIc_symm P f g h]
  exact rvIc_data_proc_right P g f φ h

lemma rvHc_eq_of_rvIc_zero (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ)
    (h0 : rvIc P f g h = 0) :
    rvHc P f (fun ω => (g ω, h ω)) = rvHc P f h := by
  rw [rvIc_eq_sub] at h0
  linarith

lemma rvIc_zero_of_comp_right (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (φ : β → δ) (h : Ω → γ)
    (h0 : rvIc P f g h = 0) :
    rvIc P f (fun ω => φ (g ω)) h = 0 := by
  linarith [rvIc_data_proc_right P f g φ h, rvIc_nonneg P f (fun ω => φ (g ω)) h]

lemma rvIc_zero_of_comp_left (P : ProbDist Ω) (f : Ω → α) (φ : α → δ) (g : Ω → β) (h : Ω → γ)
    (h0 : rvIc P f g h = 0) :
    rvIc P (fun ω => φ (f ω)) g h = 0 := by
  linarith [rvIc_data_proc_left P f φ g h, rvIc_nonneg P (fun ω => φ (f ω)) g h]

end BasicRV

section IndexedRV

variable {Ω γ : Type*} [Fintype Ω] [Fintype γ]

/-- Restriction of an indexed family of random variables to a `Finset`. -/
def restrictRV {ι : Type*} {α : ι → Type*} (X : ∀ i, Ω → α i) (S : Finset ι) :
    Ω → (∀ i : S, α i.1) :=
  fun ω i => X i.1 ω

lemma rvHc_restrict_mono {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProbDist Ω) (X : ∀ i, Ω → α i) {S T : Finset ι} (hST : S ⊆ T) (C : Ω → γ) :
    rvHc P (restrictRV X S) C ≤ rvHc P (restrictRV X T) C := by
  let φ : (∀ i : T, α i.1) → (∀ i : S, α i.1) := fun f i => f ⟨i.1, hST i.2⟩
  exact rvHc_comp_le P (restrictRV X T) φ C

lemma rvHc_restrict_empty {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProbDist Ω) (X : ∀ i, Ω → α i) (C : Ω → γ) :
    rvHc P (restrictRV X ∅) C = 0 := by
  let φ : γ → (∀ i : (∅ : Finset ι), α i.1) := fun _ i => absurd i.2 (Finset.notMem_empty _)
  have hdet : ∀ ω, restrictRV X ∅ ω = φ (C ω) := by
    intro ω; funext i; exact absurd i.2 (Finset.notMem_empty _)
  exact rvHc_eq_zero_of_det P (restrictRV X ∅) C φ hdet

lemma rvHc_restrict_insert {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProbDist Ω) (X : ∀ i, Ω → α i) (a : ι) (S : Finset ι) (ha : a ∉ S) (C : Ω → γ) :
    rvHc P (restrictRV X (insert a S)) C =
      rvHc P (fun ω => (X a ω, restrictRV X S ω)) C := by
  let e : (∀ i : (insert a S : Finset ι), α i.1) ≃ α a × (∀ i : S, α i.1) :=
    { toFun := fun f => (f ⟨a, Finset.mem_insert_self a S⟩,
        fun i => f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
      invFun := fun p i =>
        if h : i.1 = a then cast (congrArg α h.symm) p.1
        else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
      left_inv := fun f => by
        funext ⟨x, hx⟩
        by_cases hxa : x = a
        · subst hxa; simp
        · simp [hxa]
      right_inv := fun ⟨v, g⟩ => by
        refine Prod.ext (by simp) ?_
        funext ⟨x, hx⟩
        have hxa : x ≠ a := fun h => ha (h ▸ hx)
        simp [hxa] }
  exact (rvHc_equiv_left P (restrictRV X (insert a S)) e C).symm

lemma rvHc_restrict_subadd {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProbDist Ω) (X : ∀ i, Ω → α i) (S : Finset ι) (C : Ω → γ) :
    rvHc P (restrictRV X S) C ≤ ∑ i ∈ S, rvHc P (X i) C := by
  induction S using Finset.induction_on with
  | empty => simp [rvHc_restrict_empty]
  | insert a S ha ih =>
    rw [rvHc_restrict_insert P X a S ha C, Finset.sum_insert ha]
    linarith [rvHc_subadd P (X a) (restrictRV X S) C]

lemma rvHc_restrict_submod {ι : Type*} [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (P : ProbDist Ω) (X : ∀ i, Ω → α i) (A B : Finset ι) (C : Ω → γ) :
    rvHc P (restrictRV X (A ∪ B)) C + rvHc P (restrictRV X (A ∩ B)) C ≤
      rvHc P (restrictRV X A) C + rvHc P (restrictRV X B) C := by
  have hmi : 0 ≤ rvIc P (restrictRV X A) (restrictRV X B)
      (fun ω => (restrictRV X (A ∩ B) ω, C ω)) := rvIc_nonneg P _ _ _
  have hAC : rvH P (fun ω => (restrictRV X A ω, (restrictRV X (A ∩ B) ω, C ω))) =
      rvH P (fun ω => (restrictRV X A ω, C ω)) := by
    let φ₁ : (∀ i : A, α i.1) × γ → (∀ i : A, α i.1) × (∀ i : (A ∩ B : Finset ι), α i.1) × γ :=
      fun t => (t.1, (fun i => t.1 ⟨i.1, (Finset.mem_inter.mp i.2).1⟩, t.2))
    let φ₂ : (∀ i : A, α i.1) × (∀ i : (A ∩ B : Finset ι), α i.1) × γ → (∀ i : A, α i.1) × γ :=
      fun t => (t.1, t.2.2)
    apply le_antisymm
    · exact rvH_comp_le P (fun ω => (restrictRV X A ω, C ω)) φ₁
    · exact rvH_comp_le P (fun ω => (restrictRV X A ω, (restrictRV X (A ∩ B) ω, C ω))) φ₂
  have hBC : rvH P (fun ω => (restrictRV X B ω, (restrictRV X (A ∩ B) ω, C ω))) =
      rvH P (fun ω => (restrictRV X B ω, C ω)) := by
    let φ₁ : (∀ i : B, α i.1) × γ → (∀ i : B, α i.1) × (∀ i : (A ∩ B : Finset ι), α i.1) × γ :=
      fun t => (t.1, (fun i => t.1 ⟨i.1, (Finset.mem_inter.mp i.2).2⟩, t.2))
    let φ₂ : (∀ i : B, α i.1) × (∀ i : (A ∩ B : Finset ι), α i.1) × γ → (∀ i : B, α i.1) × γ :=
      fun t => (t.1, t.2.2)
    apply le_antisymm
    · exact rvH_comp_le P (fun ω => (restrictRV X B ω, C ω)) φ₁
    · exact rvH_comp_le P (fun ω => (restrictRV X B ω, (restrictRV X (A ∩ B) ω, C ω))) φ₂
  have hABC : rvH P (fun ω => (restrictRV X A ω, restrictRV X B ω,
      (restrictRV X (A ∩ B) ω, C ω))) = rvH P (fun ω => (restrictRV X (A ∪ B) ω, C ω)) := by
    let φ₁ : (∀ i : (A ∪ B : Finset ι), α i.1) × γ →
        (∀ i : A, α i.1) × (∀ i : B, α i.1) × (∀ i : (A ∩ B : Finset ι), α i.1) × γ :=
      fun t => (fun i => t.1 ⟨i.1, Finset.mem_union_left B i.2⟩,
        fun i => t.1 ⟨i.1, Finset.mem_union_right A i.2⟩,
        (fun i => t.1 ⟨i.1, Finset.mem_union_left B (Finset.mem_inter.mp i.2).1⟩, t.2))
    let φ₂ : (∀ i : A, α i.1) × (∀ i : B, α i.1) × (∀ i : (A ∩ B : Finset ι), α i.1) × γ →
        (∀ i : (A ∪ B : Finset ι), α i.1) × γ :=
      fun t => (fun i => if h : i.1 ∈ A then t.1 ⟨i.1, h⟩
        else t.2.1 ⟨i.1, (Finset.mem_union.mp i.2).resolve_left h⟩, t.2.2.2)
    apply le_antisymm
    · exact rvH_comp_le P (fun ω => (restrictRV X (A ∪ B) ω, C ω)) φ₁
    · have hcongr : ∀ ω, (restrictRV X (A ∪ B) ω, C ω) =
          φ₂ (restrictRV X A ω, restrictRV X B ω, (restrictRV X (A ∩ B) ω, C ω)) := by
        intro ω; ext i
        · simp only [φ₂, restrictRV]; split_ifs <;> rfl
        · rfl
      rw [rvH_congr hcongr]
      exact rvH_comp_le P (fun ω => (restrictRV X A ω, restrictRV X B ω,
        (restrictRV X (A ∩ B) ω, C ω))) φ₂
  unfold rvIc at hmi
  unfold rvHc
  linarith

/-- Conditional polymatroid property for `S ↦ H(X_S | C)`. -/
theorem rvHc_isPolymatroid {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (P : ProbDist Ω) (X : ∀ i : Fin n, Ω → α i) (C : Ω → γ) :
    IsPolymatroid n (fun S => rvHc P (restrictRV X S) C) :=
  ⟨rvHc_restrict_empty P X C,
   fun A B hAB => rvHc_restrict_mono P X hAB C,
   fun A B => rvHc_restrict_submod P X A B C⟩

/-- **Conditional Han's Inequality**: For any `1 ≤ r ≤ n`,
    `(r / n) * H(X_1, ..., X_n | C) ≤ (1 / C(n, r)) * ∑_{|R| = r} H(X_R | C)`. -/
theorem cond_han_inequality {n r : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (hr1 : 1 ≤ r) (hrn : r ≤ n) (P : ProbDist Ω) (X : ∀ i : Fin n, Ω → α i) (C : Ω → γ) :
    ((r : ℝ) / (n : ℝ)) * rvHc P (restrictRV X Finset.univ) C ≤
      (1 / (Nat.choose n r : ℝ)) *
        ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard r, rvHc P (restrictRV X R) C := by
  let fam := (Finset.univ : Finset (Fin n)).powersetCard r
  have hpoly := rvHc_isPolymatroid P X C
  have hsh := polymatroid_shearer hpoly (fun S : fam => S.1) (Nat.choose (n - 1) (r - 1)) fun j => by
    have hbij : (Finset.univ.filter (fun S : fam => j ∈ S.1)).card =
        ((Finset.univ.erase j : Finset (Fin n)).powersetCard (r - 1)).card := by
      refine Finset.card_bij (fun S _ => S.1.erase j) ?_ ?_ ?_
      · intro S hS
        have hmem := Finset.mem_filter.mp hS
        have hcard := (Finset.mem_powersetCard.mp S.2).2
        rw [Finset.mem_powersetCard]
        exact ⟨Finset.erase_subset_erase j (Finset.subset_univ _),
          by rw [Finset.card_erase_of_mem hmem.2, hcard]⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have hj1 := (Finset.mem_filter.mp hS₁).2
        have hj2 := (Finset.mem_filter.mp hS₂).2
        apply Subtype.ext
        rw [← Finset.insert_erase hj1, ← Finset.insert_erase hj2, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        have hjT : j ∉ T := fun h => (Finset.mem_erase.mp (hT.1 h)).1 rfl
        have hcard : (insert j T).card = r := by
          rw [Finset.card_insert_of_notMem hjT, hT.2]; omega
        refine ⟨⟨insert j T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j T⟩,
          Finset.erase_insert hjT⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ j),
      Finset.card_univ, Fintype.card_fin]
  have hsum : (∑ S : fam, rvHc P (restrictRV X S.1) C) =
      ∑ S ∈ fam, rvHc P (restrictRV X S) C :=
    Finset.sum_coe_sort fam (fun S => rvHc P (restrictRV X S) C)
  rw [hsum] at hsh
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hch_pos : (0 : ℝ) < (Nat.choose n r : ℝ) := by exact_mod_cast Nat.choose_pos hrn
  have hident_nat : r * Nat.choose n r = n * Nat.choose (n - 1) (r - 1) := by
    obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simpa [Nat.succ_sub_one, mul_comm] using (Nat.add_one_mul_choose_eq n' r').symm
  have hident : (r : ℝ) * (Nat.choose n r : ℝ) = (n : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ) := by
    exact_mod_cast hident_nat
  rw [div_mul_eq_mul_div, one_div_mul_eq_div, div_le_div_iff₀ hn_pos hch_pos]
  have hmul : (n : ℝ) * ((Nat.choose (n - 1) (r - 1) : ℝ) * rvHc P (restrictRV X Finset.univ) C) ≤
      (n : ℝ) * ∑ S ∈ fam, rvHc P (restrictRV X S) C :=
    mul_le_mul_of_nonneg_left hsh (le_of_lt hn_pos)
  have hlhs : (r : ℝ) * rvHc P (restrictRV X Finset.univ) C * (Nat.choose n r : ℝ) =
      (n : ℝ) * ((Nat.choose (n - 1) (r - 1) : ℝ) * rvHc P (restrictRV X Finset.univ) C) := by
    calc
      (r : ℝ) * rvHc P (restrictRV X Finset.univ) C * (Nat.choose n r : ℝ)
        = ((r : ℝ) * (Nat.choose n r : ℝ)) * rvHc P (restrictRV X Finset.univ) C := by ring
      _ = ((n : ℝ) * (Nat.choose (n - 1) (r - 1) : ℝ)) * rvHc P (restrictRV X Finset.univ) C := by
            rw [hident]
      _ = (n : ℝ) * ((Nat.choose (n - 1) (r - 1) : ℝ) * rvHc P (restrictRV X Finset.univ) C) := by ring
  rw [hlhs]
  have hrhs : (∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard r, rvHc P (restrictRV X R) C) * (n : ℝ) =
      (n : ℝ) * ∑ S ∈ fam, rvHc P (restrictRV X S) C := mul_comm _ _
  linarith

/-- **Data processing of conditional multi-information**:
    If `B_i = φ_i(X_i, C)` for each `i : Fin n`, then
    `∑ i, H(X_i | C) - H(X | C) ≥ ∑ i, H(B_i | C) - H(B | C)`. -/
theorem cond_multi_info_data_proc {n : ℕ} {α β : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (P : ProbDist Ω) (X : ∀ i : Fin n, Ω → α i) (B : ∀ i : Fin n, Ω → β i) (C : Ω → γ)
    (φ : ∀ i : Fin n, α i × γ → β i) (hdet : ∀ i ω, B i ω = φ i (X i ω, C ω)) :
    (∑ i : Fin n, rvHc P (B i) C) - rvHc P (restrictRV B Finset.univ) C ≤
      (∑ i : Fin n, rvHc P (X i) C) - rvHc P (restrictRV X Finset.univ) C := by
  -- Prove by induction on S : Finset (Fin n)
  suffices h : ∀ S : Finset (Fin n),
      (∑ i ∈ S, rvHc P (B i) C) - rvHc P (restrictRV B S) C ≤
        (∑ i ∈ S, rvHc P (X i) C) - rvHc P (restrictRV X S) C from h Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simp [rvHc_restrict_empty]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      rvHc_restrict_insert P B a S ha C, rvHc_restrict_insert P X a S ha C,
      rvHc_chain_rule P (B a) (restrictRV B S) C,
      rvHc_chain_rule P (X a) (restrictRV X S) C]
    -- Need: I(B_a; B_S | C) ≤ I(X_a; X_S | C)
    have hdp : rvIc P (B a) (restrictRV B S) C ≤ rvIc P (X a) (restrictRV X S) C := by
      have h1 : rvIc P (B a) (restrictRV B S) C ≤ rvIc P (fun ω => (X a ω, C ω)) (restrictRV B S) C := by
        have heq : B a = fun ω => φ a (X a ω, C ω) := funext (hdet a)
        rw [heq]
        exact rvIc_data_proc_left P (fun ω => (X a ω, C ω)) (φ a) (restrictRV B S) C
      have h2 : rvIc P (fun ω => (X a ω, C ω)) (restrictRV B S) C = rvIc P (X a) (restrictRV B S) C := by
        rw [rvIc_eq_sub, rvIc_eq_sub]
        have ha1 : rvHc P (fun ω => (X a ω, C ω)) C = rvHc P (X a) C := by
          rw [rvHc_chain_rule, rvHc_eq_zero_of_det P C (fun ω => (X a ω, C ω)) Prod.snd (fun _ => rfl), add_zero]
        have ha2 : rvHc P (fun ω => (X a ω, C ω)) (fun ω => (restrictRV B S ω, C ω)) =
            rvHc P (X a) (fun ω => (restrictRV B S ω, C ω)) := by
          rw [rvHc_chain_rule, rvHc_eq_zero_of_det P C _ (fun t => t.2.2) (fun _ => rfl), add_zero]
        linarith
      have h3 : rvIc P (X a) (restrictRV B S) C ≤
          rvIc P (X a) (fun ω => (restrictRV X S ω, C ω)) C := by
        let ψ : (∀ i : S, α i.1) × γ → (∀ i : S, β i.1) := fun t i => φ i.1 (t.1 i, t.2)
        have heq : restrictRV B S = fun ω => ψ (restrictRV X S ω, C ω) := by
          funext ω i; exact hdet i.1 ω
        rw [heq]
        exact rvIc_data_proc_right P (X a) (fun ω => (restrictRV X S ω, C ω)) ψ C
      have h4 : rvIc P (X a) (fun ω => (restrictRV X S ω, C ω)) C = rvIc P (X a) (restrictRV X S) C := by
        rw [rvIc_symm, rvIc_symm P (X a) (restrictRV X S) C]
        rw [rvIc_eq_sub, rvIc_eq_sub]
        have hb1 : rvHc P (fun ω => (restrictRV X S ω, C ω)) C = rvHc P (restrictRV X S) C := by
          rw [rvHc_chain_rule, rvHc_eq_zero_of_det P C _ Prod.snd (fun _ => rfl), add_zero]
        have hb2 : rvHc P (fun ω => (restrictRV X S ω, C ω)) (fun ω => (X a ω, C ω)) =
            rvHc P (restrictRV X S) (fun ω => (X a ω, C ω)) := by
          rw [rvHc_chain_rule, rvHc_eq_zero_of_det P C _ (fun t => t.2.2) (fun _ => rfl), add_zero]
        linarith
      linarith
    have hmiB : rvIc P (B a) (restrictRV B S) C =
        rvHc P (restrictRV B S) C - rvHc P (restrictRV B S) (fun ω => (B a ω, C ω)) :=
      rvIc_eq_sub_right P (B a) (restrictRV B S) C
    have hmiX : rvIc P (X a) (restrictRV X S) C =
        rvHc P (restrictRV X S) C - rvHc P (restrictRV X S) (fun ω => (X a ω, C ω)) :=
      rvIc_eq_sub_right P (X a) (restrictRV X S) C
    linarith

/-- **Independent targets lower bound** (used in Theorems 3, 4, and 6):
    If `S_1, ..., S_n` are mutually independent given `C` (i.e., `H(S | C) = ∑ H(S_i | C)`), then
    `H(U | C) ≥ ∑ i, (H(S_i | C) - H(S_i | U_i, C))`. -/
theorem rvHc_indep_targets_lb {n : ℕ} {α β : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (P : ProbDist Ω) (S : ∀ i : Fin n, Ω → α i) (U : ∀ i : Fin n, Ω → β i) (C : Ω → γ)
    (hind : rvHc P (restrictRV S Finset.univ) C = ∑ i : Fin n, rvHc P (S i) C) :
    ∑ i : Fin n, (rvHc P (S i) C - rvHc P (S i) (fun ω => (U i ω, C ω))) ≤
      rvHc P (restrictRV U Finset.univ) C := by
  have h1 : rvIc P (restrictRV U Finset.univ) (restrictRV S Finset.univ) C ≤
      rvHc P (restrictRV U Finset.univ) C := by
    rw [rvIc_eq_sub]
    linarith [rvHc_nonneg P (restrictRV U Finset.univ) (fun ω => (restrictRV S Finset.univ ω, C ω))]
  have h2 : rvIc P (restrictRV U Finset.univ) (restrictRV S Finset.univ) C =
      rvHc P (restrictRV S Finset.univ) C -
        rvHc P (restrictRV S Finset.univ) (fun ω => (restrictRV U Finset.univ ω, C ω)) :=
    rvIc_eq_sub_right P _ _ _
  have h3 : rvHc P (restrictRV S Finset.univ) (fun ω => (restrictRV U Finset.univ ω, C ω)) ≤
      ∑ i : Fin n, rvHc P (S i) (fun ω => (U i ω, C ω)) := by
    calc
      rvHc P (restrictRV S Finset.univ) (fun ω => (restrictRV U Finset.univ ω, C ω))
        ≤ ∑ i : Fin n, rvHc P (S i) (fun ω => (restrictRV U Finset.univ ω, C ω)) :=
            rvHc_restrict_subadd P S Finset.univ _
      _ ≤ ∑ i : Fin n, rvHc P (S i) (fun ω => (U i ω, C ω)) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact rvHc_cond_comp_le P (S i) (fun ω => (restrictRV U Finset.univ ω, C ω))
              (fun t => (t.1 ⟨i, Finset.mem_univ i⟩, t.2))
  rw [Finset.sum_sub_distrib]
  linarith

/-- **Independent targets lower bound with retained residual entropy** (used in Appendix C / Thm 6):
    If `S_1, ..., S_n` are mutually independent given `C` (`n ≥ 1`), then
    `H(U | C) ≥ ∑ i, (H(U_i | C) - H(U_i | S_i, C)) + (1 / n) * ∑ i, H(U_i | S, C)`. -/
theorem rvHc_indep_targets_retained {n : ℕ} (hn : 0 < n) {α β : Fin n → Type*}
    [∀ i, Fintype (α i)] [∀ i, Fintype (β i)]
    (P : ProbDist Ω) (S : ∀ i : Fin n, Ω → α i) (U : ∀ i : Fin n, Ω → β i) (C : Ω → γ)
    (hind : rvHc P (restrictRV S Finset.univ) C = ∑ i : Fin n, rvHc P (S i) C) :
    (∑ i : Fin n, (rvHc P (U i) C - rvHc P (U i) (fun ω => (S i ω, C ω)))) +
      (1 / (n : ℝ)) * ∑ i : Fin n, rvHc P (U i) (fun ω => (restrictRV S Finset.univ ω, C ω)) ≤
      rvHc P (restrictRV U Finset.univ) C := by
  have hsplit : rvHc P (restrictRV U Finset.univ) C =
      rvIc P (restrictRV U Finset.univ) (restrictRV S Finset.univ) C +
        rvHc P (restrictRV U Finset.univ) (fun ω => (restrictRV S Finset.univ ω, C ω)) := by
    rw [rvIc_eq_sub]; ring
  have hmi : ∑ i : Fin n, (rvHc P (U i) C - rvHc P (U i) (fun ω => (S i ω, C ω))) ≤
      rvIc P (restrictRV U Finset.univ) (restrictRV S Finset.univ) C := by
    have hsum_eq : ∑ i : Fin n, (rvHc P (U i) C - rvHc P (U i) (fun ω => (S i ω, C ω))) =
        ∑ i : Fin n, (rvHc P (S i) C - rvHc P (S i) (fun ω => (U i ω, C ω))) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have := rvIc_eq_sub P (U i) (S i) C
      have := rvIc_eq_sub_right P (U i) (S i) C
      linarith
    rw [hsum_eq, rvIc_eq_sub_right, hind, Finset.sum_sub_distrib]
    have h3 : rvHc P (restrictRV S Finset.univ) (fun ω => (restrictRV U Finset.univ ω, C ω)) ≤
        ∑ i : Fin n, rvHc P (S i) (fun ω => (U i ω, C ω)) := by
      calc
        rvHc P (restrictRV S Finset.univ) (fun ω => (restrictRV U Finset.univ ω, C ω))
          ≤ ∑ i : Fin n, rvHc P (S i) (fun ω => (restrictRV U Finset.univ ω, C ω)) :=
              rvHc_restrict_subadd P S Finset.univ _
        _ ≤ ∑ i : Fin n, rvHc P (S i) (fun ω => (U i ω, C ω)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact rvHc_cond_comp_le P (S i) (fun ω => (restrictRV U Finset.univ ω, C ω))
                (fun t => (t.1 ⟨i, Finset.mem_univ i⟩, t.2))
    linarith
  have hres : (1 / (n : ℝ)) * ∑ i : Fin n, rvHc P (U i) (fun ω => (restrictRV S Finset.univ ω, C ω)) ≤
      rvHc P (restrictRV U Finset.univ) (fun ω => (restrictRV S Finset.univ ω, C ω)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hle : ∑ i : Fin n, rvHc P (U i) (fun ω => (restrictRV S Finset.univ ω, C ω)) ≤
        (n : ℝ) * rvHc P (restrictRV U Finset.univ) (fun ω => (restrictRV S Finset.univ ω, C ω)) := by
      calc
        ∑ i : Fin n, rvHc P (U i) (fun ω => (restrictRV S Finset.univ ω, C ω))
          ≤ ∑ _i : Fin n, rvHc P (restrictRV U Finset.univ) (fun ω => (restrictRV S Finset.univ ω, C ω)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              exact rvHc_comp_le P (restrictRV U Finset.univ) (fun f => f ⟨i, Finset.mem_univ i⟩) _
        _ = (n : ℝ) * rvHc P (restrictRV U Finset.univ) (fun ω => (restrictRV S Finset.univ ω, C ω)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    rw [one_div_mul_eq_div, div_le_iff₀ hn_pos]
    linarith
  linarith

end IndexedRV

section ProductAndUniform

variable {Ω₁ Ω₂ α β : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype α] [Fintype β]

lemma map_prod_fst (P : ProbDist Ω₁) (Q : ProbDist Ω₂) (f : Ω₁ → α) :
    (P.prod Q).map (fun ω => f ω.1) = P.map f := by
  classical
  apply probDist_ext; intro a
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  by_cases h : f ω₁ = a
  · simp [h, ← Finset.mul_sum, Q.sum_one]
  · simp [h]

lemma map_prod_snd (P : ProbDist Ω₁) (Q : ProbDist Ω₂) (g : Ω₂ → β) :
    (P.prod Q).map (fun ω => g ω.2) = Q.map g := by
  classical
  apply probDist_ext; intro b
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  by_cases h : g ω₂ = b
  · simp [h, ← Finset.sum_mul, P.sum_one]
  · simp [h]

lemma map_prod_pair (P : ProbDist Ω₁) (Q : ProbDist Ω₂) (f : Ω₁ → α) (g : Ω₂ → β) :
    (P.prod Q).map (fun ω => (f ω.1, g ω.2)) = (P.map f).prod (Q.map g) := by
  classical
  apply probDist_ext; intro ⟨a, b⟩
  simp only [ProbDist.map, ProbDist.prod, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω₂ _ => ?_
  by_cases hf : f ω₁ = a <;> by_cases hg : g ω₂ = b <;> simp [hf, hg]

lemma rvHc_prod_indep (P : ProbDist Ω₁) (Q : ProbDist Ω₂) (f : Ω₁ → α) (g : Ω₂ → β) :
    rvHc (P.prod Q) (fun ω => f ω.1) (fun ω => g ω.2) = rvH P f := by
  unfold rvHc rvH
  rw [map_prod_pair, map_prod_snd, shannonEntropy_prod]
  ring

/-- Pushing forward a uniform distribution along a map whose fibers all have the same cardinality
    gives the uniform distribution. -/
lemma uniform_map_of_const_fiber [Nonempty Ω₁] [Nonempty α] [DecidableEq α] (f : Ω₁ → α)
    (c : ℕ) (hc : ∀ a : α, (Finset.univ.filter (fun ω => f ω = a)).card = c) :
    (ProbDist.uniform : ProbDist Ω₁).map f = ProbDist.uniform := by
  classical
  have hsum_card : Fintype.card Ω₁ = Fintype.card α * c := by
    have h := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun x _ => Finset.mem_univ (f x))
    simp only [Finset.card_univ] at h
    rw [h]
    simp [hc]
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, mul_zero] at hsum_card
    exact Fintype.card_ne_zero hsum_card
  apply probDist_ext; intro a
  simp only [ProbDist.map, ProbDist.uniform]
  have hfilt : (∑ ω : Ω₁, if f ω = a then (1 : ℝ) / (Fintype.card Ω₁ : ℝ) else 0) =
      (Finset.univ.filter (fun ω => f ω = a)).card * ((1 : ℝ) / (Fintype.card Ω₁ : ℝ)) := by
    rw [← Finset.sum_filter]
    · simp [Finset.sum_const, nsmul_eq_mul]
  convert hfilt using 1
  · congr 1; funext ω; by_cases h : f ω = a <;> simp [h]
  · rw [hc a]
    have hα : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hc_pos)
    have hΩ : (Fintype.card Ω₁ : ℝ) = (Fintype.card α : ℝ) * (c : ℝ) := by exact_mod_cast hsum_card
    rw [hΩ]
    field_simp [hα, hcR]

/-- For an invertible matrix `M` over a finite field `Fq`, multiplying a tuple of `Fq^L` vectors
    by `M` is an equivalence `(Fin n → Fin L → Fq) ≃ (Fin n → Fin L → Fq)`. -/
noncomputable def matMulVecEquiv {Fq : Type*} [CommRing Fq] {n L : ℕ}
    (M : Matrix (Fin n) (Fin n) Fq) (hM : IsUnit M.det) :
    (Fin n → Fin L → Fq) ≃ (Fin n → Fin L → Fq) :=
  let Minv := M⁻¹
  { toFun := fun X i l => ∑ j : Fin n, M i j * X j l
    invFun := fun Y i l => ∑ j : Fin n, Minv i j * Y j l
    left_inv := fun X => by
      funext i l
      have hmul : Minv * M = 1 := Matrix.nonsing_inv_mul M hM
      calc
        ∑ j : Fin n, Minv i j * ∑ k : Fin n, M j k * X k l
          = ∑ k : Fin n, (∑ j : Fin n, Minv i j * M j k) * X k l := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
        _ = ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) Fq) i k * X k l := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Matrix.mul_apply, hmul]
        _ = X i l := by simp [Matrix.one_apply]
    right_inv := fun Y => by
      funext i l
      have hmul : M * Minv = 1 := Matrix.mul_nonsing_inv M hM
      calc
        ∑ j : Fin n, M i j * ∑ k : Fin n, Minv j k * Y k l
          = ∑ k : Fin n, (∑ j : Fin n, M i j * Minv j k) * Y k l := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
              exact Finset.sum_comm
        _ = ∑ k : Fin n, (1 : Matrix (Fin n) (Fin n) Fq) i k * Y k l := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← Matrix.mul_apply, hmul]
        _ = Y i l := by simp [Matrix.one_apply] }

end ProductAndUniform

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
