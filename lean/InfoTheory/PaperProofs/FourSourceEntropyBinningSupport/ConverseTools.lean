import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.AffineSpace.Independent
import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Defs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BasicHelpers

/-!
# Shared Converse Toolkit (`ConverseTools`)

Reusable single-letterization and Carathéodory tools used across Corollary 1,
Theorem 4, Theorem 5, and Theorem 6:
1. Conditioned Csiszár sum identity (`csiszar_sum_identity_cond`) and i.i.d.
   difference single-letterization (`mutualInfo_diff_csiszar`, `mutualInfo_chain_le_Vi`).
2. Degraded and less-noisy multi-letter inequalities (`degraded_cond_mi_le`, `lessNoisy_multi_le`).
3. Concave envelope / auxiliary variable equivalence and Carathéodory cardinality
   bound `|V| ≤ |X| + 1` (`aux_expect_eq_concaveEnvelope`, `concaveEnvelope_attained_card_le`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

/-! ### 1. Conditioned Csiszár Sum Identity & Single-Letterization -/

/-- Conditional entropy `H(A | B)` equals the `B`-expectation of `H(A | B = b)`. -/
lemma condEntropy_eq_sum_slice_joint {α β : Type} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) :
    ∃ slice : β → ProbDist α,
      (∀ b a, 0 < P.snd.pmf b → (slice b).pmf a = P.pmf (a, b) / P.snd.pmf b) ∧
      condEntropy P = ∑ b : β, P.snd.pmf b * shannonEntropy (slice b) := by
  classical
  haveI : Nonempty (α × β) := probDist_nonempty P
  let a₀ : α := (Classical.arbitrary (α × β)).1
  let slice : β → ProbDist α := fun b =>
    if hb : 0 < P.snd.pmf b then
      { pmf := fun a => P.pmf (a, b) / P.snd.pmf b
        nonneg := fun a => div_nonneg (P.nonneg (a, b)) hb.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hb.ne']; rfl }
    else pointMass a₀
  refine ⟨slice, fun b a hb => by dsimp only [slice]; rw [dif_pos hb], ?_⟩
  unfold condEntropy shannonEntropy
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : 0 < P.snd.pmf b
  · have hterm : ∀ a : α, negPLogP (P.pmf (a, b)) =
        P.snd.pmf b * negPLogP ((slice b).pmf a) + (slice b).pmf a * negPLogP (P.snd.pmf b) := fun a => by
      have hsl_val : (slice b).pmf a = P.pmf (a, b) / P.snd.pmf b := by
        dsimp only [slice]; rw [dif_pos hb]
      rw [hsl_val]
      by_cases hab : P.pmf (a, b) = 0
      · rw [hab, zero_div]; simp [negPLogP]
      · have habp : 0 < P.pmf (a, b) := lt_of_le_of_ne (P.nonneg (a, b)) (Ne.symm hab)
        have hdiv : 0 < P.pmf (a, b) / P.snd.pmf b := div_pos habp hb
        unfold negPLogP
        rw [if_neg (not_le.mpr habp), if_neg (not_le.mpr hdiv), if_neg (not_le.mpr hb)]
        unfold log2; rw [Real.log_div habp.ne' hb.ne', sub_div]
        field_simp [hb.ne']; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, (slice b).sum_one, one_mul]
    ring
  · have hb0 : P.snd.pmf b = 0 := le_antisymm (not_lt.mp hb) (P.snd.nonneg b)
    have hzero : ∀ a : α, P.pmf (a, b) = 0 := fun a => by
      have hle : P.pmf (a, b) ≤ P.snd.pmf b :=
        Finset.single_le_sum (fun a' _ => P.nonneg (a', b)) (Finset.mem_univ a)
      linarith [P.nonneg (a, b)]
    simp [hb0, hzero, negPLogP]

/-- Conditional mutual information `I(A; B | (U, C))` equals the `U`-expectation of
    `I(A; B | C)` under the conditional slices `P(· | U = u)`. -/
lemma condMutualInfo_cond_eq_sum_slice {α β γ δ : Type}
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (P : ProbDist (α × β × γ × δ)) :
    ∃ slice : δ → ProbDist (α × β × γ),
      (∀ d a b c, 0 < (P.map (fun t => t.2.2.2)).pmf d →
        (slice d).pmf (a, b, c) = P.pmf (a, b, c, d) / (P.map (fun t => t.2.2.2)).pmf d) ∧
      condMutualInfo (P.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2)))) =
        ∑ d : δ, (P.map (fun t => t.2.2.2)).pmf d * condMutualInfo (slice d) := by
  classical
  haveI : Nonempty (α × β × γ × δ) := probDist_nonempty P
  let t₀ := Classical.arbitrary (α × β × γ × δ)
  let pD := P.map (fun t => t.2.2.2)
  let slice : δ → ProbDist (α × β × γ) := fun d =>
    if hd : 0 < pD.pmf d then
      { pmf := fun abc => P.pmf (abc.1, abc.2.1, abc.2.2, d) / pD.pmf d
        nonneg := fun abc => div_nonneg (P.nonneg _) hd.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hd.ne']
          dsimp only [pD, ProbDist.map]
          simp only [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_eq_single d]
          · simp
          · intro d' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h }
    else pointMass (t₀.1, t₀.2.1, t₀.2.2.1)
  refine ⟨slice, ?_, ?_⟩
  · intro d a b c hd
    dsimp only [slice]; rw [dif_pos hd]
  · -- Expand condMutualInfo as H(A | C, D) - H(A | B, C, D) and use condEntropy_eq_sum_slice_joint!
    have hce1 : condEntropy (P.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) =
        ∑ d : δ, pD.pmf d * condEntropy ((slice d).map (fun t => (t.1, t.2.2))) := by
      -- H(A | C, D) = H(A, C | D) - H(C | D)
      have hAC : condEntropy (P.map (fun t => ((t.1, t.2.2.1), t.2.2.2))) =
          ∑ d : δ, pD.pmf d * shannonEntropy ((slice d).map (fun t => (t.1, t.2.2))) := by
        obtain ⟨sl, hsl, hce⟩ := condEntropy_eq_sum_slice_joint (P.map (fun t => ((t.1, t.2.2.1), t.2.2.2)))
        have hsnd : (P.map (fun t => ((t.1, t.2.2.1), t.2.2.2))).snd = pD := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hce, hsnd]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : 0 < pD.pmf d
        · congr 1
          apply congrArg shannonEntropy
          apply ProbDist.ext_pmf; funext ⟨a, c⟩
          have h1 := hsl d (a, c) (by rwa [hsnd])
          rw [h1, hsnd]
          dsimp only [slice]; rw [dif_pos hd]
          simp only [ProbDist.map, Fintype.sum_prod_type]
          rw [Finset.sum_div]; simp_rw [Finset.sum_div]
          trans (∑ b : β, P.pmf (a, b, c, d) / pD.pmf d)
          · rw [Finset.sum_eq_single a]
            · refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single c]
              · rw [Finset.sum_eq_single d]
                · simp
                · intro d' _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro c' _ hne; exact Finset.sum_eq_zero fun d' _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a' _ hne; exact Finset.sum_eq_zero fun b _ =>
                Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun d' _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_eq_single a]
            · refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single c]
              · simp
              · intro c' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a' _ hne; exact Finset.sum_eq_zero fun b _ =>
                Finset.sum_eq_zero fun c' _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · have hd0 : pD.pmf d = 0 := le_antisymm (not_lt.mp hd) (pD.nonneg d)
          simp [hd0]
      have hC : condEntropy (P.map (fun t => (t.2.2.1, t.2.2.2))) =
          ∑ d : δ, pD.pmf d * shannonEntropy ((slice d).map (fun t => t.2.2)) := by
        obtain ⟨sl, hsl, hce⟩ := condEntropy_eq_sum_slice_joint (P.map (fun t => (t.2.2.1, t.2.2.2)))
        have hsnd : (P.map (fun t => (t.2.2.1, t.2.2.2))).snd = pD := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hce, hsnd]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : 0 < pD.pmf d
        · congr 1
          apply congrArg shannonEntropy
          apply ProbDist.ext_pmf; funext c
          have h1 := hsl d c (by rwa [hsnd])
          rw [h1, hsnd]
          dsimp only [slice]; rw [dif_pos hd]
          simp only [ProbDist.map, Fintype.sum_prod_type]
          rw [Finset.sum_div]; simp_rw [Finset.sum_div]
          trans (∑ a : α, ∑ b : β, P.pmf (a, b, c, d) / pD.pmf d)
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single c]
            · rw [Finset.sum_eq_single d]
              · simp
              · intro d' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro c' _ hne; exact Finset.sum_eq_zero fun d' _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single c]
            · simp
            · intro c' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · have hd0 : pD.pmf d = 0 := le_antisymm (not_lt.mp hd) (pD.nonneg d)
          simp [hd0]
      have hcr : condEntropy (P.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) =
          condEntropy (P.map (fun t => ((t.1, t.2.2.1), t.2.2.2))) -
          condEntropy (P.map (fun t => (t.2.2.1, t.2.2.2))) := by
        unfold condEntropy
        have h1 : shannonEntropy (P.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))) =
            shannonEntropy (P.map (fun t => ((t.1, t.2.2.1), t.2.2.2))) := by
          have := InfoTheory.Bridge.shannonEntropy_map_injective
            (P.map (fun t => (t.1, (t.2.2.1, t.2.2.2))))
            (f := fun p => ((p.1, p.2.1), p.2.2))
            (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1
              (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2))
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
        have h2 : (P.map (fun t => (t.1, (t.2.2.1, t.2.2.2)))).snd =
            P.map (fun t => (t.2.2.1, t.2.2.2)) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        have h3 : (P.map (fun t => ((t.1, t.2.2.1), t.2.2.2))).snd =
            (P.map (fun t => (t.2.2.1, t.2.2.2))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [h1, h2, h3]; ring
      rw [hcr, hAC, hC, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_sub]; congr 1
      unfold condEntropy
      have hsnd : ((slice d).map (fun t => (t.1, t.2.2))).snd = (slice d).map (fun t => t.2.2) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsnd]
    have hce2 : condEntropy (P.map (fun t => (t.1, (t.2.1, (t.2.2.1, t.2.2.2))))) =
        ∑ d : δ, pD.pmf d * condEntropy ((slice d).map (fun t => (t.1, (t.2.1, t.2.2)))) := by
      -- Same proof with C replaced by (B, C)
      have hABC : condEntropy (P.map (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2))) =
          ∑ d : δ, pD.pmf d * shannonEntropy (slice d) := by
        obtain ⟨sl, hsl, hce⟩ := condEntropy_eq_sum_slice_joint (P.map (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2)))
        have hsnd : (P.map (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2))).snd = pD := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hce, hsnd]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : 0 < pD.pmf d
        · congr 1; apply congrArg shannonEntropy; apply ProbDist.ext_pmf; funext ⟨a, b, c⟩
          rw [hsl d (a, b, c) (by rwa [hsnd]), hsnd]
          dsimp only [slice]; rw [dif_pos hd]
          congr 1
          simp only [ProbDist.map, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single a]
          · rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single c]
              · rw [Finset.sum_eq_single d]
                · simp
                · intro d' _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro c' _ hne; exact Finset.sum_eq_zero fun d' _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b' _ hne; exact Finset.sum_eq_zero fun c' _ =>
                Finset.sum_eq_zero fun d' _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a' _ hne; exact Finset.sum_eq_zero fun b' _ =>
              Finset.sum_eq_zero fun c' _ => Finset.sum_eq_zero fun d' _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · have hd0 : pD.pmf d = 0 := le_antisymm (not_lt.mp hd) (pD.nonneg d)
          simp [hd0]
      have hBC : condEntropy (P.map (fun t => ((t.2.1, t.2.2.1), t.2.2.2))) =
          ∑ d : δ, pD.pmf d * shannonEntropy ((slice d).map (fun t => (t.2.1, t.2.2))) := by
        obtain ⟨sl, hsl, hce⟩ := condEntropy_eq_sum_slice_joint (P.map (fun t => ((t.2.1, t.2.2.1), t.2.2.2)))
        have hsnd : (P.map (fun t => ((t.2.1, t.2.2.1), t.2.2.2))).snd = pD := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hce, hsnd]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hd : 0 < pD.pmf d
        · congr 1; apply congrArg shannonEntropy; apply ProbDist.ext_pmf; funext ⟨b, c⟩
          rw [hsl d (b, c) (by rwa [hsnd]), hsnd]
          dsimp only [slice]; rw [dif_pos hd]
          simp only [ProbDist.map, Fintype.sum_prod_type]
          rw [Finset.sum_div]; simp_rw [Finset.sum_div]
          trans (∑ a : α, P.pmf (a, b, c, d) / pD.pmf d)
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single c]
              · rw [Finset.sum_eq_single d]
                · simp
                · intro d' _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro c' _ hne; exact Finset.sum_eq_zero fun d' _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b' _ hne; exact Finset.sum_eq_zero fun c' _ =>
                Finset.sum_eq_zero fun d' _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single c]
              · simp
              · intro c' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b' _ hne; exact Finset.sum_eq_zero fun c' _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        · have hd0 : pD.pmf d = 0 := le_antisymm (not_lt.mp hd) (pD.nonneg d)
          simp [hd0]
      have hcr : condEntropy (P.map (fun t => (t.1, (t.2.1, (t.2.2.1, t.2.2.2))))) =
          condEntropy (P.map (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2))) -
          condEntropy (P.map (fun t => ((t.2.1, t.2.2.1), t.2.2.2))) := by
        unfold condEntropy
        have h1 : shannonEntropy (P.map (fun t => (t.1, (t.2.1, (t.2.2.1, t.2.2.2))))) =
            shannonEntropy (P.map (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2))) := by
          have := InfoTheory.Bridge.shannonEntropy_map_injective
            (P.map (fun t => (t.1, (t.2.1, (t.2.2.1, t.2.2.2)))))
            (f := fun p => ((p.1, p.2.1, p.2.2.1), p.2.2.2))
            (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1
              (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).1
                (Prod.ext (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).1).2).2 (Prod.mk.inj h).2)))
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
        have h2 : shannonEntropy ((P.map (fun t => (t.1, (t.2.1, (t.2.2.1, t.2.2.2))))).snd) =
            shannonEntropy (P.map (fun t => ((t.2.1, t.2.2.1), t.2.2.2))) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
          have := InfoTheory.Bridge.shannonEntropy_map_injective
            (P.map (fun t => (t.2.1, (t.2.2.1, t.2.2.2))))
            (f := fun p => ((p.1, p.2.1), p.2.2))
            (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1
              (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj h).2))
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
        have h3 : (P.map (fun t => ((t.1, t.2.1, t.2.2.1), t.2.2.2))).snd =
            (P.map (fun t => ((t.2.1, t.2.2.1), t.2.2.2))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [h1, h2, h3]; ring
      rw [hcr, hABC, hBC, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← mul_sub]; congr 1
      unfold condEntropy
      have h1 : shannonEntropy ((slice d).map (fun t => (t.1, (t.2.1, t.2.2)))) =
          shannonEntropy (slice d) := by
        have := InfoTheory.Bridge.shannonEntropy_map_injective (slice d)
          (f := fun t => (t.1, (t.2.1, t.2.2))) (fun a b h => h)
        exact this
      have h2 : ((slice d).map (fun t => (t.1, (t.2.1, t.2.2)))).snd =
          (slice d).map (fun t => (t.2.1, t.2.2)) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [h1, h2]
    rw [condMutualInfo_eq_condEntropy_sub',
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    dsimp only [Function.comp_def]
    rw [hce1, hce2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← mul_sub]; congr 1
    rw [condMutualInfo_eq_condEntropy_sub']

/-- **Conditioned Csiszár Sum Identity**: for any joint distribution `P` on
    `U × (Fin n → α) × (Fin n → β)`,
    `∑ i, I(A_i; B_{>i} | A_{<i}, U) = ∑ i, I(A_{<i}; B_i | B_{>i}, U)`. -/
theorem csiszar_sum_identity_cond {U α β : Type} [Fintype U] [Fintype α] [Fintype β] {n : ℕ}
    (P : ProbDist (U × (Fin n → α) × (Fin n → β))) :
    ∑ i : Fin n, condMutualInfo (P.map (fun t =>
        (t.2.1 i, InfoTheory.Bridge.suffixVec i t.2.2, (InfoTheory.Bridge.prefixVec i t.2.1, t.1)))) =
    ∑ i : Fin n, condMutualInfo (P.map (fun t =>
        (InfoTheory.Bridge.prefixVec i t.2.1, t.2.2 i, (InfoTheory.Bridge.suffixVec i t.2.2, t.1)))) := by
  classical
  haveI : Nonempty (U × (Fin n → α) × (Fin n → β)) := probDist_nonempty P
  let t₀ := Classical.arbitrary (U × (Fin n → α) × (Fin n → β))
  let pU := P.fst
  let sliceU : U → ProbDist ((Fin n → α) × (Fin n → β)) := fun u =>
    if hu : 0 < pU.pmf u then
      { pmf := fun ab => P.pmf (u, ab.1, ab.2) / pU.pmf u
        nonneg := fun ab => div_nonneg (P.nonneg _) hu.le
        sum_one := by
          rw [← Finset.sum_div, div_eq_one_iff_eq hu.ne']
          rfl }
    else pointMass (t₀.2.1, t₀.2.2)
  have hL : ∀ i : Fin n,
      condMutualInfo (P.map (fun t =>
        (t.2.1 i, InfoTheory.Bridge.suffixVec i t.2.2, (InfoTheory.Bridge.prefixVec i t.2.1, t.1)))) =
      ∑ u : U, pU.pmf u * condMutualInfo ((sliceU u).map (fun ab =>
        (ab.1 i, InfoTheory.Bridge.suffixVec i ab.2, InfoTheory.Bridge.prefixVec i ab.1))) := by
    intro i
    let Q := P.map (fun t => (t.2.1 i, InfoTheory.Bridge.suffixVec i t.2.2, InfoTheory.Bridge.prefixVec i t.2.1, t.1))
    obtain ⟨sl, hsl, hsum⟩ := condMutualInfo_cond_eq_sum_slice Q
    have hQm : Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2))) =
        P.map (fun t => (t.2.1 i, InfoTheory.Bridge.suffixVec i t.2.2, (InfoTheory.Bridge.prefixVec i t.2.1, t.1))) := by
      dsimp only [Q]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hQD : Q.map (fun t => t.2.2.2) = pU := by
      dsimp only [Q, pU]; rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [← hQm, hsum, hQD]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : 0 < pU.pmf u
    · congr 1; apply congrArg condMutualInfo; apply ProbDist.ext_pmf; funext ⟨a, b, c⟩
      rw [hsl u a b c (by rwa [hQD]), hQD]
      dsimp only [sliceU]; rw [dif_pos hu]
      simp only [Q, ProbDist.map, Fintype.sum_prod_type]
      rw [Finset.sum_div]; simp_rw [Finset.sum_div]
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp; split_ifs <;> simp
      · intro u' _ hne; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hu0 : pU.pmf u = 0 := le_antisymm (not_lt.mp hu) (pU.nonneg u)
      simp [hu0]
  have hR : ∀ i : Fin n,
      condMutualInfo (P.map (fun t =>
        (InfoTheory.Bridge.prefixVec i t.2.1, t.2.2 i, (InfoTheory.Bridge.suffixVec i t.2.2, t.1)))) =
      ∑ u : U, pU.pmf u * condMutualInfo ((sliceU u).map (fun ab =>
        (InfoTheory.Bridge.prefixVec i ab.1, ab.2 i, InfoTheory.Bridge.suffixVec i ab.2))) := by
    intro i
    let Q := P.map (fun t => (InfoTheory.Bridge.prefixVec i t.2.1, t.2.2 i, InfoTheory.Bridge.suffixVec i t.2.2, t.1))
    obtain ⟨sl, hsl, hsum⟩ := condMutualInfo_cond_eq_sum_slice Q
    have hQm : Q.map (fun t => (t.1, t.2.1, (t.2.2.1, t.2.2.2))) =
        P.map (fun t => (InfoTheory.Bridge.prefixVec i t.2.1, t.2.2 i, (InfoTheory.Bridge.suffixVec i t.2.2, t.1))) := by
      dsimp only [Q]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hQD : Q.map (fun t => t.2.2.2) = pU := by
      dsimp only [Q, pU]; rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [← hQm, hsum, hQD]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : 0 < pU.pmf u
    · congr 1; apply congrArg condMutualInfo; apply ProbDist.ext_pmf; funext ⟨a, b, c⟩
      rw [hsl u a b c (by rwa [hQD]), hQD]
      dsimp only [sliceU]; rw [dif_pos hu]
      simp only [Q, ProbDist.map, Fintype.sum_prod_type]
      rw [Finset.sum_div]; simp_rw [Finset.sum_div]
      rw [Finset.sum_eq_single u]
      · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by simp; split_ifs <;> simp
      · intro u' _ hne; exact Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hu0 : pU.pmf u = 0 := le_antisymm (not_lt.mp hu) (pU.nonneg u)
      simp [hu0]
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  exact InfoTheory.Bridge.csiszar_sum_identity (sliceU u)

/-- Chain rule for mutual information with an i.i.d. vector `A^n`:
    `I(U; A^n) = ∑ i : Fin n, I(U, A_{<i}; A_i)` when `A^n` has i.i.d. coordinates. -/
lemma mutualInfo_iid_chain {U α : Type} [Fintype U] [Fintype α] {n : ℕ}
    (P : ProbDist (U × (Fin n → α))) (P0 : ProbDist α)
    (hiid : P.snd = prodDist P0 n) :
    mutualInfo P = ∑ i : Fin n, mutualInfo (P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2), t.2 i))) := by
  -- I(U; A^n) = H(A^n) - H(A^n | U) = ∑_i H(A_i) - ∑_i H(A_i | U, A_{<i}) = ∑_i I(U, A_{<i}; A_i)!
  have hHAn : shannonEntropy P.snd = ∑ i : Fin n, shannonEntropy (P.map (fun t => t.2 i)) := by
    rw [hiid, shannonEntropy_prodDist]
    have hcoord : ∀ i : Fin n, P.map (fun t => t.2 i) = P0 := by
      intro i
      have : P.map (fun t => t.2 i) = P.snd.map (fun a => a i) := by
        rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [this, hiid]
      exact prodDist_eval P0 n i
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- Chain rule for H(A^n | U) = ∑ i, H(A_i | U, A_{<i})
  have hce_chain : condEntropy (P.map Prod.swap) =
      ∑ i : Fin n, condEntropy (P.map (fun t => (t.2 i, (t.1, InfoTheory.Bridge.prefixVec i t.2)))) := by
    -- Telescope H(U, A_{<k}) - H(U) over k = 0..n
    let pref : ∀ k : ℕ, k ≤ n → (Fin n → α) → (Fin k → α) :=
      fun _ hk a j => a ⟨j.1, lt_of_lt_of_le j.2 hk⟩
    have htel : ∀ k : ℕ, (hk : k ≤ n) →
        condEntropy (P.map (fun t => (pref k hk t.2, t.1))) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.1 < k),
          condEntropy (P.map (fun t => (t.2 i, (t.1, InfoTheory.Bridge.prefixVec i t.2)))) := by
      intro k
      induction k with
      | zero =>
        intro hk
        simp only [Nat.not_lt_zero, Finset.filter_false, Finset.sum_empty]
        apply le_antisymm _ (condEntropy_nonneg _)
        calc condEntropy _ ≤ shannonEntropy ((P.map (fun t => (pref 0 hk t.2, t.1))).fst) :=
              condEntropy_le_shannonEntropy _
          _ ≤ log2 (Fintype.card (Fin 0 → α) : ℝ) := shannonEntropy_le_log2_card _
          _ = 0 := by rw [Fintype.card_unique]; simp [log2]
      | succ k ih =>
        intro hk
        let i₀ : Fin n := ⟨k, hk⟩
        have hfilt : Finset.univ.filter (fun i : Fin n => i.1 < k + 1) =
            insert i₀ (Finset.univ.filter (fun i : Fin n => i.1 < k)) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, i₀]; omega
        rw [hfilt, Finset.sum_insert (by simp [i₀]), ← ih (by omega)]
        -- H(pref_{k+1} | U) - H(pref_k | U) = H(A_k | U, pref_k)
        unfold condEntropy
        have h1 : shannonEntropy (P.map (fun t => (pref (k + 1) hk t.2, t.1))) =
            shannonEntropy (P.map (fun t => (t.2 i₀, (t.1, InfoTheory.Bridge.prefixVec i₀ t.2)))) := by
          let eK : ((Fin (k + 1) → α) × U) ≃ (α × (U × (Fin k → α))) :=
            { toFun := fun p => (p.1 ⟨k, Nat.lt_succ_self k⟩, (p.2, fun j => p.1 ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
              invFun := fun q => (fun j => if h : j.1 < k then q.2.2 ⟨j.1, h⟩ else q.1, q.2.1)
              left_inv := fun ⟨f, u⟩ => Prod.ext (funext fun ⟨j, hj⟩ => by
                dsimp only; split_ifs with h
                · rfl
                · have : j = k := by omega
                  subst this; rfl) rfl
              right_inv := fun ⟨a, u, g⟩ => Prod.ext (by simp) (Prod.ext rfl (funext fun ⟨j, hj⟩ => by simp [hj])) }
          have := InfoTheory.Bridge.shannonEntropy_map_injective
            (P.map (fun t => (pref (k + 1) hk t.2, t.1))) eK.injective
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
        have h2 : shannonEntropy ((P.map (fun t => (t.2 i₀, (t.1, InfoTheory.Bridge.prefixVec i₀ t.2)))).snd) =
            shannonEntropy (P.map (fun t => (pref k (by omega) t.2, t.1))) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
          have := InfoTheory.Bridge.shannonEntropy_map_injective
            (P.map (fun t => (pref k (by omega) t.2, t.1)))
            (f := fun p => (p.2, p.1)) (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
          rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
        have h3 : (P.map (fun t => (pref (k + 1) hk t.2, t.1))).snd =
            (P.map (fun t => (pref k (by omega) t.2, t.1))).snd := by
          rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [h1, h2, h3]; ring
    have hfin := htel n le_rfl
    have hall : Finset.univ.filter (fun i : Fin n => i.1 < n) = Finset.univ := by
      ext i; simp [i.2]
    rw [hall] at hfin
    rw [← hfin]
    have hswap : P.map Prod.swap = P.map (fun t => (pref n le_rfl t.2, t.1)) := rfl
    rw [hswap]
  -- Combine: I(U; A^n) = H(A^n) - H(A^n | U)
  rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
  have hfst_swap : (P.map Prod.swap).fst = P.snd := by
    rw [fst_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hfst_swap, hHAn, hce_chain, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
  have hsw : (P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2), t.2 i))).map Prod.swap =
      P.map (fun t => (t.2 i, (t.1, InfoTheory.Bridge.prefixVec i t.2))) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hsw, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl

set_option maxHeartbeats 800000 in
/-- **Single-letterization of `I(U; A^n) - I(U; B^n)` via Csiszár's sum identity**:
    If `(A^n, B^n)` is i.i.d. with single-letter law `P₀`, then with
    `V_i := (U, A_{<i}, B_{>i})`,
    `I(U; A^n) - I(U; B^n) = ∑ i : Fin n, (I(V_i; A_i) - I(V_i; B_i))`. -/
theorem mutualInfo_diff_csiszar {U α β : Type} [Fintype U] [Fintype α] [Fintype β] {n : ℕ}
    (P : ProbDist (U × (Fin n → α) × (Fin n → β))) (P₀ : ProbDist (α × β))
    (hiid : P.map (fun t => fun i => (t.2.1 i, t.2.2 i)) = prodDist P₀ n) :
    mutualInfo (P.map (fun t => (t.1, t.2.1))) - mutualInfo (P.map (fun t => (t.1, t.2.2))) =
    ∑ i : Fin n,
      (mutualInfo (P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) -
       mutualInfo (P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i)))) := by
  -- Step 1: A^n is i.i.d. P₀.fst, B^n is i.i.d. P₀.snd
  have hiidA : (P.map (fun t => (t.1, t.2.1))).snd = prodDist P₀.fst n := by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq, fst_eq_map, ← prodDist_map, ← hiid, InfoTheory.Bridge.map_comp_eq]; rfl
  have hiidB : (P.map (fun t => (t.1, t.2.2))).snd = prodDist P₀.snd n := by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq, snd_eq_map, ← prodDist_map, ← hiid, InfoTheory.Bridge.map_comp_eq]; rfl
  -- Step 2: Chain rules for A^n (forward) and B^n (backward via Fin.rev)
  have hA := mutualInfo_iid_chain (P.map (fun t => (t.1, t.2.1))) P₀.fst hiidA
  -- Backward chain rule for B^n: I(U; B^n) = ∑ i, I(U, B_{>i}; B_i)
  have hB : mutualInfo (P.map (fun t => (t.1, t.2.2))) =
      ∑ i : Fin n, mutualInfo (P.map (fun t => ((t.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i))) := by
    -- Reverse coordinates of B^n via Fin.rev and apply mutualInfo_iid_chain!
    let revB : (Fin n → β) ≃ (Fin n → β) :=
      { toFun := fun b i => b i.rev, invFun := fun b i => b i.rev
        left_inv := fun b => by funext i; simp, right_inv := fun b => by funext i; simp }
    let Prev := P.map (fun t => (t.1, revB t.2.2))
    have hmi_rev : mutualInfo Prev = mutualInfo (P.map (fun t => (t.1, t.2.2))) := by
      have h1 : Prev = (P.map (fun t => (t.1, t.2.2))).map (fun p => (p.1, revB p.2)) := by
        dsimp only [Prev]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [h1, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
        mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw1 : ((P.map (fun t => (t.1, t.2.2))).map (fun p => (p.1, revB p.2))).map Prod.swap =
          ((P.map (fun t => (t.1, t.2.2))).map Prod.swap).map (fun p => (revB p.1, p.2)) := by
        simp only [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hsw1]
      have hce := condEntropy_map_prodCongr ((P.map (fun t => (t.1, t.2.2))).map Prod.swap) revB (Equiv.refl _)
      dsimp only [Equiv.refl_apply] at hce
      rw [hce]
      congr 1
      rw [fst_eq_map, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      exact (InfoTheory.Bridge.shannonEntropy_map_injective _ revB.injective).symm.trans (by
        rw [InfoTheory.Bridge.map_comp_eq]; congr 1; congr 1; funext p; exact revB.left_inv p.1)
    have hiidRev : Prev.snd = prodDist P₀.snd n := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
      have : P.map (fun t => revB t.2.2) = (prodDist P₀.snd n).map revB := by
        rw [← hiidB, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
      change P.map (fun t => revB t.2.2) = prodDist P₀.snd n
      rw [this]
      apply ProbDist.ext_pmf; funext b
      dsimp only [ProbDist.map, prodDist]
      rw [Finset.sum_eq_single (revB.symm b)]
      · rw [if_pos (revB.apply_symm_apply b)]
        exact Fintype.prod_equiv Fin.revPerm _ _ (fun _ => rfl)
      · intro b' _ hne
        have : revB b' ≠ b := fun h => hne (by rw [← h]; exact (revB.symm_apply_apply b').symm)
        rw [if_neg this]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [← hmi_rev, mutualInfo_iid_chain Prev P₀.snd hiidRev]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    dsimp only [Prev, Fin.revPerm]; rw [InfoTheory.Bridge.map_comp_eq]
    -- prefixVec i (revB b) is in bijection with suffixVec i.rev b, and (revB b) i = b i.rev!
    let ePS : (Fin i.1 → β) ≃ (Fin (n - 1 - i.rev.1) → β) :=
      { toFun := fun g j => g ⟨n - 1 - (i.rev.1 + 1 + j.1), by have hi := i.2; have hj := j.2; simp only [Fin.val_rev] at hj ⊢; omega⟩
        invFun := fun g j => g ⟨i.1 - 1 - j.1, by have hi := i.2; have hj := j.2; simp only [Fin.val_rev]; omega⟩
        left_inv := fun g => by funext ⟨j, hj⟩; dsimp only; congr 1; ext; have hi := i.2; simp only [Fin.val_rev]; omega
        right_inv := fun g => by funext ⟨j, hj⟩; dsimp only; congr 1; ext; have hi := i.2; simp only [Fin.val_rev] at hj ⊢; omega }
    have hbij : P.map (fun t => ((t.1, InfoTheory.Bridge.suffixVec i.rev t.2.2), t.2.2 i.rev)) =
        (P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i (revB t.2.2)), revB t.2.2 i))).map
          (fun p => ((p.1.1, ePS p.1.2), p.2)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; congr 1; funext t
      refine Prod.ext (Prod.ext rfl (funext fun ⟨j, hj⟩ => ?_)) rfl
      simp only [Function.comp_def, InfoTheory.Bridge.suffixVec, InfoTheory.Bridge.prefixVec, revB, ePS, Equiv.coe_fn_mk]
      apply congrArg t.2.2; apply Fin.ext; have hi := i.2; simp only [Fin.val_rev] at hj ⊢; omega
    change mutualInfo (P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i (revB t.2.2)), revB t.2.2 i))) =
      mutualInfo (P.map (fun t => ((t.1, InfoTheory.Bridge.suffixVec i.rev t.2.2), t.2.2 i.rev)))
    rw [hbij, mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
      mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
    have hsw : ((P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i (revB t.2.2)), revB t.2.2 i))).map
          (fun p => ((p.1.1, ePS p.1.2), p.2))).map Prod.swap =
        ((P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i (revB t.2.2)), revB t.2.2 i))).map Prod.swap).map
          (fun p => (p.1, (p.2.1, ePS p.2.2))) := by
      simp only [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hsw]
    have hce := condEntropy_map_prodCongr
      ((P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i (revB t.2.2)), revB t.2.2 i))).map Prod.swap)
      (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) ePS)
    have hce' : condEntropy ((P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i (revB t.2.2)), revB t.2.2 i))).map Prod.swap |>.map
        (fun p => (p.1, (p.2.1, ePS p.2.2)))) =
        condEntropy ((P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i (revB t.2.2)), revB t.2.2 i))).map Prod.swap) := by
      convert hce using 2; congr 1
    rw [hce']
    congr 1
    simp only [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  -- Step 3: For each i, I(V_i; A_i) = I(U, A_{<i}; A_i) + I(B_{>i}; A_i | U, A_{<i})
  -- and I(V_i; B_i) = I(U, B_{>i}; B_i) + I(A_{<i}; B_i | U, B_{>i}).
  -- Subtracting and summing over i, the conditional MI sums cancel by csiszar_sum_identity_cond!
  have htermA : ∀ i : Fin n,
      mutualInfo (P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) =
      mutualInfo (P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1), t.2.1 i))) +
      condMutualInfo (P.map (fun t => (t.2.1 i, InfoTheory.Bridge.suffixVec i t.2.2, (InfoTheory.Bridge.prefixVec i t.2.1, t.1)))) := by
    intro i
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
      mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
      condMutualInfo_eq_condEntropy_sub',
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    have hfst : (P.map (Prod.swap ∘ fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))).fst =
        (P.map (Prod.swap ∘ fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1), t.2.1 i))).fst := by
      simp only [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    have hce1 : condEntropy (P.map (fun t => (t.2.1 i, (InfoTheory.Bridge.prefixVec i t.2.1, t.1)))) =
        condEntropy (P.map (Prod.swap ∘ fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1), t.2.1 i))) := by
      have := condEntropy_map_prodCongr
        (P.map (fun t => (t.2.1 i, (InfoTheory.Bridge.prefixVec i t.2.1, t.1))))
        (Equiv.refl _) (Equiv.prodComm _ _)
      rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
    have hce2 : condEntropy (P.map (fun t => (t.2.1 i, (InfoTheory.Bridge.suffixVec i t.2.2, (InfoTheory.Bridge.prefixVec i t.2.1, t.1))))) =
        condEntropy (P.map (Prod.swap ∘ fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.1 i))) := by
      let e : ((Fin (n - 1 - i.1) → β) × ((Fin i.1 → α) × U)) ≃ (U × (Fin i.1 → α) × (Fin (n - 1 - i.1) → β)) :=
        { toFun := fun p => (p.2.2, p.2.1, p.1), invFun := fun q => (q.2.2, q.2.1, q.1)
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have := condEntropy_map_prodCongr
        (P.map (fun t => (t.2.1 i, (InfoTheory.Bridge.suffixVec i t.2.2, (InfoTheory.Bridge.prefixVec i t.2.1, t.1)))))
        (Equiv.refl _) e
      rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
    dsimp only [Function.comp_def] at hfst hce1 hce2 ⊢
    rw [hfst, hce1, hce2]; ring
  have htermB : ∀ i : Fin n,
      mutualInfo (P.map (fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i))) =
      mutualInfo (P.map (fun t => ((t.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i))) +
      condMutualInfo (P.map (fun t => (InfoTheory.Bridge.prefixVec i t.2.1, t.2.2 i, (InfoTheory.Bridge.suffixVec i t.2.2, t.1)))) := by
    intro i
    rw [condMutualInfo_comm', InfoTheory.Bridge.map_comp_eq]
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
      mutualInfo_comm', mutualInfo_eq_shannon_sub_cond',
      condMutualInfo_eq_condEntropy_sub',
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq,
      InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    have hfst : (P.map (Prod.swap ∘ fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i))).fst =
        (P.map (Prod.swap ∘ fun t => ((t.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i))).fst := by
      simp only [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    have hce1 : condEntropy (P.map (fun t => (t.2.2 i, (InfoTheory.Bridge.suffixVec i t.2.2, t.1)))) =
        condEntropy (P.map (Prod.swap ∘ fun t => ((t.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i))) := by
      have := condEntropy_map_prodCongr
        (P.map (fun t => (t.2.2 i, (InfoTheory.Bridge.suffixVec i t.2.2, t.1))))
        (Equiv.refl _) (Equiv.prodComm _ _)
      rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
    have hce2 : condEntropy (P.map (fun t => (t.2.2 i, (InfoTheory.Bridge.prefixVec i t.2.1, (InfoTheory.Bridge.suffixVec i t.2.2, t.1))))) =
        condEntropy (P.map (Prod.swap ∘ fun t => ((t.1, InfoTheory.Bridge.prefixVec i t.2.1, InfoTheory.Bridge.suffixVec i t.2.2), t.2.2 i))) := by
      let e : ((Fin i.1 → α) × ((Fin (n - 1 - i.1) → β) × U)) ≃ (U × (Fin i.1 → α) × (Fin (n - 1 - i.1) → β)) :=
        { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun q => (q.2.1, q.2.2, q.1)
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      have := condEntropy_map_prodCongr
        (P.map (fun t => (t.2.2 i, (InfoTheory.Bridge.prefixVec i t.2.1, (InfoTheory.Bridge.suffixVec i t.2.2, t.1)))))
        (Equiv.refl _) e
      rw [InfoTheory.Bridge.map_comp_eq] at this; exact this.symm
    dsimp only [Function.comp_def] at hfst hce1 hce2 ⊢
    rw [hfst, hce1, hce2]; ring
  have hcsi := csiszar_sum_identity_cond P
  simp_rw [htermA, htermB]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hcsi]
  rw [hA, hB]
  simp only [InfoTheory.Bridge.map_comp_eq, Function.comp_def]
  ring

/-! ### 2. Carathéodory Bound for Concave Envelopes on `ProbDist X` -/

/-- A point `p : ProbDist X` and a channel `Q : Channel X U` induce a convex combination
    of conditional distributions `p_u : ProbDist X` with weights `w_u = P(U = u)`. -/
lemma channel_posterior_decomp {X U : Type} [Fintype X] [Fintype U]
    (p : ProbDist X) (Q : Channel X U) :
    let J := jointOfChannel p Q
    let pU := J.snd
    ∃ post : U → ProbDist X,
      (∀ u x, 0 < pU.pmf u → (post u).pmf x = J.pmf (x, u) / pU.pmf u) ∧
      (∀ x, ∑ u : U, pU.pmf u * (post u).pmf x = p.pmf x) := by
  classical
  intro J pU
  let post : U → ProbDist X := fun u =>
    if hu : 0 < pU.pmf u then
      { pmf := fun x => J.pmf (x, u) / pU.pmf u
        nonneg := fun x => div_nonneg (J.nonneg _) hu.le
        sum_one := by rw [← Finset.sum_div, div_eq_one_iff_eq hu.ne']; rfl }
    else p
  refine ⟨post, fun u x hu => by dsimp only [post]; rw [dif_pos hu], fun x => ?_⟩
  trans (∑ u : U, J.pmf (x, u))
  · refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : 0 < pU.pmf u
    · dsimp only [post]; rw [dif_pos hu, mul_div_cancel₀ _ hu.ne']
    · have hu0 : pU.pmf u = 0 := le_antisymm (not_lt.mp hu) (pU.nonneg u)
      have hJ0 : J.pmf (x, u) = 0 := le_antisymm
        (le_trans (Finset.single_le_sum (fun x' _ => J.nonneg (x', u)) (Finset.mem_univ x)) (le_of_eq hu0))
        (J.nonneg _)
      rw [hu0, zero_mul, hJ0]
  · change ∑ u : U, p.pmf x * (Q x).pmf u = p.pmf x
    rw [← Finset.mul_sum, (Q x).sum_one, mul_one]

/-- Conversely, any finite convex combination `∑ u, w u • p_u = p` on `ProbDist X` comes from
    a reverse channel `Q : Channel X U` with `P(U = u) = w u` and `P(X = x | U = u) = p_u(x)`. -/
lemma exists_channel_of_convex_decomp {X U : Type} [Fintype X] [Fintype U] [Nonempty U]
    (p : ProbDist X) (w : U → ℝ) (hw_nn : ∀ u, 0 ≤ w u) (hw_sum : ∑ u, w u = 1)
    (post : U → ProbDist X) (havg : ∀ x, ∑ u, w u * (post u).pmf x = p.pmf x) :
    ∃ Q : Channel X U,
      ∀ u x, (jointOfChannel p Q).pmf (x, u) = w u * (post u).pmf x := by
  classical
  let u₀ : U := Classical.arbitrary U
  let Q : Channel X U := fun x =>
    if hx : 0 < p.pmf x then
      { pmf := fun u => w u * (post u).pmf x / p.pmf x
        nonneg := fun u => div_nonneg (mul_nonneg (hw_nn u) ((post u).nonneg x)) hx.le
        sum_one := by rw [← Finset.sum_div, havg x, div_self hx.ne'] }
    else pointMass u₀
  refine ⟨Q, fun u x => ?_⟩
  change p.pmf x * (Q x).pmf u = w u * (post u).pmf x
  by_cases hx : 0 < p.pmf x
  · dsimp only [Q]; rw [dif_pos hx, mul_div_cancel₀ _ hx.ne']
  · have hx0 : p.pmf x = 0 := le_antisymm (not_lt.mp hx) (p.nonneg x)
    have h0 : w u * (post u).pmf x = 0 := by
      have hle : w u * (post u).pmf x ≤ ∑ u', w u' * (post u').pmf x :=
        Finset.single_le_sum (fun u' _ => mul_nonneg (hw_nn u') ((post u').nonneg x)) (Finset.mem_univ u)
      linarith [havg x, mul_nonneg (hw_nn u) ((post u).nonneg x)]
    rw [hx0, zero_mul, h0]

/-- **Carathéodory cardinality bound for `concaveEnvelope`**:
    For any function `f : ProbDist X → ℝ` and any `p : ProbDist X`, every finite convex
    combination `∑ u, w u * f (post u)` with `∑ u, w u * post u = p` can be replaced by
    a convex combination of at most `Fintype.card X + 1` points achieving at least the same value! -/
theorem caratheodory_simplex_reduce {X U : Type} [Fintype X] [Fintype U]
    (f : ProbDist X → ℝ) (p : ProbDist X)
    (w : U → ℝ) (hw_nn : ∀ u, 0 ≤ w u) (hw_sum : ∑ u, w u = 1)
    (post : U → ProbDist X) (havg : ∀ x, ∑ u, w u * (post u).pmf x = p.pmf x) :
    ∃ (k : ℕ) (_ : k ≤ Fintype.card X + 1) (w' : Fin k → ℝ) (post' : Fin k → ProbDist X),
      (∀ i, 0 ≤ w' i) ∧ (∑ i, w' i = 1) ∧
      (∀ x, ∑ i, w' i * (post' i).pmf x = p.pmf x) ∧
      ∑ u, w u * f (post u) = ∑ i, w' i * f (post' i) := by
  classical
  -- Embed each point `post u` as `(post u).pmf, f (post u)` in `(X → ℝ) × ℝ` — wait:
  -- since `∑ x, (post u).pmf x = 1`, all points lie in an affine hyperplane of `ℝ^|X| × ℝ` of dimension `|X|`!
  -- Actually, even simpler: pick any x₀ : X (exists since p is a ProbDist) and drop coordinate x₀!
  -- Then `(fun x : {x : X // x ≠ x₀} => (post u).pmf x, f (post u))` lives in `E = ({x // x ≠ x₀} → ℝ) × ℝ`,
  -- whose `Module.finrank ℝ E = (|X| - 1) + 1 = |X|`!
  -- By Carathéodory's theorem (`convexHull_eq_union`), any point in `convexHull ℝ S` in `E`
  -- is a convex combination of an affinely independent subset `t ⊆ S` with `t.card ≤ finrank E + 1 = |X| + 1`!
  haveI : Nonempty X := probDist_nonempty p
  let x₀ := Classical.arbitrary X
  let E := ({x : X // x ≠ x₀} → ℝ) × ℝ
  let embed : ProbDist X → E := fun q => (fun x => q.pmf x.1, f q)
  let S : Set E := Set.range (fun u : U => embed (post u))
  let target : E := (fun x => p.pmf x.1, ∑ u, w u * f (post u))
  have htarget_mem : target ∈ convexHull ℝ S := by
    rw [mem_convexHull_iff_exists_fintype]
    refine ⟨U, inferInstance, w, fun u => embed (post u), hw_nn, hw_sum, fun u => ⟨u, rfl⟩, ?_⟩
    apply Prod.ext
    · funext ⟨x, hx⟩
      have h1 : (∑ i : U, w i • embed (post i)).1 ⟨x, hx⟩ = ∑ i : U, w i * (post i).pmf x := by
        rw [Prod.fst_sum, Finset.sum_apply]; rfl
      rw [h1]; exact havg x
    · have h2 : (∑ i : U, w i • embed (post i)).2 = ∑ i : U, w i * f (post i) := by
        rw [Prod.snd_sum]; rfl
      exact h2
  rw [convexHull_eq_union] at htarget_mem
  simp only [Set.mem_iUnion] at htarget_mem
  rcases htarget_mem with ⟨t, ht_sub, ht_ind, ht_mem⟩
  -- t.card ≤ finrank ℝ E + 1 = Fintype.card X + 1
  have hfinrank : Module.finrank ℝ E = Fintype.card X := by
    dsimp only [E]
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_self,
      Fintype.card_subtype_compl, show Fintype.card {x : X // x = x₀} = 1 from Fintype.card_unique]
    have hpos : 1 ≤ Fintype.card X := Fintype.card_pos_iff.mpr ⟨x₀⟩
    omega
  have hcard : t.card ≤ Fintype.card X + 1 := by
    have h1 := ht_ind.card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    exact le_trans h1 (Nat.add_le_add_right (le_trans (Submodule.finrank_le _) hfinrank.le) 1)
  -- Extract convex combination weights on t
  rw [Finset.convexHull_eq] at ht_mem
  rcases ht_mem with ⟨g, hg_nn, hg_sum, hg_eq⟩
  -- Map each element of t back to a ProbDist X (one of the post u)
  have hpre : ∀ e : t, ∃ u : U, embed (post u) = e.1 := fun e => ht_sub e.2
  choose pick hpick using hpre
  let eT : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  have hsum_eT : ∀ (φ : E → ℝ), ∑ i : Fin t.card, φ (eT i).1 = ∑ e ∈ t, φ e := fun φ => by
    rw [← Finset.sum_coe_sort t φ]; exact Fintype.sum_equiv eT _ _ (fun _ => rfl)
  refine ⟨t.card, hcard, fun i => g (eT i).1, fun i => post (pick (eT i)),
    fun i => hg_nn _ (eT i).2, (hsum_eT g).trans hg_sum, ?_, ?_⟩
  · intro x
    have hcoord : ∀ (y : X) (hy : y ≠ x₀), ∑ i : Fin t.card, g (eT i).1 * (post (pick (eT i))).pmf y = p.pmf y := by
      intro y hy
      have hfst := congrFun (congrArg Prod.fst hg_eq) ⟨y, hy⟩
      rw [Finset.centerMass_eq_of_sum_1 _ _ hg_sum, Prod.fst_sum, Finset.sum_apply] at hfst
      change ∑ e ∈ t, g e * e.1 ⟨y, hy⟩ = p.pmf y at hfst
      rw [← hfst, ← hsum_eT (fun e => g e * e.1 ⟨y, hy⟩)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := congrFun (congrArg Prod.fst (hpick (eT i))) ⟨y, hy⟩
      dsimp only [embed] at this; rw [this]
    by_cases hx : x = x₀
    · subst hx
      have hsum_all : ∀ q : ProbDist X, q.pmf x₀ = 1 - ∑ y : {y : X // y ≠ x₀}, q.pmf y.1 := by
        intro q
        have := q.sum_one
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)] at this
        have hsub : ∑ y ∈ Finset.univ.erase x₀, q.pmf y = ∑ y : {y : X // y ≠ x₀}, q.pmf y.1 := by
          refine Finset.sum_bij (fun y hy => ⟨y, Finset.ne_of_mem_erase hy⟩)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun ⟨y, hy⟩ _ => ⟨y, Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩, rfl⟩) (fun _ _ => rfl)
        linarith
      rw [hsum_all p]
      simp_rw [hsum_all (post (pick (eT _))), mul_sub, mul_one, Finset.sum_sub_distrib, (hsum_eT g).trans hg_sum]
      congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ⟨y, hy⟩ _ => hcoord y hy
    · exact hcoord x hx
  · have hsnd := congrArg Prod.snd hg_eq
    rw [Finset.centerMass_eq_of_sum_1 _ _ hg_sum, Prod.snd_sum] at hsnd
    change ∑ e ∈ t, g e * e.2 = ∑ u, w u * f (post u) at hsnd
    rw [← hsnd, ← hsum_eT (fun e => g e * e.2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg Prod.snd (hpick (eT i))
    dsimp only [embed] at this; rw [this]

end InfoTheory.PaperProofs.FourSourceEntropyBinning
