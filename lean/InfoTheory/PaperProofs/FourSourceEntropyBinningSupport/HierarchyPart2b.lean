import InfoTheory.Known.Entropy
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Defs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BasicHelpers
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ParallelBinning
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConverseTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BinningClosure
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart1
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart1b
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.DegradedPart2c

/-!
# Theorem 3 (`thm:hierarchy`), Parts (c) & (d): Product-Erasure & Factor-of-Two Separations

This file proves:
1. **Theorem 3(c) (`hierarchy_part_c`)**: Product-erasure separation
   `conv ⋃_m R_m(P) ⊊ clconv (R_par^det(P) ∪ ⋃_m R_m(P)) ⊆ E(P)` on `X = (A, B)` fair bits,
   `Y₁ = (E_q(A), E_q(B))`, `Y₂ = B`, `Y₃ = A`, `w = ![0, b₁, -1, -1]` (`q ∈ (0, 1)`, `b₁ ≥ 2`),
   including the explicit `(q = 1/2, b₁ = 2)` values `5` vs `9/2`.
2. **Theorem 3(d) (`hierarchy_part_d`)**: Factor-of-two separation
   `clconv (R_par^det(P) ∪ ⋃_m R_m(P)) ⊊ clconv R_par^stoch(P) ⊆ E(P)` on `X = (A, B)` fair bits,
   `Y₁ = (E_q(A), E_q(B))` (`q = 249/1000`), `Y₂ = B_{1/2}(B)`, `Y₃ = B_{1/2}(A)`, `w = ![0, 2, -1, -1]`:
   (i) `s_P(w) = c + 2 d` attained in `RparStoch P`, with `2 d ≥ 1.15 × 10⁻⁵`;
   (ii) `sup_{conv ⋃_m R_m} w · v = c + d` (attained in `R₁(P)`);
   (iii) `sup_{RparDet} w · v = c`.
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.FourSourceEntropyCharacterization

namespace InfoTheory.PaperProofs.FourSourceEntropyBinning

private lemma probDist_prod_fst_local {α β : Type} [Fintype α] [Fintype β]
    (p : ProbDist α) (q : ProbDist β) : (p.prod q).fst = p := by
  apply ProbDist.ext_pmf; funext a
  change ∑ b : β, p.pmf a * q.pmf b = p.pmf a
  rw [← Finset.mul_sum, q.sum_one, mul_one]

private lemma probDist_prod_snd_local {α β : Type} [Fintype α] [Fintype β]
    (p : ProbDist α) (q : ProbDist β) : (p.prod q).snd = q := by
  apply ProbDist.ext_pmf; funext b
  change ∑ a : α, p.pmf a * q.pmf b = q.pmf b
  rw [← Finset.sum_mul, p.sum_one, one_mul]

private lemma mutualInfo_map_snd_le_local {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : β → γ) :
    mutualInfo (P.map (fun p => (p.1, f p.2))) ≤ mutualInfo P := by
  rw [mutualInfo_eq_shannon_sub_cond', mutualInfo_eq_shannon_sub_cond']
  have hfst : (P.map (fun p => (p.1, f p.2))).fst = P.fst := by
    rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; exact (fst_eq_map P).symm
  rw [hfst]
  have hce := condEntropy_le_of_factor P Prod.fst Prod.snd f
  have hPid : P.map (fun p : α × β => (p.1, p.2)) = P := by
    apply ProbDist.ext_pmf; funext ⟨a, b⟩; dsimp only [ProbDist.map]
    rw [Finset.sum_eq_single (a, b)]
    · simp
    · intro p _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hPid] at hce
  linarith

private lemma shannonEntropy_congr_type {α β : Type} [instα : Fintype α] [instβ : Fintype β]
    (h : α = β) (p : @ProbDist α instα) (q : @ProbDist β instβ)
    (hpmf : ∀ a, p.pmf a = q.pmf (h ▸ a)) : shannonEntropy p = shannonEntropy q := by
  subst h
  have hinst : instα = instβ := Subsingleton.elim _ _
  subst hinst
  have hpq : p = q := ProbDist.ext_pmf (funext hpmf)
  subst hpq
  rfl

private lemma mi_sub_le_condEntropy {Ω α β γ : Type} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist Ω) (F : Ω → α) (A : Ω → β) (E : Ω → γ) :
    mutualInfo (P.map (fun ω => (F ω, A ω))) - mutualInfo (P.map (fun ω => (F ω, E ω))) ≤
      condEntropy (P.map (fun ω => (A ω, E ω))) := by
  have h1 : mutualInfo (P.map (fun ω => (F ω, A ω))) ≤
      mutualInfo (P.map (fun ω => (F ω, (E ω, A ω)))) := by
    have := mutualInfo_map_snd_le_local (P.map (fun ω => (F ω, (E ω, A ω)))) Prod.snd
    rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
  have hmi : ∀ {δ : Type} [Fintype δ] (g : Ω → δ),
      mutualInfo (P.map (fun ω => (F ω, g ω))) =
      shannonEntropy (P.map g) - condEntropy (P.map (fun ω => (g ω, F ω))) := fun g => by
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
    have hsw : (P.map (fun ω => (F ω, g ω))).map Prod.swap = P.map (fun ω => (g ω, F ω)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hsw, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have hcr := condEntropy_chain_rule P E A F
  have hH_EA : shannonEntropy (P.map (fun ω => (E ω, A ω))) - shannonEntropy (P.map E) =
      condEntropy (P.map (fun ω => (A ω, E ω))) := by
    unfold condEntropy
    have hs := InfoTheory.Bridge.shannonEntropy_map_injective (P.map (fun ω => (A ω, E ω)))
      (f := Prod.swap) (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
    rw [InfoTheory.Bridge.map_comp_eq] at hs
    have hsd : (P.map (fun ω => (A ω, E ω))).snd = P.map E := by
      rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hsd]; change shannonEntropy (P.map (Prod.swap ∘ fun ω => (A ω, E ω))) - _ = _; rw [hs]
  have hnn := condEntropy_nonneg (P.map (fun ω => (A ω, (E ω, F ω))))
  rw [hmi (fun ω => (E ω, A ω))] at h1
  rw [hmi E]
  linarith

private lemma condEntropy_erasure_unif {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    condEntropy (jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0.le hq1.le)) = 1 - q := by
  classical
  have hH_bool : shannonEntropy (ProbDist.uniform (α := Bool)) = 1 := by
    unfold shannonEntropy ProbDist.uniform negPLogP log2
    rw [Fintype.sum_bool]
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    norm_num; rw [hlog12]; field_simp [hlog2_ne]; ring
  obtain ⟨sl, hsl, hce⟩ := condEntropy_eq_sum_slice_joint
    (jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0.le hq1.le))
  rw [hce]
  change ∑ y : Option Bool, (jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0.le hq1.le)).snd.pmf y * shannonEntropy (sl y) = 1 - q
  rw [Fintype.sum_option]
  have hsnd_none : (jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0.le hq1.le)).snd.pmf none = 1 - q := by
    change ∑ x : Bool, (ProbDist.uniform (α := Bool)).pmf x * (erasureChannel q hq0.le hq1.le x).pmf none = 1 - q
    simp [ProbDist.uniform, erasureChannel, Fintype.sum_bool]
  have hsnd_some : ∀ b : Bool, (jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0.le hq1.le)).snd.pmf (some b) = q / 2 := by
    intro b; change ∑ x : Bool, (ProbDist.uniform (α := Bool)).pmf x * (erasureChannel q hq0.le hq1.le x).pmf (some b) = q / 2
    rw [Fintype.sum_bool]; cases b <;> simp [ProbDist.uniform, erasureChannel] <;> ring
  have hsl_none : sl none = ProbDist.uniform (α := Bool) := by
    apply ProbDist.ext_pmf; funext x
    rw [hsl none x (by rw [hsnd_none]; linarith), hsnd_none]
    change (1 / 2 : ℝ) * (1 - q) / (1 - q) = 1 / 2
    field_simp [(sub_pos.mpr hq1).ne']
  have hsl_some : ∀ b : Bool, sl (some b) = pointMass b := by
    intro b; apply ProbDist.ext_pmf; funext x
    rw [hsl (some b) x (by rw [hsnd_some]; positivity), hsnd_some]
    dsimp only [jointOfChannel, ProbDist.uniform, erasureChannel, pointMass]
    norm_num [Fintype.card_bool]
    by_cases h : x = b
    · subst h; simp; field_simp [hq0.ne']
    · simp [h, Ne.symm h]
  have hH_pm : ∀ b : Bool, shannonEntropy (pointMass b) = 0 := fun b => by
    unfold shannonEntropy pointMass negPLogP log2; rw [Fintype.sum_bool]; cases b <;> simp
  rw [hsnd_none, hsl_none, hH_bool, mul_one]
  simp_rw [hsnd_some, hsl_some, hH_pm, mul_zero, Finset.sum_const_zero, add_zero]

/-! ### 1. Shared Helper: Product Erasure Channel Mutual Information Lower Bound -/

/-- Entropy after independent erasures of two binary coordinates, by the four mask outcomes. -/
private lemma prod_erasure_entropy {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (p : ProbDist (Bool × Bool)) :
    let W1 : Channel (Bool × Bool) (Option Bool × Option Bool) := fun ab =>
      (erasureChannel q hq0 hq1 ab.1).prod (erasureChannel q hq0 hq1 ab.2)
    shannonEntropy (pushforward p W1) =
      2 * binaryEntropy q + q ^ 2 * shannonEntropy p +
        q * (1 - q) * (shannonEntropy p.fst + shannonEntropy p.snd) := by
  intro W1
  classical
  -- Expand sum over Option Bool × Option Bool into the 4 erasure-mask cases!
  unfold shannonEntropy
  rw [Fintype.sum_prod_type, Fintype.sum_option]
  have hnone_none : (pushforward p W1).pmf (none, none) = (1 - q) ^ 2 := by
    dsimp only [pushforward, jointOfChannel, ProbDist.snd, W1, ProbDist.prod, erasureChannel]
    simp only [← Finset.sum_mul, p.sum_one, one_mul]; ring
  have hnone_some : ∀ b : Bool, (pushforward p W1).pmf (none, some b) = (1 - q) * q * p.snd.pmf b := by
    intro b; dsimp only [pushforward, jointOfChannel, ProbDist.snd, W1, ProbDist.prod, erasureChannel]
    rw [Fintype.sum_prod_type]
    change ∑ a : Bool, ∑ b' : Bool, p.pmf (a, b') * ((1 - q) * (if b = b' then q else 0)) = _
    have h1 : ∀ a : Bool, ∑ b' : Bool, p.pmf (a, b') * ((1 - q) * (if b = b' then q else 0)) =
        (1 - q) * q * p.pmf (a, b) := fun a => by
      rw [Finset.sum_eq_single b]
      · simp; ring
      · intro b' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1, ← Finset.mul_sum]
  have hsome_none : ∀ a : Bool, (pushforward p W1).pmf (some a, none) = q * (1 - q) * p.fst.pmf a := by
    intro a; dsimp only [pushforward, jointOfChannel, ProbDist.snd, W1, ProbDist.prod, erasureChannel]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · simp only [↓reduceIte]
      have h1 : ∑ b : Bool, p.pmf (a, b) * (q * (1 - q)) = q * (1 - q) * ∑ b : Bool, p.pmf (a, b) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [h1]; rfl
    · intro a' _ hne; exact Finset.sum_eq_zero fun b _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsome_some : ∀ a b : Bool, (pushforward p W1).pmf (some a, some b) = q ^ 2 * p.pmf (a, b) := by
    intro a b; dsimp only [pushforward, jointOfChannel, ProbDist.snd, W1, ProbDist.prod, erasureChannel]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp; ring
      · intro b' _ hne; simp [hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro a' _ hne; exact Finset.sum_eq_zero fun b' _ => by simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hneg_mul : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → negPLogP (x * y) = x * negPLogP y + y * negPLogP x := by
    intro x y hx hy
    unfold negPLogP log2
    by_cases hx0 : x ≤ 0
    · have : x = 0 := le_antisymm hx0 hx; simp [this]
    · by_cases hy0 : y ≤ 0
      · have : y = 0 := le_antisymm hy0 hy; simp [this]
      · have hxp : 0 < x := lt_of_not_ge hx0; have hyp : 0 < y := lt_of_not_ge hy0
        rw [if_neg (not_le.mpr (mul_pos hxp hyp)), if_neg hx0, if_neg hy0, Real.log_mul hxp.ne' hyp.ne']; ring
  have hterm_none : ∑ y2 : Option Bool, negPLogP ((pushforward p W1).pmf (none, y2)) =
      negPLogP ((1 - q) ^ 2) + (1 - q) * q * (∑ b : Bool, negPLogP (p.snd.pmf b)) + negPLogP ((1 - q) * q) := by
    rw [Fintype.sum_option, hnone_none]
    simp_rw [hnone_some, hneg_mul ((1 - q) * q) _ (mul_nonneg (sub_nonneg.mpr hq1) hq0) (p.snd.nonneg _),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, p.snd.sum_one, one_mul]
    ring
  have hterm_some : ∑ a : Bool, ∑ y2 : Option Bool, negPLogP ((pushforward p W1).pmf (some a, y2)) =
      q * (1 - q) * (∑ a : Bool, negPLogP (p.fst.pmf a)) + negPLogP (q * (1 - q)) +
      q ^ 2 * (∑ ab : Bool × Bool, negPLogP (p.pmf ab)) + negPLogP (q ^ 2) := by
    simp_rw [Fintype.sum_option, Finset.sum_add_distrib, hsome_none, hsome_some,
      hneg_mul (q * (1 - q)) _ (mul_nonneg hq0 (sub_nonneg.mpr hq1)) (p.fst.nonneg _),
      hneg_mul (q ^ 2) _ (sq_nonneg q) (p.nonneg _),
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, p.fst.sum_one, one_mul]
    have hsum_ab : ∑ a : Bool, ∑ b : Bool, negPLogP (p.pmf (a, b)) = ∑ ab : Bool × Bool, negPLogP (p.pmf ab) :=
      (Fintype.sum_prod_type (fun ab : Bool × Bool => negPLogP (p.pmf ab))).symm
    have hsum_p : ∑ a : Bool, ∑ b : Bool, p.pmf (a, b) = 1 := by
      rw [← Fintype.sum_prod_type]; exact p.sum_one
    rw [hsum_ab, hsum_p, one_mul]; ring
  rw [hterm_none, hterm_some]
  -- Simplify mask entropy: negPLogP ((1-q)^2) + 2 * negPLogP (q*(1-q)) + negPLogP (q^2) = 2 * binaryEntropy q!
  have hmask : negPLogP ((1 - q) ^ 2) + negPLogP ((1 - q) * q) + negPLogP (q * (1 - q)) + negPLogP (q ^ 2) =
      2 * binaryEntropy q := by
    have h1 : negPLogP ((1 - q) ^ 2) = 2 * (1 - q) * negPLogP (1 - q) := by
      rw [sq, hneg_mul (1 - q) (1 - q) (sub_nonneg.mpr hq1) (sub_nonneg.mpr hq1)]; ring
    have h2 : negPLogP (q ^ 2) = 2 * q * negPLogP q := by
      rw [sq, hneg_mul q q hq0 hq0]; ring
    have h3 : negPLogP (q * (1 - q)) = q * negPLogP (1 - q) + (1 - q) * negPLogP q :=
      hneg_mul q (1 - q) hq0 (sub_nonneg.mpr hq1)
    have h4 : negPLogP ((1 - q) * q) = negPLogP (q * (1 - q)) := by rw [mul_comm]
    unfold binaryEntropy; rw [h1, h2, h4, h3]; ring
  linarith

/-- For two independent fair bits `(A, B)` and independent erasures `Y₁ = (E_q(A), E_q(B))`,
    any auxiliary `U - (A, B) - Y₁` satisfies `I(U; Y₁) ≥ q * (I(U; A) + I(U; B))`. -/
lemma prod_erasure_mi_ge {U : Type} [Fintype U]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (Q : Channel (Bool × Bool) U) :
    let W1 : Channel (Bool × Bool) (Option Bool × Option Bool) :=
      fun ab => (erasureChannel q hq0 hq1 ab.1).prod (erasureChannel q hq0 hq1 ab.2)
    let P : ProbDist ((Bool × Bool) × (Option Bool × Option Bool)) :=
      jointOfChannel (ProbDist.uniform (α := Bool × Bool)) W1
    let J : ProbDist (U × (Bool × Bool) × (Option Bool × Option Bool)) :=
      { pmf := fun t => P.pmf (t.2.1, t.2.2) * (Q t.2.1).pmf t.1
        nonneg := fun t => mul_nonneg (P.nonneg _) ((Q _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (Q _).sum_one, mul_one]; exact P.sum_one }
    q * (mutualInfo (J.map (fun t => (t.1, t.2.1.1))) +
         mutualInfo (J.map (fun t => (t.1, t.2.1.2)))) ≤
      mutualInfo (J.map (fun t => (t.1, t.2.2))) := by
  intro W1 P J
  classical
  have hH_prod_er : ∀ p : ProbDist (Bool × Bool), _ := prod_erasure_entropy hq0 hq1
  -- Step 2: Apply to J: I(U; Y₁) = q^2 * I(U; A, B) + q(1-q) * (I(U; A) + I(U; B))
  -- and since A ⊥ B, I(U; A, B) ≥ I(U; A) + I(U; B)!
  have hAB_indep : ∀ p : ProbDist (Bool × Bool),
      shannonEntropy p ≤ shannonEntropy p.fst + shannonEntropy p.snd := fun p => by
    have h := InfoTheory.Bridge.mutualInfo_nonneg p
    rw [mutualInfo_eq_shannon_sub_cond'] at h
    unfold condEntropy at h; linarith
  -- At uniform (A, B), H(A, B) = H(A) + H(B) = 2!
  have hH_unif : shannonEntropy (ProbDist.uniform (α := Bool × Bool)) =
      shannonEntropy (ProbDist.uniform (α := Bool × Bool)).fst +
      shannonEntropy (ProbDist.uniform (α := Bool × Bool)).snd := by
    have hprod : ProbDist.uniform (α := Bool × Bool) =
        (ProbDist.uniform (α := Bool)).prod (ProbDist.uniform (α := Bool)) := by
      apply ProbDist.ext_pmf; funext ⟨a, b⟩
      dsimp only [ProbDist.uniform, ProbDist.prod]; simp; norm_num
    rw [hprod, InfoTheory.Bridge.shannonEntropy_prod, probDist_prod_fst_local, probDist_prod_snd_local]
  -- Slice J on U!
  obtain ⟨slX, hslX, hceX⟩ := condEntropy_eq_sum_slice_joint (J.map (fun t => (t.2.1, t.1)))
  obtain ⟨slY, hslY, hceY⟩ := condEntropy_eq_sum_slice_joint (J.map (fun t => (t.2.2, t.1)))
  obtain ⟨slA, hslA, hceA⟩ := condEntropy_eq_sum_slice_joint (J.map (fun t => (t.2.1.1, t.1)))
  obtain ⟨slB, hslB, hceB⟩ := condEntropy_eq_sum_slice_joint (J.map (fun t => (t.2.1.2, t.1)))
  have hsnd_all : ∀ {β : Type} [Fintype β] (g : U × (Bool × Bool) × (Option Bool × Option Bool) → β),
      (J.map (fun t => (g t, t.1))).snd = J.map Prod.fst := fun g => by
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  -- For every u with P(u) > 0: slY u = pushforward (slX u) W1, slA u = (slX u).fst, slB u = (slX u).snd!
  have hce_rel : condEntropy (J.map (fun t => (t.2.2, t.1))) =
      2 * binaryEntropy q + q ^ 2 * condEntropy (J.map (fun t => (t.2.1, t.1))) +
        q * (1 - q) * (condEntropy (J.map (fun t => (t.2.1.1, t.1))) +
                       condEntropy (J.map (fun t => (t.2.1.2, t.1)))) := by
    rw [hceY, hceX, hceA, hceB, hsnd_all, hsnd_all, hsnd_all, hsnd_all]
    have hpt : ∀ u : U, (J.map Prod.fst).pmf u * shannonEntropy (slY u) =
        (J.map Prod.fst).pmf u * (2 * binaryEntropy q + q ^ 2 * shannonEntropy (slX u) +
          q * (1 - q) * (shannonEntropy (slA u) + shannonEntropy (slB u))) := by
      intro u
      by_cases hu : 0 < (J.map Prod.fst).pmf u
      · congr 1
        have hY_eq : slY u = pushforward (slX u) W1 := by
          apply ProbDist.ext_pmf; funext y
          rw [hslY u y (by rw [hsnd_all]; exact hu), hsnd_all]
          dsimp only [pushforward, jointOfChannel, ProbDist.snd]
          simp_rw [hslX u _ (by rw [hsnd_all]; exact hu), hsnd_all, div_mul_eq_mul_div, ← Finset.sum_div]
          congr 1
          change (J.map (fun t => (t.2.2, t.1))).pmf (y, u) =
            ∑ x : Bool × Bool, (J.map (fun t => (t.2.1, t.1))).pmf (x, u) * (W1 x).pmf y
          dsimp only [ProbDist.map]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · rw [Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single y]
            · simp only [↓reduceIte]
              rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_eq_single u]
              · rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_eq_single x]
                · simp only [↓reduceIte, ← Finset.sum_mul]
                  dsimp only [J, P, jointOfChannel]
                  have hsum1 : ∑ y' : Option Bool × Option Bool, (ProbDist.uniform (α := Bool × Bool)).pmf x * (W1 x).pmf y' * (Q x).pmf u =
                      (ProbDist.uniform (α := Bool × Bool)).pmf x * (Q x).pmf u := by
                    have : ∀ y', (ProbDist.uniform (α := Bool × Bool)).pmf x * (W1 x).pmf y' * (Q x).pmf u =
                        ((ProbDist.uniform (α := Bool × Bool)).pmf x * (Q x).pmf u) * (W1 x).pmf y' := fun _ => by ring
                    simp_rw [this]; rw [← Finset.mul_sum, (W1 x).sum_one, mul_one]
                  rw [hsum1]; ring
                · intro x' _ hne; rw [Finset.sum_eq_zero fun _ _ => by simp [hne], zero_mul]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u' _ hne; rw [Fintype.sum_prod_type, Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne], zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro y' _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hA_eq : slA u = (slX u).fst := by
          apply ProbDist.ext_pmf; funext a
          rw [hslA u a (by rw [hsnd_all]; exact hu), hsnd_all]
          change _ = ∑ b : Bool, (slX u).pmf (a, b)
          simp_rw [hslX u _ (by rw [hsnd_all]; exact hu), hsnd_all, ← Finset.sum_div]
          congr 1; simp only [ProbDist.map, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single u]
          · rw [Finset.sum_eq_single a]
            · refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_eq_single u]
              · rw [Finset.sum_eq_single a]
                · rw [Finset.sum_eq_single b]
                  · simp
                  · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hB_eq : slB u = (slX u).snd := by
          apply ProbDist.ext_pmf; funext b
          rw [hslB u b (by rw [hsnd_all]; exact hu), hsnd_all]
          change _ = ∑ a : Bool, (slX u).pmf (a, b)
          simp_rw [hslX u _ (by rw [hsnd_all]; exact hu), hsnd_all, ← Finset.sum_div]
          congr 1; simp only [ProbDist.map, Fintype.sum_prod_type]
          rw [Finset.sum_eq_single u]
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single u]
              · rw [Finset.sum_eq_single a]
                · rw [Finset.sum_eq_single b]
                  · simp
                  · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
                  Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hY_eq, hA_eq, hB_eq, hH_prod_er]
      · have hu0 : (J.map Prod.fst).pmf u = 0 := le_antisymm (not_lt.mp hu) ((J.map Prod.fst).nonneg u)
        simp [hu0]
    simp_rw [hpt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, (J.map Prod.fst).sum_one, one_mul]
    have h1 : ∑ u : U, (J.map Prod.fst).pmf u * (q ^ 2 * shannonEntropy (slX u)) =
        q ^ 2 * ∑ u : U, (J.map Prod.fst).pmf u * shannonEntropy (slX u) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    have h2A : ∑ u : U, (J.map Prod.fst).pmf u * (q * (1 - q) * shannonEntropy (slA u)) =
        q * (1 - q) * ∑ u : U, (J.map Prod.fst).pmf u * shannonEntropy (slA u) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    have h2B : ∑ u : U, (J.map Prod.fst).pmf u * (q * (1 - q) * shannonEntropy (slB u)) =
        q * (1 - q) * ∑ u : U, (J.map Prod.fst).pmf u * shannonEntropy (slB u) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
    rw [h1, h2A, h2B]
  -- Also H(Y₁) = 2 h₂(q) + q^2 H(A, B) + q(1-q)(H(A) + H(B))!
  have hHY1 : shannonEntropy (J.map (fun t => t.2.2)) =
      2 * binaryEntropy q + q ^ 2 * shannonEntropy (J.map (fun t => t.2.1)) +
        q * (1 - q) * (shannonEntropy (J.map (fun t => t.2.1.1)) +
                       shannonEntropy (J.map (fun t => t.2.1.2))) := by
    have hmX : J.map (fun t => t.2.1) = ProbDist.uniform (α := Bool × Bool) := by
      apply ProbDist.ext_pmf; funext x
      dsimp only [ProbDist.map, J, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        have : ∀ y, ∑ u : U, P.pmf (x, y) * (Q x).pmf u =
            (ProbDist.uniform (α := Bool × Bool)).pmf x * (W1 x).pmf y := fun y => by
          rw [← Finset.mul_sum, (Q x).sum_one, mul_one]; rfl
        rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.mul_sum, (W1 x).sum_one, mul_one]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmY : J.map (fun t => t.2.2) = pushforward (ProbDist.uniform (α := Bool × Bool)) W1 := by
      apply ProbDist.ext_pmf; funext y
      dsimp only [ProbDist.map, pushforward, J, jointOfChannel, ProbDist.snd]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single y]
      · simp only [↓reduceIte, ← Finset.mul_sum, (Q x).sum_one, mul_one]; rfl
      · intro y' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmA : J.map (fun t => t.2.1.1) = (ProbDist.uniform (α := Bool × Bool)).fst := by
      rw [fst_eq_map, ← hmX, InfoTheory.Bridge.map_comp_eq]; rfl
    have hmB : J.map (fun t => t.2.1.2) = (ProbDist.uniform (α := Bool × Bool)).snd := by
      rw [snd_eq_map, ← hmX, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hmY, hmX, hmA, hmB, hH_prod_er]
  -- Finally, subadditivity H(A, B | U) ≤ H(A | U) + H(B | U) + H(A, B) = H(A) + H(B) gives I(U; A, B) ≥ I(U; A) + I(U; B)!
  have hsubadd : condEntropy (J.map (fun t => (t.2.1, t.1))) ≤
      condEntropy (J.map (fun t => (t.2.1.1, t.1))) + condEntropy (J.map (fun t => (t.2.1.2, t.1))) := by
    have hmap : J.map (fun t => (t.2.1, t.1)) = J.map (fun t => ((t.2.1.1, t.2.1.2), t.1)) := rfl
    rw [hmap, condEntropy_chain_rule J (fun t => t.2.1.1) (fun t => t.2.1.2) (fun t => t.1)]
    have h2 := condEntropy_mono_right J (fun t => t.2.1.2) (fun t => t.2.1.1) (fun t => t.1)
    linarith
  -- Convert all mutualInfo to H - condEntropy!
  have hmi : ∀ {β : Type} [Fintype β] (g : U × (Bool × Bool) × (Option Bool × Option Bool) → β),
      mutualInfo (J.map (fun t => (t.1, g t))) =
      shannonEntropy (J.map g) - condEntropy (J.map (fun t => (g t, t.1))) := fun g => by
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
    have hsw : (J.map (fun t => (t.1, g t))).map Prod.swap = J.map (fun t => (g t, t.1)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hsw, fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
  have hH_split : shannonEntropy (J.map (fun t => t.2.1)) =
      shannonEntropy (J.map (fun t => t.2.1.1)) + shannonEntropy (J.map (fun t => t.2.1.2)) := by
    have hmX : J.map (fun t => t.2.1) = ProbDist.uniform (α := Bool × Bool) := by
      apply ProbDist.ext_pmf; funext x
      dsimp only [ProbDist.map, J, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · simp only [↓reduceIte]
        have : ∀ y, ∑ u : U, P.pmf (x, y) * (Q x).pmf u =
            (ProbDist.uniform (α := Bool × Bool)).pmf x * (W1 x).pmf y := fun y => by
          rw [← Finset.mul_sum, (Q x).sum_one, mul_one]; rfl
        rw [Finset.sum_congr rfl (fun y _ => this y), ← Finset.mul_sum, (W1 x).sum_one, mul_one]
      · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmA : J.map (fun t => t.2.1.1) = (ProbDist.uniform (α := Bool × Bool)).fst := by
      rw [fst_eq_map, ← hmX, InfoTheory.Bridge.map_comp_eq]; rfl
    have hmB : J.map (fun t => t.2.1.2) = (ProbDist.uniform (α := Bool × Bool)).snd := by
      rw [snd_eq_map, ← hmX, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hmX, hmA, hmB, hH_unif]
  rw [hmi (fun t => t.2.2), hmi (fun t => t.2.1.1), hmi (fun t => t.2.1.2), hHY1, hce_rel, hH_split]
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  nlinarith

/-! ### 2. Analytic Inequalities for Theorem 3(d): `J(z/2)` vs `J(z)` -/

/-- Strong data processing for `B_{1/2}`: `Jfunc (z / 2) ≤ (1 / 4) * Jfunc z` for all `z ∈ [0, 1]`. -/
lemma Jfunc_half_le_quarter {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Jfunc (z / 2) ≤ (1 / 4 : ℝ) * Jfunc z := by
  let g : ℝ → ℝ := fun u => (1 / 4 : ℝ) * Jfunc u - Jfunc (u / 2)
  have hJ0 : Jfunc 0 = 0 := by
    unfold Jfunc binaryEntropy negPLogP log2
    have h12 : ¬ ((1 : ℝ) / 2 ≤ 0) := by norm_num
    have h12' : ¬ (1 - (1 : ℝ) / 2 ≤ 0) := by norm_num
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    norm_num [h12, h12']
    rw [one_div, Real.log_inv]; field_simp [hlog2_ne]; ring
  have hg0 : g 0 = 0 := by simp [g, hJ0]
  suffices h : g 0 ≤ g z by dsimp only [g] at h; linarith [hg0, h]
  have hcont : ContinuousOn g (Set.Icc 0 z) :=
    ((Jfunc_continuous.const_mul (1 / 4 : ℝ)).sub (Jfunc_continuous.comp (continuous_id.div_const 2))).continuousOn
  -- Derivative of g(u) on (0, 1) is ((1/4) atanh(u) - (1/2) atanh(u/2)) / ln 2 ≥ 0
  -- since atanh''(t) = 2t / (1 - t^2)^2 ≥ 0 on [0, 1) and atanh(0) = 0, so atanh(u/2) ≤ (1/2) atanh(u)!
  have hatanh_half : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 2 * myAtanh (u / 2) ≤ myAtanh u := by
    intro u ⟨hu0, hu1⟩
    let k : ℝ → ℝ := fun t => myAtanh t - 2 * myAtanh (t / 2)
    have hk0 : k 0 = 0 := by simp [k, myAtanh_zero]
    suffices h : k 0 ≤ k u by dsimp only [k] at h hk0; linarith [hk0, h]
    have hk_cont : ContinuousOn k (Set.Icc 0 u) := by
      have hcA : ContinuousOn myAtanh (Set.Icc 0 u) :=
        (((continuousOn_const (c := (1 : ℝ)).add continuousOn_id).div
          (continuousOn_const (c := (1 : ℝ)).sub continuousOn_id) (fun t ht => by dsimp; linarith [ht.2, hu1])).log
          (fun t ht => ne_of_gt (div_pos (by dsimp; linarith [ht.1]) (by dsimp; linarith [ht.2, hu1])))).const_mul _
      have hcA2 : ContinuousOn (fun t => myAtanh (t / 2)) (Set.Icc 0 u) :=
        hcA.comp (continuous_id.div_const 2).continuousOn (fun t ht => ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩)
      exact hcA.sub (hcA2.const_mul 2)
    exact monotoneOn_of_deriv_nonneg (convex_Icc 0 u) hk_cont
      (fun t ht => by
        have ht' : t ∈ Set.Ioo 0 u := by simpa [interior_Icc] using ht
        have ht1 : t < 1 := lt_trans ht'.2 hu1
        have d1 := myAtanh_deriv (by linarith [ht'.1]) ht1
        have dh : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by simpa using (hasDerivAt_id t).div_const 2
        have d2 : HasDerivAt (fun x => 2 * myAtanh (x / 2)) (2 * (1 / (1 - (t / 2) ^ 2) * (1 / 2))) t :=
          ((myAtanh_deriv (by linarith [ht'.1]) (by linarith)).comp t dh).const_mul 2
        exact (d1.sub d2).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' : t ∈ Set.Ioo 0 u := by simpa [interior_Icc] using ht
        have ht1 : t < 1 := lt_trans ht'.2 hu1
        have d1 := myAtanh_deriv (by linarith [ht'.1]) ht1
        have dh : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by simpa using (hasDerivAt_id t).div_const 2
        have d2 : HasDerivAt (fun x => 2 * myAtanh (x / 2)) (2 * (1 / (1 - (t / 2) ^ 2) * (1 / 2))) t :=
          ((myAtanh_deriv (by linarith [ht'.1]) (by linarith)).comp t dh).const_mul 2
        have hd : deriv k t = 1 / (1 - t ^ 2) - 2 * (1 / (1 - (t / 2) ^ 2) * (1 / 2)) := (d1.sub d2).deriv
        rw [hd, show 2 * (1 / (1 - (t / 2) ^ 2) * (1 / 2)) = 1 / (1 - (t / 2) ^ 2) by ring, sub_nonneg]
        exact one_div_le_one_div_of_le (by nlinarith [ht'.1, ht1]) (by nlinarith [ht'.1, ht1]))
      (Set.left_mem_Icc.mpr hu0.le) (Set.right_mem_Icc.mpr hu0.le) hu0.le
  exact monotoneOn_of_deriv_nonneg (convex_Icc 0 z) hcont
    (fun u hu => by
      have hu' : u ∈ Set.Ioo 0 z := by simpa [interior_Icc] using hu
      have hu1 : u < 1 := lt_of_lt_of_le hu'.2 hz1
      have d1 := (Jfunc_hasDerivAt (by linarith [hu'.1]) hu1).const_mul (1 / 4 : ℝ)
      have dh : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := by simpa using (hasDerivAt_id u).div_const 2
      have d2 : HasDerivAt (fun x => Jfunc (x / 2)) ((myAtanh (u / 2) / Real.log 2) * (1 / 2)) u :=
        (Jfunc_hasDerivAt (by linarith [hu'.1]) (by linarith)).comp u dh
      exact (d1.sub d2).differentiableAt.differentiableWithinAt)
    (fun u hu => by
      have hu' : u ∈ Set.Ioo 0 z := by simpa [interior_Icc] using hu
      have hu1 : u < 1 := lt_of_lt_of_le hu'.2 hz1
      have d1 := (Jfunc_hasDerivAt (by linarith [hu'.1]) hu1).const_mul (1 / 4 : ℝ)
      have dh : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) u := by simpa using (hasDerivAt_id u).div_const 2
      have d2 : HasDerivAt (fun x => Jfunc (x / 2)) ((myAtanh (u / 2) / Real.log 2) * (1 / 2)) u :=
        (Jfunc_hasDerivAt (by linarith [hu'.1]) (by linarith)).comp u dh
      have hd : deriv g u = (1 / 4 : ℝ) * (myAtanh u / Real.log 2) - (myAtanh (u / 2) / Real.log 2) * (1 / 2) :=
        (d1.sub d2).deriv
      rw [hd]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hh := hatanh_half u ⟨hu'.1, hu1⟩
      have hrew : (1 / 4 : ℝ) * (myAtanh u / Real.log 2) - (myAtanh (u / 2) / Real.log 2) * (1 / 2) =
          (myAtanh u - 2 * myAtanh (u / 2)) / (4 * Real.log 2) := by ring
      rw [hrew]; exact div_nonneg (by linarith) (by positivity))
    (Set.left_mem_Icc.mpr hz0) (Set.right_mem_Icc.mpr hz0) hz0

/-- Certified lower bound `2 * (Jfunc (1 / 16) - (249 / 1000) * Jfunc (1 / 8)) ≥ 115 / 10000000`
    (certifying `2 d ≥ 1.15 × 10⁻⁵` in Theorem 3(d)(i)). -/
lemma hierarchy_part_d_2d_lower :
    (115 / 10000000 : ℝ) ≤ 2 * (Jfunc (1 / 16) - (249 / 1000 : ℝ) * Jfunc (1 / 8)) := by
  -- Express Jfunc z = (1/(2 ln 2)) * (log(1 - z^2) + z * log((1+z)/(1-z)))!
  -- Actually simpler: for z ∈ (0, 1),
  -- Jfunc z = (1/2) * ((1+z) log2(1+z) + (1-z) log2(1-z))
  --         = (1/(2 ln 2)) * (z * log((1+z)/(1-z)) + log(1 - z^2))!
  -- And log(1 - z^2) = -log((1 + t)/(1 - t)) with t = z^2 / (2 - z^2)!
  have hJ_formula : ∀ z : ℝ, 0 < z → z < 1 →
      Jfunc z = (z * Real.log ((1 + z) / (1 - z)) - Real.log ((1 + z ^ 2 / (2 - z ^ 2)) / (1 - z ^ 2 / (2 - z ^ 2)))) /
        (2 * Real.log 2) := by
    intro z hz0 hz1
    unfold Jfunc binaryEntropy negPLogP log2
    have hp0 : 0 < (1 + z) / 2 := by linarith
    have hp1 : 0 < 1 - (1 + z) / 2 := by linarith
    rw [if_neg (not_le.mpr hp0), if_neg (not_le.mpr hp1)]
    have h1m : 1 - (1 + z) / 2 = (1 - z) / 2 := by ring
    have hfrac : (1 + z ^ 2 / (2 - z ^ 2)) / (1 - z ^ 2 / (2 - z ^ 2)) = (1 - z ^ 2)⁻¹ := by
      have h1 : 2 - z ^ 2 ≠ 0 := by nlinarith
      have h2 : 1 - z ^ 2 ≠ 0 := by nlinarith
      have h3 : 1 - z ^ 2 / (2 - z ^ 2) ≠ 0 := by
        intro h; have : (1 - z ^ 2 / (2 - z ^ 2)) * (2 - z ^ 2) = 0 := by rw [h, zero_mul]
        have : 2 * (1 - z ^ 2) = 0 := by
          calc 2 * (1 - z ^ 2) = (1 - z ^ 2 / (2 - z ^ 2)) * (2 - z ^ 2) := by field_simp [h1]; ring
            _ = 0 := this
        exact h2 (by linarith)
      rw [div_eq_iff h3]; field_simp [h1, h2]; ring
    have h1p : (1 + z : ℝ) ≠ 0 := by linarith
    have h1m' : (1 - z : ℝ) ≠ 0 := by linarith
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    rw [h1m, hfrac, Real.log_inv, Real.log_div h1p h1m', Real.log_div h1p h2ne, Real.log_div h1m' h2ne]
    have hsq : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
    rw [hsq, Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2_ne]; ring
  rw [hJ_formula (1 / 16) (by norm_num) (by norm_num), hJ_formula (1 / 8) (by norm_num) (by norm_num)]
  have hl1 := log_ratio_lower (t := 1 / 16) (by norm_num) (by norm_num)
  have hu2 := log_ratio_upper (t := (1 / 16 : ℝ) ^ 2 / (2 - (1 / 16 : ℝ) ^ 2)) (by norm_num) (by norm_num)
  have hu3 := log_ratio_upper (t := 1 / 8) (by norm_num) (by norm_num)
  have hl4 := log_ratio_lower (t := (1 / 8 : ℝ) ^ 2 / (2 - (1 / 8 : ℝ) ^ 2)) (by norm_num) (by norm_num)
  have hlog2 := log_two_bounds
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrew : 2 * (((1 / 16 : ℝ) * Real.log ((1 + 1 / 16) / (1 - 1 / 16)) -
        Real.log ((1 + (1 / 16) ^ 2 / (2 - (1 / 16) ^ 2)) / (1 - (1 / 16) ^ 2 / (2 - (1 / 16) ^ 2)))) / (2 * Real.log 2) -
      (249 / 1000 : ℝ) * (((1 / 8 : ℝ) * Real.log ((1 + 1 / 8) / (1 - 1 / 8)) -
        Real.log ((1 + (1 / 8) ^ 2 / (2 - (1 / 8) ^ 2)) / (1 - (1 / 8) ^ 2 / (2 - (1 / 8) ^ 2)))) / (2 * Real.log 2))) =
      (((1 / 16 : ℝ) * Real.log ((1 + 1 / 16) / (1 - 1 / 16)) -
        Real.log ((1 + (1 / 16) ^ 2 / (2 - (1 / 16) ^ 2)) / (1 - (1 / 16) ^ 2 / (2 - (1 / 16) ^ 2)))) -
       (249 / 1000 : ℝ) * ((1 / 8 : ℝ) * Real.log ((1 + 1 / 8) / (1 - 1 / 8)) -
        Real.log ((1 + (1 / 8) ^ 2 / (2 - (1 / 8) ^ 2)) / (1 - (1 / 8) ^ 2 / (2 - (1 / 8) ^ 2))))) / Real.log 2 := by
    field_simp [hlog2_pos.ne']
  rw [hrew, le_div_iff₀ hlog2_pos]
  nlinarith

/-- Certified inequalities `Jfunc (z / 2) ≤ (249 / 1000) * Jfunc z` for the three possible
    deterministic fiber biases `z ∈ {0, 1/3, 1}` on `{0, 1}²` (driving Theorem 3(d)(iii)). -/
lemma hierarchy_part_d_det_bias_le {z : ℝ} (hz : z = 0 ∨ z = 1 / 3 ∨ z = 1) :
    Jfunc (z / 2) ≤ (249 / 1000 : ℝ) * Jfunc z := by
  have hJ_formula : ∀ u : ℝ, 0 < u → u < 1 →
      Jfunc u = (u * Real.log ((1 + u) / (1 - u)) - Real.log ((1 + u ^ 2 / (2 - u ^ 2)) / (1 - u ^ 2 / (2 - u ^ 2)))) /
        (2 * Real.log 2) := by
    intro u hu0 hu1
    unfold Jfunc binaryEntropy negPLogP log2
    have hp0 : 0 < (1 + u) / 2 := by linarith
    have hp1 : 0 < 1 - (1 + u) / 2 := by linarith
    rw [if_neg (not_le.mpr hp0), if_neg (not_le.mpr hp1)]
    have h1m : 1 - (1 + u) / 2 = (1 - u) / 2 := by ring
    have hfrac : (1 + u ^ 2 / (2 - u ^ 2)) / (1 - u ^ 2 / (2 - u ^ 2)) = (1 - u ^ 2)⁻¹ := by
      have h1 : 2 - u ^ 2 ≠ 0 := by nlinarith
      have h2 : 1 - u ^ 2 ≠ 0 := by nlinarith
      have h3 : 1 - u ^ 2 / (2 - u ^ 2) ≠ 0 := by
        intro h; have : (1 - u ^ 2 / (2 - u ^ 2)) * (2 - u ^ 2) = 0 := by rw [h, zero_mul]
        have : 2 * (1 - u ^ 2) = 0 := by
          calc 2 * (1 - u ^ 2) = (1 - u ^ 2 / (2 - u ^ 2)) * (2 - u ^ 2) := by field_simp [h1]; ring
            _ = 0 := this
        exact h2 (by linarith)
      rw [div_eq_iff h3]; field_simp [h1, h2]; ring
    have h1p : (1 + u : ℝ) ≠ 0 := by linarith
    have h1m' : (1 - u : ℝ) ≠ 0 := by linarith
    have h2ne : (2 : ℝ) ≠ 0 := by norm_num
    rw [h1m, hfrac, Real.log_inv, Real.log_div h1p h1m', Real.log_div h1p h2ne, Real.log_div h1m' h2ne]
    have hsq : 1 - u ^ 2 = (1 + u) * (1 - u) := by ring
    rw [hsq, Real.log_mul (ne_of_gt (by linarith)) (ne_of_gt (by linarith))]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2_ne]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases hz with rfl | rfl | rfl
  · have hJ0 : Jfunc 0 = 0 := by
      unfold Jfunc binaryEntropy negPLogP log2
      have h12 : ¬ ((1 : ℝ) / 2 ≤ 0) := by norm_num
      have h12' : ¬ (1 - (1 : ℝ) / 2 ≤ 0) := by norm_num
      have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      norm_num [h12, h12']
      rw [one_div, Real.log_inv]; field_simp [hlog2_ne]; ring
    simp [hJ0]
  · -- z = 1/3: J(1/6) ≤ (249/1000) J(1/3)
    rw [show (1 / 3 : ℝ) / 2 = 1 / 6 by norm_num,
      hJ_formula (1 / 6) (by norm_num) (by norm_num), hJ_formula (1 / 3) (by norm_num) (by norm_num)]
    have hu1 := log_ratio_upper (t := 1 / 6) (by norm_num) (by norm_num)
    have hl2 := log_ratio_lower (t := (1 / 6 : ℝ) ^ 2 / (2 - (1 / 6 : ℝ) ^ 2)) (by norm_num) (by norm_num)
    have hl3 := log_ratio_lower (t := 1 / 3) (by norm_num) (by norm_num)
    have hu4 := log_ratio_upper (t := (1 / 3 : ℝ) ^ 2 / (2 - (1 / 3 : ℝ) ^ 2)) (by norm_num) (by norm_num)
    rw [mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  · -- z = 1: J(1/2) ≤ 249/1000 * 1
    have hJ1 : Jfunc 1 = 1 := by unfold Jfunc binaryEntropy negPLogP log2; norm_num
    rw [hJ1, mul_one, hJ_formula (1 / 2) (by norm_num) (by norm_num)]
    have hu1 := log_ratio_upper (t := 1 / 2) (by norm_num) (by norm_num)
    have hl2 := log_ratio_lower (t := (1 / 2 : ℝ) ^ 2 / (2 - (1 / 2 : ℝ) ^ 2)) (by norm_num) (by norm_num)
    have hlog2 := log_two_bounds
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-! ### 3. Theorem 3(c): Product-Erasure Separation -/

set_option maxHeartbeats 800000 in
/-- Deterministic parallel binning and every finite chain lie in the stochastic class. -/
lemma chain_det_hull_subset_stoch {m : ℕ} {X : Type} {Y : Fin m → Type}
    [Fintype X] [∀ j, Fintype (Y j)] (P : ProbDist (X × (∀ j : Fin m, Y j))) :
    closure (convexHull ℝ (RparDet P ∪ ⋃ n : ℕ, Rm P n)) ⊆
      closure (convexHull ℝ (RparStoch P)) := by
  apply closure_mono
  apply convexHull_mono
  intro v hv
  rcases hv with hv | hv
  · obtain ⟨d, hd, V, hFin, _, g, R, hR, rfl⟩ := hv
    exact ⟨d, hd, V, hFin, detChannel (fun x j => g j x), R, hR, rfl⟩
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hv
    exact Rm_subset_RparStoch P n hn

set_option maxHeartbeats 1500000 in
/-- **Theorem 3(c) (`thm:hierarchy`)**: Product-erasure separation
    `sup_{conv ⋃_m R_m} w · v ≤ c + max(1 - q, 2 - 3 q) < c + 2(1 - q) = max_{RparDet} w · v = s_P(w)`
    for `X = (A, B)` fair bits, `Y₁ = (E_q(A), E_q(B))`, `Y₂ = B`, `Y₃ = A`, `w = ![0, b₁, -1, -1]`
    (`0 < q < 1`, `b₁ ≥ 2`). -/
theorem hierarchy_part_c {q b₁ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hb₁ : 2 ≤ b₁) :
    let Y : Fin 3 → Type := Fin3Out (Option Bool × Option Bool) Bool Bool
    let W : Channel (Bool × Bool) (∀ j : Fin 3, Y j) := fun ab =>
      (((erasureChannel q hq0.le hq1.le ab.1).prod (erasureChannel q hq0.le hq1.le ab.2)).prod
        ((pointMass ab.2).prod (pointMass ab.1))).map
        (fin3OutEquiv (Option Bool × Option Bool) Bool Bool)
    let P : ProbDist ((Bool × Bool) × (∀ j : Fin 3, Y j)) := jointOfChannel (ProbDist.uniform (α := Bool × Bool)) W
    let w : Fin 4 → ℝ := ![0, b₁, -1, -1]
    let c : ℝ := b₁ * sourceHY P 0 - 2
    -- (1) s_P(w) = c + 2(1 - q), attained in RparDet P
    kSourceSupport P w = c + 2 * (1 - q) ∧
    (∃ v ∈ RparDet P, dot w v = c + 2 * (1 - q)) ∧
    -- (2) Every v ∈ conv ⋃_m Rm P m satisfies w · v ≤ c + max (1 - q) (2 - 3 q) < c + 2(1 - q)
    (∀ v ∈ convexHull ℝ (⋃ m : ℕ, Rm P m), dot w v ≤ c + max (1 - q) (2 - 3 * q)) ∧
    c + max (1 - q) (2 - 3 * q) < c + 2 * (1 - q) ∧
    convexHull ℝ (⋃ m : ℕ, Rm P m) ⊂
      closure (convexHull ℝ (RparDet P ∪ ⋃ m : ℕ, Rm P m)) ∧
    closure (convexHull ℝ (RparDet P ∪ ⋃ m : ℕ, Rm P m)) ⊆ kSourceRegion P ∧
    c = 2 * b₁ * (binaryEntropy q + q) - 2 ∧
    c + 2 * (1 - q) - (c + max (1 - q) (2 - 3 * q)) = min q (1 - q) := by
  intro Y W P w c
  classical
  -- Step 1: Marginal entropies H(Y_2) = 1, H(Y_3) = 1
  have hH_bool : shannonEntropy (ProbDist.uniform (α := Bool)) = 1 := by
    unfold shannonEntropy ProbDist.uniform negPLogP log2
    rw [Fintype.sum_bool]
    simp only [Fintype.card_bool, Nat.cast_ofNat]
    have hlog12 : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    norm_num; rw [hlog12]; field_simp [hlog2_ne]; ring
  have hHY1_eq : sourceHY P 1 = 1 := by
    unfold sourceHY
    have hm : ∀ b : Bool, (P.map (fun t => t.2 1)).pmf b = (ProbDist.uniform (α := Bool)).pmf b := by
      intro b
      dsimp only [P, ProbDist.map, jointOfChannel]
      rw [Fintype.sum_prod_type]; dsimp only
      have hinner : ∀ ab : Bool × Bool, ∑ y : ∀ j : Fin 3, Y j,
          (if y 1 = b then (ProbDist.uniform (α := Bool × Bool)).pmf ab * (W ab).pmf y else 0) =
          (1 / 4 : ℝ) * (if ab.2 = b then 1 else 0) := fun ab => by
        have hpull : ∀ y : ∀ j : Fin 3, Y j,
            (if y 1 = b then (ProbDist.uniform (α := Bool × Bool)).pmf ab * (W ab).pmf y else 0) =
            (ProbDist.uniform (α := Bool × Bool)).pmf ab *
            (if y 1 = b then (W ab).pmf y else 0) := fun y => by
          split_ifs <;> ring
        simp_rw [hpull, ← Finset.mul_sum]
        have hsum_y : ∑ y : ∀ j : Fin 3, Y j,
            (if y 1 = b then (W ab).pmf y else 0) =
            (pointMass ab.2).pmf b := by
          dsimp only [W]
          let e := fin3OutEquiv (Option Bool × Option Bool) Bool Bool
          let d := ((erasureChannel q hq0.le hq1.le ab.1).prod (erasureChannel q hq0.le hq1.le ab.2)).prod
            ((pointMass ab.2).prod (pointMass ab.1))
          have hmap_e : ∀ x, (d.map e).pmf (e x) = d.pmf x := fun x => by
            dsimp only [ProbDist.map]; rw [Finset.sum_eq_single x]
            · simp
            · intro x' _ hne; simp [e.injective.ne hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have heq := (Fintype.sum_equiv e (fun x => if (e x) 1 = b then d.pmf x else 0)
            (fun y => if y 1 = b then (d.map e).pmf y else 0) (fun x => by rw [hmap_e x])).symm
          rw [heq]
          change (d.map (fun p => p.2.1)).pmf b = (pointMass ab.2).pmf b
          have h2 : d.map (fun p => p.2.1) = pointMass ab.2 := by
            have : (fun p : (Option Bool × Option Bool) × Bool × Bool => p.2.1) = Prod.fst ∘ Prod.snd := rfl
            rw [this, ← InfoTheory.Bridge.map_comp_eq, ← snd_eq_map, probDist_prod_snd_local, ← fst_eq_map, probDist_prod_fst_local]
          rw [h2]
        rw [hsum_y]; dsimp only [ProbDist.uniform, pointMass]; norm_num [Fintype.card_prod, Fintype.card_bool]
        by_cases h : ab.2 = b
        · subst h; simp
        · simp [h, Ne.symm h]
      trans (∑ ab : Bool × Bool, (1 / 4 : ℝ) * (if ab.2 = b then 1 else 0))
      · exact Finset.sum_congr rfl fun ab _ => hinner ab
      · rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
        dsimp only [ProbDist.uniform]; cases b <;> norm_num [Fintype.card_bool]
    exact (shannonEntropy_congr_type rfl _ _ hm).trans hH_bool
  have hHY2_eq : sourceHY P 2 = 1 := by
    unfold sourceHY
    have hm : ∀ a : Bool, (P.map (fun t => t.2 2)).pmf a = (ProbDist.uniform (α := Bool)).pmf a := by
      intro a
      dsimp only [P, ProbDist.map, jointOfChannel]
      rw [Fintype.sum_prod_type]; dsimp only
      have hinner : ∀ ab : Bool × Bool, ∑ y : ∀ j : Fin 3, Y j,
          (if y 2 = a then (ProbDist.uniform (α := Bool × Bool)).pmf ab * (W ab).pmf y else 0) =
          (1 / 4 : ℝ) * (if ab.1 = a then 1 else 0) := fun ab => by
        have hpull : ∀ y : ∀ j : Fin 3, Y j,
            (if y 2 = a then (ProbDist.uniform (α := Bool × Bool)).pmf ab * (W ab).pmf y else 0) =
            (ProbDist.uniform (α := Bool × Bool)).pmf ab *
            (if y 2 = a then (W ab).pmf y else 0) := fun y => by
          split_ifs <;> ring
        simp_rw [hpull, ← Finset.mul_sum]
        have hsum_y : ∑ y : ∀ j : Fin 3, Y j,
            (if y 2 = a then (W ab).pmf y else 0) =
            (pointMass ab.1).pmf a := by
          dsimp only [W]
          let e := fin3OutEquiv (Option Bool × Option Bool) Bool Bool
          let d := ((erasureChannel q hq0.le hq1.le ab.1).prod (erasureChannel q hq0.le hq1.le ab.2)).prod
            ((pointMass ab.2).prod (pointMass ab.1))
          have hmap_e : ∀ x, (d.map e).pmf (e x) = d.pmf x := fun x => by
            dsimp only [ProbDist.map]; rw [Finset.sum_eq_single x]
            · simp
            · intro x' _ hne; simp [e.injective.ne hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have heq := (Fintype.sum_equiv e (fun x => if (e x) 2 = a then d.pmf x else 0)
            (fun y => if y 2 = a then (d.map e).pmf y else 0) (fun x => by rw [hmap_e x])).symm
          rw [heq]
          change (d.map (fun p => p.2.2)).pmf a = (pointMass ab.1).pmf a
          have h2 : d.map (fun p => p.2.2) = pointMass ab.1 := by
            have : (fun p : (Option Bool × Option Bool) × Bool × Bool => p.2.2) = Prod.snd ∘ Prod.snd := rfl
            rw [this, ← InfoTheory.Bridge.map_comp_eq, ← snd_eq_map (d.map Prod.snd), ← snd_eq_map d,
              probDist_prod_snd_local, probDist_prod_snd_local]
          rw [h2]
        rw [hsum_y]; dsimp only [ProbDist.uniform, pointMass]; norm_num [Fintype.card_prod, Fintype.card_bool]
        by_cases h : ab.1 = a
        · subst h; simp
        · simp [h, Ne.symm h]
      trans (∑ ab : Bool × Bool, (1 / 4 : ℝ) * (if ab.1 = a then 1 else 0))
      · exact Finset.sum_congr rfl fun ab _ => hinner ab
      · rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool]
        dsimp only [ProbDist.uniform]; cases a <;> norm_num [Fintype.card_bool]
    exact (shannonEntropy_congr_type rfl _ _ hm).trans hH_bool
  -- Step 2: Converse on kSourceRegion P: dot w v ≤ c + 2(1 - q)!
  have hconv : kSourceSupport P w ≤ c + 2 * (1 - q) := by
    rw [kSourceSupport_le_iff]
    have hset : ∀ v ∈ kSourceSet P, dot w v ≤ c + 2 * (1 - q) := by
      rintro _ ⟨n, K, f, hn, _, rfl⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      let Pn := prodDist P n
      let F : (Fin n → (Bool × Bool) × (∀ j : Fin 3, Y j)) → Fin K := fun t => f (fun i => (t i).1)
      -- I(F; Y_0^n) ≥ I(F; Ã^n) and I(F; Y_0^n) ≥ I(F; B̃^n) by DPI
      have hdpi_A : mutualInfo (Pn.map (fun t => (F t, fun i => ((t i).2 0).1))) ≤
          mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 0))) := by
        have := mutualInfo_map_snd_le_local (Pn.map (fun t => (F t, fun i => (t i).2 0)))
          (fun y i => (y i).1)
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
      have hdpi_B : mutualInfo (Pn.map (fun t => (F t, fun i => ((t i).2 0).2))) ≤
          mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 0))) := by
        have := mutualInfo_map_snd_le_local (Pn.map (fun t => (F t, fun i => (t i).2 0)))
          (fun y i => (y i).2)
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
      -- And I(F; A^n) - I(F; Ã^n) ≤ H(A^n | Ã^n) = n * (1 - q) (and same for B)!
      -- Proof: H(A^n | Ã^n) = n * H(A | Ã) = n * (1 - q), and
      -- I(F; A^n) - I(F; Ã^n) = H(A^n) - H(A^n | F) - (H(Ã^n) - H(Ã^n | F))
      -- Actually F - A^n - Ã^n isn't even needed for the weaker bound? Wait: we DO need I(F; A^n) - I(F; Ã^n) ≤ H(A^n | Ã^n)!
      -- Because I(F; A^n, Ã^n) = I(F; A^n) + I(F; Ã^n | A^n) = I(F; A^n) (since F - A^n - Ã^n, or even simpler:
      -- H(Ã^n | A^n, F) = H(Ã^n | A^n) because erasure noise on A is independent of (A^n, B^n) and F = f(A^n, B^n)!)
      -- Therefore I(F; A^n) - I(F; Ã^n) = I(F; A^n | Ã^n) ≤ H(A^n | Ã^n) = n * (1 - q)!
      have hdiff_A : mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 2))) -
          mutualInfo (Pn.map (fun t => (F t, fun i => ((t i).2 0).1))) ≤ (n : ℝ) * (1 - q) := by
        refine le_trans (mi_sub_le_condEntropy Pn F (fun t i => (t i).2 2) (fun t i => ((t i).2 0).1)) (le_of_eq ?_)
        have hpair : Pn.map (fun t => (fun i => (t i).2 2, fun i => ((t i).2 0).1)) =
            (prodDist (P.map (fun t => (t.2 2, (t.2 0).1))) n).map (fun w => (fun i => (w i).1, fun i => (w i).2)) := by
          dsimp only [Pn]; rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hpair, condEntropy_prodDist_pair]; congr 1
        have hm : ∀ p : Bool × Option Bool, (P.map (fun t => ((t.2 2 : Bool), ((t.2 0).1 : Option Bool)))).pmf p =
            (jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0.le hq1.le)).pmf p := by
          rintro ⟨a, y⟩
          dsimp only [P, ProbDist.map, jointOfChannel]
          rw [Fintype.sum_prod_type]; dsimp only
          have hinner : ∀ ab : Bool × Bool, ∑ ys : ∀ j : Fin 3, Y j,
              (if ((ys 2 : Bool), ((ys 0).1 : Option Bool)) = (a, y) then
                (ProbDist.uniform (α := Bool × Bool)).pmf ab * (W ab).pmf ys else 0) =
              (1 / 4 : ℝ) * (if ab.1 = a then (erasureChannel q hq0.le hq1.le a).pmf y else 0) := fun ab => by
            have hpull : ∀ ys : ∀ j : Fin 3, Y j,
                (if ((ys 2 : Bool), ((ys 0).1 : Option Bool)) = (a, y) then
                  (ProbDist.uniform (α := Bool × Bool)).pmf ab * (W ab).pmf ys else 0) =
                (ProbDist.uniform (α := Bool × Bool)).pmf ab *
                (if ((ys 2 : Bool), ((ys 0).1 : Option Bool)) = (a, y) then (W ab).pmf ys else 0) := fun ys => by
              split_ifs <;> ring
            simp_rw [hpull, ← Finset.mul_sum]
            dsimp only [W]
            let e := fin3OutEquiv (Option Bool × Option Bool) Bool Bool
            let d := ((erasureChannel q hq0.le hq1.le ab.1).prod (erasureChannel q hq0.le hq1.le ab.2)).prod
              ((pointMass ab.2).prod (pointMass ab.1))
            have hmap_e : ∀ x, (d.map e).pmf (e x) = d.pmf x := fun x => by
              dsimp only [ProbDist.map]; rw [Finset.sum_eq_single x]
              · simp
              · intro x' _ hne; simp [e.injective.ne hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            have heq := (Fintype.sum_equiv e (fun x => if (((e x) 2 : Bool), (((e x) 0).1 : Option Bool)) = (a, y) then d.pmf x else 0)
              (fun ys => if ((ys 2 : Bool), ((ys 0).1 : Option Bool)) = (a, y) then (d.map e).pmf ys else 0) (fun x => by rw [hmap_e x])).symm
            rw [heq]
            have hsum_d : ∑ x : (Option Bool × Option Bool) × Bool × Bool,
                (if (x.2.2, x.1.1) = (a, y) then d.pmf x else 0) =
                (if ab.1 = a then (erasureChannel q hq0.le hq1.le a).pmf y else 0) := by
              rw [Fintype.sum_prod_type]
              dsimp only [d, ProbDist.prod, pointMass]
              simp_rw [Fintype.sum_prod_type]
              rw [Finset.sum_eq_single y]
              · have hsub : ∀ eb : Option Bool, ∑ bb : Bool, ∑ ba : Bool,
                    (if (ba, y) = (a, y) then
                      (erasureChannel q hq0.le hq1.le ab.1).pmf y * (erasureChannel q hq0.le hq1.le ab.2).pmf eb *
                      ((if bb = ab.2 then (1 : ℝ) else 0) * (if ba = ab.1 then 1 else 0)) else 0) =
                    ((if ab.1 = a then (erasureChannel q hq0.le hq1.le a).pmf y else 0)) *
                      (erasureChannel q hq0.le hq1.le ab.2).pmf eb := fun eb => by
                  rw [Finset.sum_eq_single ab.2]
                  · rw [Finset.sum_eq_single a]
                    · by_cases h : ab.1 = a
                      · subst h; simp
                      · simp [h, Ne.symm h]
                    · intro ba _ hne; simp [hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro bb _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                simp_rw [hsub]; rw [← Finset.mul_sum, (erasureChannel q hq0.le hq1.le ab.2).sum_one, mul_one]
              · intro ea _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            have h_ex : ∀ x : (Option Bool × Option Bool) × Bool × Bool,
                (((e x) 2 : Bool), (((e x) 0).1 : Option Bool)) = (x.2.2, x.1.1) := fun _ => rfl
            have hsum_eq : (∑ x : (Option Bool × Option Bool) × Bool × Bool,
                if (((e x) 2 : Bool), (((e x) 0).1 : Option Bool)) = (a, y) then d.pmf x else 0) =
                (if ab.1 = a then (erasureChannel q hq0.le hq1.le a).pmf y else 0) :=
              (Finset.sum_congr rfl fun x _ => by simp only [h_ex x]; split_ifs <;> first | rfl | contradiction).trans hsum_d
            rw [hsum_eq]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]
          trans (∑ ab : Bool × Bool, (1 / 4 : ℝ) * (if ab.1 = a then (erasureChannel q hq0.le hq1.le a).pmf y else 0))
          · exact Finset.sum_congr rfl fun ab _ => hinner ab
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
            · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat, nsmul_eq_mul]
              dsimp only [ProbDist.uniform]; norm_num [Fintype.card_bool]; ring
            · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hP_eq : P.map (fun t => ((t.2 2 : Bool), ((t.2 0).1 : Option Bool))) =
            jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0.le hq1.le) :=
          ProbDist.ext_pmf (funext hm)
        have hce_eq : condEntropy (P.map (fun t => (t.2 2, (t.2 0).1))) =
            condEntropy (P.map (fun t => ((t.2 2 : Bool), ((t.2 0).1 : Option Bool)))) := by
          have h := condEntropy_map_prodCongr (P.map (fun t => (t.2 2, (t.2 0).1)))
            (Equiv.cast (show Y 2 = Bool from rfl)) (Equiv.refl (Option Bool))
          rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
        rw [hce_eq, hP_eq]; exact condEntropy_erasure_unif hq0 hq1
      -- Symmetric bound for B!
      have hdiff_B : mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 1))) -
          mutualInfo (Pn.map (fun t => (F t, fun i => ((t i).2 0).2))) ≤ (n : ℝ) * (1 - q) := by
        refine le_trans (mi_sub_le_condEntropy Pn F (fun t i => (t i).2 1) (fun t i => ((t i).2 0).2)) (le_of_eq ?_)
        have hpair : Pn.map (fun t => (fun i => (t i).2 1, fun i => ((t i).2 0).2)) =
            (prodDist (P.map (fun t => (t.2 1, (t.2 0).2))) n).map (fun w => (fun i => (w i).1, fun i => (w i).2)) := by
          dsimp only [Pn]; rw [← prodDist_map, InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hpair, condEntropy_prodDist_pair]; congr 1
        have hm : ∀ p : Bool × Option Bool, (P.map (fun t => ((t.2 1 : Bool), ((t.2 0).2 : Option Bool)))).pmf p =
            (jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0.le hq1.le)).pmf p := by
          rintro ⟨b, y⟩
          dsimp only [P, ProbDist.map, jointOfChannel]
          rw [Fintype.sum_prod_type]; dsimp only
          have hinner : ∀ ab : Bool × Bool, ∑ ys : ∀ j : Fin 3, Y j,
              (if ((ys 1 : Bool), ((ys 0).2 : Option Bool)) = (b, y) then
                (ProbDist.uniform (α := Bool × Bool)).pmf ab * (W ab).pmf ys else 0) =
              (1 / 4 : ℝ) * (if ab.2 = b then (erasureChannel q hq0.le hq1.le b).pmf y else 0) := fun ab => by
            have hpull : ∀ ys : ∀ j : Fin 3, Y j,
                (if ((ys 1 : Bool), ((ys 0).2 : Option Bool)) = (b, y) then
                  (ProbDist.uniform (α := Bool × Bool)).pmf ab * (W ab).pmf ys else 0) =
                (ProbDist.uniform (α := Bool × Bool)).pmf ab *
                (if ((ys 1 : Bool), ((ys 0).2 : Option Bool)) = (b, y) then (W ab).pmf ys else 0) := fun ys => by
              split_ifs <;> ring
            simp_rw [hpull, ← Finset.mul_sum]
            dsimp only [W]
            let e := fin3OutEquiv (Option Bool × Option Bool) Bool Bool
            let d := ((erasureChannel q hq0.le hq1.le ab.1).prod (erasureChannel q hq0.le hq1.le ab.2)).prod
              ((pointMass ab.2).prod (pointMass ab.1))
            have hmap_e : ∀ x, (d.map e).pmf (e x) = d.pmf x := fun x => by
              dsimp only [ProbDist.map]; rw [Finset.sum_eq_single x]
              · simp
              · intro x' _ hne; simp [e.injective.ne hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            have heq := (Fintype.sum_equiv e (fun x => if (((e x) 1 : Bool), (((e x) 0).2 : Option Bool)) = (b, y) then d.pmf x else 0)
              (fun ys => if ((ys 1 : Bool), ((ys 0).2 : Option Bool)) = (b, y) then (d.map e).pmf ys else 0) (fun x => by rw [hmap_e x])).symm
            rw [heq]
            have hsum_d : ∑ x : (Option Bool × Option Bool) × Bool × Bool,
                (if (x.2.1, x.1.2) = (b, y) then d.pmf x else 0) =
                (if ab.2 = b then (erasureChannel q hq0.le hq1.le b).pmf y else 0) := by
              rw [Fintype.sum_prod_type]
              dsimp only [d, ProbDist.prod, pointMass]
              simp_rw [Fintype.sum_prod_type]
              have hsub : ∀ ea : Option Bool, ∑ eb : Option Bool, ∑ bb : Bool, ∑ ba : Bool,
                  (if (bb, eb) = (b, y) then
                    (erasureChannel q hq0.le hq1.le ab.1).pmf ea * (erasureChannel q hq0.le hq1.le ab.2).pmf eb *
                    ((if bb = ab.2 then (1 : ℝ) else 0) * (if ba = ab.1 then 1 else 0)) else 0) =
                  ((if ab.2 = b then (erasureChannel q hq0.le hq1.le b).pmf y else 0)) *
                    (erasureChannel q hq0.le hq1.le ab.1).pmf ea := fun ea => by
                rw [Finset.sum_eq_single y]
                · rw [Finset.sum_eq_single b]
                  · rw [Finset.sum_eq_single ab.1]
                    · by_cases h : ab.2 = b
                      · subst h; simp; ring
                      · simp [h, Ne.symm h]
                    · intro ba _ hne; simp [hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · intro bb _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro eb _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              simp_rw [hsub]; rw [← Finset.mul_sum, (erasureChannel q hq0.le hq1.le ab.1).sum_one, mul_one]
            have h_ex : ∀ x : (Option Bool × Option Bool) × Bool × Bool,
                (((e x) 1 : Bool), (((e x) 0).2 : Option Bool)) = (x.2.1, x.1.2) := fun _ => rfl
            have hsum_eq : (∑ x : (Option Bool × Option Bool) × Bool × Bool,
                if (((e x) 1 : Bool), (((e x) 0).2 : Option Bool)) = (b, y) then d.pmf x else 0) =
                (if ab.2 = b then (erasureChannel q hq0.le hq1.le b).pmf y else 0) :=
              (Finset.sum_congr rfl fun x _ => by simp only [h_ex x]; split_ifs <;> first | rfl | contradiction).trans hsum_d
            rw [hsum_eq]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]
          trans (∑ ab : Bool × Bool, (1 / 4 : ℝ) * (if ab.2 = b then (erasureChannel q hq0.le hq1.le b).pmf y else 0))
          · exact Finset.sum_congr rfl fun ab _ => hinner ab
          · rw [Fintype.sum_prod_type]
            have : ∀ a : Bool, ∑ b' : Bool, (1 / 4 : ℝ) * (if b' = b then (erasureChannel q hq0.le hq1.le b).pmf y else 0) =
                (1 / 4 : ℝ) * (erasureChannel q hq0.le hq1.le b).pmf y := fun _ => by
              rw [Finset.sum_eq_single b]
              · simp
              · intro b' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [Finset.sum_congr rfl fun a _ => this a, Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul]
            dsimp only [ProbDist.uniform]; norm_num [Fintype.card_bool]; ring
        have hP_eq : P.map (fun t => ((t.2 1 : Bool), ((t.2 0).2 : Option Bool))) =
            jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0.le hq1.le) :=
          ProbDist.ext_pmf (funext hm)
        have hce_eq : condEntropy (P.map (fun t => (t.2 1, (t.2 0).2))) =
            condEntropy (P.map (fun t => ((t.2 1 : Bool), ((t.2 0).2 : Option Bool)))) := by
          have h := condEntropy_map_prodCongr (P.map (fun t => (t.2 1, (t.2 0).2)))
            (Equiv.cast (show Y 1 = Bool from rfl)) (Equiv.refl (Option Bool))
          rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
        rw [hce_eq, hP_eq]; exact condEntropy_erasure_unif hq0 hq1
      -- Assemble dot w (kSourceTuple P n K f) ≤ c + 2(1 - q)!
      have hI_j : ∀ j : Fin 3,
          mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 j))) =
          (n : ℝ) * sourceHY P j - condEntropy (Pn.map (fun t => (fun i => (t i).2 j, F t))) := by
        intro j
        rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
        have hsw : (Pn.map (fun t => (F t, fun i => (t i).2 j))).map Prod.swap = Pn.map (fun t => (fun i => (t i).2 j, F t)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        have hfst : (Pn.map (fun t => (fun i => (t i).2 j, F t))).fst = prodDist (P.map (fun t => t.2 j)) n := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, ← prodDist_map P (fun t => t.2 j) n]; rfl
        rw [hsw, hfst, shannonEntropy_prodDist]; rfl
      have hnn0 := InfoTheory.Bridge.mutualInfo_nonneg (Pn.map (fun t => (F t, fun i => (t i).2 0)))
      have hdot_eq : (n : ℝ) * dot w (kSourceTuple P n K f) =
          (n : ℝ) * c +
          mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 1))) +
          mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 2))) -
          b₁ * mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 0))) := by
        rw [hI_j 0, hI_j 1, hI_j 2, hHY1_eq, hHY2_eq]
        unfold dot kSourceTuple w c; rw [Fin.sum_univ_four]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, zero_mul, zero_add, Fin.cases_succ]
        change (n : ℝ) * (b₁ * (condEntropy (Pn.map (fun t => (fun i => (t i).2 0, F t))) / (n : ℝ)) +
          (-1) * (condEntropy (Pn.map (fun t => (fun i => (t i).2 1, F t))) / (n : ℝ)) +
          (-1) * (condEntropy (Pn.map (fun t => (fun i => (t i).2 2, F t))) / (n : ℝ))) = _
        field_simp [hn_pos.ne']; ring
      nlinarith
    have hcont : Continuous (fun v : Fin 4 → ℝ => dot w v) := by unfold dot; fun_prop
    have hsub : kSourceSet P ⊆ { v : Fin 4 → ℝ | dot w v ≤ c + 2 * (1 - q) } := hset
    intro v hv; exact closure_minimal hsub (isClosed_le hcont continuous_const) hv
  -- Step 3: Achievability in RparDet P using V₁ = A, V₂ = B, R₁ = R₂ = 1 - q!
  have hRparDet_att : ∃ v ∈ RparDet P, dot w v = c + 2 * (1 - q) := by
    let g : ∀ _ : Fin 2, Bool × Bool → Bool := fun l ab => if l = 0 then ab.1 else ab.2
    let R : Fin 2 → ℝ := fun _ => 1 - q
    let v := parallelTuple P (detChannel (fun x l => g l x)) R
    have hv_mem : v ∈ RparDet P :=
      ⟨2, by omega, fun _ => Bool, inferInstance, inferInstance, g, R, fun _ => sub_nonneg.mpr hq1.le, rfl⟩
    have hv_reg : v ∈ kSourceRegion P :=
      RparStoch_clconv_subset_kSourceRegion P (subset_closure (subset_convexHull ℝ _
        ⟨2, by omega, fun _ => Bool, inferInstance, detChannel (fun x l => g l x), R, fun _ => sub_nonneg.mpr hq1.le, rfl⟩))
    refine ⟨v, hv_mem, le_antisymm (le_trans (dot_le_kSourceSupport P w hv_reg) hconv) ?_⟩
    -- Compute Φ(const) = 2(1 - q), Φ(Y₁) = 2(1 - q), Φ(Y₂) = 1 - q, Φ(Y₃) = 1 - q!
    -- Even simpler: P is the independent product of PA = (A, E_q(A), const, A) and PB = (B, E_q(B), B, const)!
    -- Direct subset-lattice evaluation on Fin 2 (only 4 subsets: ∅, {0}, {1}, {0,1}):
    let J := coupleAux P (detChannel (fun x l => g l x))
    -- (i) Φ(const) ≤ 2(1 - q) (at S = ∅) and ≥ 2(1 - q) (since H(V_S) = |S| ≥ (1 - q) * |S|)!
    have hphiC : parallelPhiConst (J.map fun t => t.1) R = 2 * (1 - q) := by
      unfold parallelPhiConst
      apply le_antisymm
      · refine le_trans (Finset.inf'_le _ (Finset.mem_univ ∅)) (le_of_eq ?_)
        have h0 : shannonEntropy ((J.map fun t => t.1).map (fun v (l : (∅ : Finset (Fin 2))) => v l.1)) = 0 := by
          apply le_antisymm _ (InfoTheory.Bridge.shannonEntropy_nonneg _)
          calc _ ≤ log2 (Fintype.card (∀ l : (∅ : Finset (Fin 2)), Bool) : ℝ) := shannonEntropy_le_log2_card _
            _ = 0 := by
                haveI : Unique (∀ l : (∅ : Finset (Fin 2)), Bool) :=
                  ⟨⟨fun l => absurd l.2 (Finset.notMem_empty _)⟩, fun f => funext fun l => absurd l.2 (Finset.notMem_empty _)⟩
                rw [Fintype.card_unique]; simp [log2]
        rw [h0, zero_add]; simp [R, Fin.sum_univ_two]; ring
      · rw [Finset.le_inf'_iff]; intro S _
        -- H(V_S) = S.card because (V_0, V_1) = (A, B) is uniform on Bool × Bool!
        have hVS : ((J.map fun t => t.1).map (fun v (l : S) => v l.1)) = ProbDist.uniform (α := ∀ l : S, Bool) := by
          apply ProbDist.ext_pmf; funext vs
          rw [InfoTheory.Bridge.map_comp_eq]
          -- First show J.map (fun t => t.1) = uniform on Fin 2 → Bool!
          have hJ1 : J.map (fun t => t.1) = ProbDist.uniform (α := Fin 2 → Bool) := by
            apply ProbDist.ext_pmf; funext f
            dsimp only [ProbDist.map, J, coupleAux, detChannel, pointMass]
            rw [Fintype.sum_prod_type, Finset.sum_eq_single f]
            · simp only [↓reduceIte]
              rw [Fintype.sum_prod_type]
              have hfeq : (fun l : Fin 2 => g l (f 0, f 1)) = f := funext fun l => by fin_cases l <;> rfl
              rw [Finset.sum_eq_single (f 0, f 1)]
              · simp only [hfeq, ↓reduceIte, mul_one]
                change P.fst.pmf (f 0, f 1) = _
                dsimp only [P, jointOfChannel]
                change ∑ y : ∀ j : Fin 3, Y j, (ProbDist.uniform (α := Bool × Bool)).pmf (f 0, f 1) * (W (f 0, f 1)).pmf y = _
                rw [← Finset.mul_sum, (W _).sum_one, mul_one]
                simp [ProbDist.uniform]
              · intro ab _ hne; exact Finset.sum_eq_zero fun _ _ => by
                  have : (fun l : Fin 2 => g l ab) ≠ f := fun h => hne (Prod.ext (congrFun h 0) (congrFun h 1))
                  simp [this, Ne.symm this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro f' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hmap : J.map ((fun v (l : S) => v l.1) ∘ fun t => t.1) =
              (ProbDist.uniform (α := Fin 2 → Bool)).map (fun v (l : S) => v l.1) := by
            rw [← InfoTheory.Bridge.map_comp_eq, hJ1]
          rw [hmap]; dsimp only [ProbDist.map, ProbDist.uniform]
          -- Uniform projection onto S is uniform on (∀ l : S, Bool)!
          let eSplit : (Fin 2 → Bool) ≃ ((∀ l : S, Bool) × (∀ l : (Sᶜ : Finset (Fin 2)), Bool)) :=
            { toFun := fun f => (fun l => f l.1, fun l => f l.1)
              invFun := fun p l => if h : l ∈ S then p.1 ⟨l, h⟩ else p.2 ⟨l, Finset.mem_compl.mpr h⟩
              left_inv := fun f => funext fun l => by by_cases h : l ∈ S <;> simp [h]
              right_inv := fun ⟨p1, p2⟩ => Prod.ext (funext fun ⟨l, hl⟩ => by simp [hl])
                (funext fun ⟨l, hl⟩ => by have : l ∉ S := Finset.mem_compl.mp hl; simp [this]) }
          simp_rw [one_div]
          refine (Fintype.sum_equiv eSplit _ (fun p => if p.1 = vs then (Fintype.card (Fin 2 → Bool) : ℝ)⁻¹ else 0) (fun _ => rfl)).trans ?_
          rw [Fintype.sum_prod_type, Finset.sum_eq_single vs]
          · simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            rw [Fintype.card_congr eSplit, Fintype.card_prod, Nat.cast_mul, mul_inv]
            have hne : (Fintype.card (∀ l : (Sᶜ : Finset (Fin 2)), Bool) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
          · intro vs' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hVS]
        have hH_unifS : shannonEntropy (ProbDist.uniform (α := ∀ l : S, Bool)) = (S.card : ℝ) := by
          unfold shannonEntropy ProbDist.uniform negPLogP log2
          have hpos : ¬ (1 / (Fintype.card (∀ l : S, Bool) : ℝ) ≤ 0) := by
            have h : 0 < (Fintype.card (∀ l : S, Bool) : ℝ) := by positivity
            exact not_le.mpr (one_div_pos.mpr h)
          simp only [hpos, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          have hcard : Fintype.card (∀ l : S, Bool) = 2 ^ S.card := by simp
          rw [hcard, one_div, Real.log_inv, Nat.cast_pow, Real.log_pow]
          have hne1 : ((2 : ℝ) ^ S.card) ≠ 0 := by positivity
          have hne2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          field_simp [hne1, hne2]; ring
        rw [hH_unifS]
        have hsumR : ∑ l ∈ Sᶜ, R l = ((Sᶜ).card : ℝ) * (1 - q) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        rw [hsumR]
        have hsc : (S.card : ℝ) + ((Sᶜ).card : ℝ) = 2 := by
          have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; exact_mod_cast this
        nlinarith
    -- (ii) Φ(Y₁) ≥ 2(1 - q) because H(V_S | Y₁) = |S| * (1 - q) and ∑_{l ∉ S} R_l = (2 - |S|) * (1 - q)!
    -- Actually we only need Φ(Y₁) ≥ 2(1 - q), Φ(Y₂) ≤ 1 - q, Φ(Y₃) ≤ 1 - q!
    -- Wait: Φ(Y₂) ≤ 1 - q at S = {1} (since V_1 = B = Y₂, so H(V_1 | Y₂) = 0 and R_0 = 1 - q)!
    have hphiY2 : parallelPhi (J.map (fun t => (t.1, t.2.2 1))) R ≤ 1 - q := by
      unfold parallelPhi
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ ({1} : Finset (Fin 2)))) (le_of_eq ?_)
      have hce0 : condEntropy ((J.map (fun t => (t.1, t.2.2 1))).map (fun t => ((fun l : ({1} : Finset (Fin 2)) => t.1 l.1), t.2))) = 0 := by
        rw [InfoTheory.Bridge.map_comp_eq]
        apply le_antisymm _ (condEntropy_nonneg _)
        -- On support of J, t.1 1 = t.2.1.2 = t.2.2 1!
        let eB : Y 1 → (∀ _ : ({1} : Finset (Fin 2)), Bool) := fun b _ => b
        have hmap_det : J.map (fun t => ((fun l : ({1} : Finset (Fin 2)) => t.1 l.1), t.2.2 1)) =
            (J.map (fun t => t.2.2 1)).map (fun b => (eB b, b)) := by
          apply ProbDist.ext_pmf; funext ⟨f, b⟩
          dsimp only [ProbDist.map]
          have hsupp : ∀ t : (Fin 2 → Bool) × (Bool × Bool) × (∀ j : Fin 3, Y j),
              J.pmf t ≠ 0 → (fun l : ({1} : Finset (Fin 2)) => t.1 l.1) = eB (t.2.2 1) := by
            intro t ht
            -- From J.pmf t = P.pmf t.2 * (if t.1 = g t.2.1 then 1 else 0) ≠ 0:
            have h1 : t.1 = fun l => g l t.2.1 := by
              by_contra hne; apply ht; simp [J, coupleAux, detChannel, pointMass, hne]
            have h2 : (t.2.2 1 : Bool) = t.2.1.2 := by
              by_contra hne; apply ht
              have hP0 : P.pmf t.2 = 0 := by
                dsimp only [P, W, jointOfChannel]
                have : ((((erasureChannel q hq0.le hq1.le t.2.1.1).prod (erasureChannel q hq0.le hq1.le t.2.1.2)).prod
                    ((pointMass t.2.1.2).prod (pointMass t.2.1.1))).map (fin3OutEquiv _ _ _)).pmf t.2.2 = 0 := by
                  dsimp only [ProbDist.map]; refine Finset.sum_eq_zero fun x _ => ?_
                  by_cases heq : fin3OutEquiv _ _ _ x = t.2.2
                  · rw [if_pos heq]
                    have hx1 : x.2.1 = t.2.2 1 := by rw [← heq]; rfl
                    have : x.2.1 ≠ t.2.1.2 := by rwa [hx1]
                    simp [ProbDist.prod, pointMass, this]
                  · rw [if_neg heq]
                rw [this, mul_zero]
              simp [J, coupleAux, hP0]
            funext ⟨l, hl⟩; have hl1 : l = 1 := Finset.mem_singleton.mp hl; subst hl1; rw [h1]; exact h2.symm
          -- Compare sums!
          trans (∑ t, if t.2.2 1 = b then (if (eB b, b) = (f, b) then J.pmf t else 0) else 0)
          · refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : J.pmf t = 0
            · simp [ht]
            · have hpair : ((fun l : ({1} : Finset (Fin 2)) => t.1 l.1), t.2.2 1) = (eB (t.2.2 1), t.2.2 1) :=
                Prod.ext (hsupp t ht) rfl
              simp only [hpair]; by_cases hb : t.2.2 1 = b
              · rw [hb]; by_cases hf : (eB b, b) = (f, b) <;> simp [hf]
              · simp [hb]
          · by_cases hf : (eB b, b) = (f, b)
            · simp only [hf, ↓reduceIte]
              symm; rw [Finset.sum_eq_single b]
              · simp [hf]
              · intro b' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [hf, ↓reduceIte, ite_self, Finset.sum_const_zero]
              symm; refine Finset.sum_eq_zero fun b' _ => by
                rw [if_neg]; intro heq
                have hb' : b' = b := (Prod.mk.inj heq).2
                subst hb'; exact hf heq
        change condEntropy (J.map (fun t => ((fun l : ({1} : Finset (Fin 2)) => t.1 l.1), t.2.2 1))) ≤ 0
        rw [hmap_det]; unfold condEntropy
        have hs := InfoTheory.Bridge.shannonEntropy_map_injective (J.map (fun t => t.2.2 1))
          (f := fun b => (eB b, b)) (fun a b h => (Prod.mk.inj h).2)
        have hsd : ((J.map (fun t => t.2.2 1)).map (fun b => (eB b, b))).snd = J.map (fun t => t.2.2 1) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
          apply ProbDist.ext_pmf; funext b; dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs, hsd, sub_self]
      rw [hce0, zero_add]
      have hc : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
      rw [hc, Finset.sum_singleton]
    have hphiY3 : parallelPhi (J.map (fun t => (t.1, t.2.2 2))) R ≤ 1 - q := by
      unfold parallelPhi
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ ({0} : Finset (Fin 2)))) (le_of_eq ?_)
      have hce0 : condEntropy ((J.map (fun t => (t.1, t.2.2 2))).map (fun t => ((fun l : ({0} : Finset (Fin 2)) => t.1 l.1), t.2))) = 0 := by
        rw [InfoTheory.Bridge.map_comp_eq]
        apply le_antisymm _ (condEntropy_nonneg _)
        let eA : Y 2 → (∀ _ : ({0} : Finset (Fin 2)), Bool) := fun a _ => a
        have hmap_det : J.map (fun t => ((fun l : ({0} : Finset (Fin 2)) => t.1 l.1), t.2.2 2)) =
            (J.map (fun t => t.2.2 2)).map (fun a => (eA a, a)) := by
          apply ProbDist.ext_pmf; funext ⟨f, a⟩
          dsimp only [ProbDist.map]
          have hsupp : ∀ t : (Fin 2 → Bool) × (Bool × Bool) × (∀ j : Fin 3, Y j),
              J.pmf t ≠ 0 → (fun l : ({0} : Finset (Fin 2)) => t.1 l.1) = eA (t.2.2 2) := by
            intro t ht
            have h1 : t.1 = fun l => g l t.2.1 := by
              by_contra hne; apply ht; simp [J, coupleAux, detChannel, pointMass, hne]
            have h2 : (t.2.2 2 : Bool) = t.2.1.1 := by
              by_contra hne; apply ht
              have hP0 : P.pmf t.2 = 0 := by
                dsimp only [P, W, jointOfChannel]
                have : ((((erasureChannel q hq0.le hq1.le t.2.1.1).prod (erasureChannel q hq0.le hq1.le t.2.1.2)).prod
                    ((pointMass t.2.1.2).prod (pointMass t.2.1.1))).map (fin3OutEquiv _ _ _)).pmf t.2.2 = 0 := by
                  dsimp only [ProbDist.map]; refine Finset.sum_eq_zero fun x _ => ?_
                  by_cases heq : fin3OutEquiv _ _ _ x = t.2.2
                  · rw [if_pos heq]
                    have hx2 : x.2.2 = t.2.2 2 := by rw [← heq]; rfl
                    have : x.2.2 ≠ t.2.1.1 := by rwa [hx2]
                    simp [ProbDist.prod, pointMass, this]
                  · rw [if_neg heq]
                rw [this, mul_zero]
              simp [J, coupleAux, hP0]
            funext ⟨l, hl⟩; have hl0 : l = 0 := Finset.mem_singleton.mp hl; subst hl0; rw [h1]; exact h2.symm
          trans (∑ t, if t.2.2 2 = a then (if (eA a, a) = (f, a) then J.pmf t else 0) else 0)
          · refine Finset.sum_congr rfl fun t _ => ?_
            by_cases ht : J.pmf t = 0
            · simp [ht]
            · have hpair : ((fun l : ({0} : Finset (Fin 2)) => t.1 l.1), t.2.2 2) = (eA (t.2.2 2), t.2.2 2) :=
                Prod.ext (hsupp t ht) rfl
              simp only [hpair]; by_cases ha : t.2.2 2 = a
              · rw [ha]; by_cases hf : (eA a, a) = (f, a) <;> simp [hf]
              · simp [ha]
          · by_cases hf : (eA a, a) = (f, a)
            · simp only [hf, ↓reduceIte]
              symm; rw [Finset.sum_eq_single a]
              · simp [hf]
              · intro a' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · simp only [hf, ↓reduceIte, ite_self, Finset.sum_const_zero]
              symm; refine Finset.sum_eq_zero fun a' _ => by
                rw [if_neg]; intro heq
                have ha' : a' = a := (Prod.mk.inj heq).2
                subst ha'; exact hf heq
        change condEntropy (J.map (fun t => ((fun l : ({0} : Finset (Fin 2)) => t.1 l.1), t.2.2 2))) ≤ 0
        rw [hmap_det]; unfold condEntropy
        have hs := InfoTheory.Bridge.shannonEntropy_map_injective (J.map (fun t => t.2.2 2))
          (f := fun a => (eA a, a)) (fun a b h => (Prod.mk.inj h).2)
        have hsd : ((J.map (fun t => t.2.2 2)).map (fun a => (eA a, a))).snd = J.map (fun t => t.2.2 2) := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
          apply ProbDist.ext_pmf; funext a; dsimp only [ProbDist.map]
          rw [Finset.sum_eq_single a]
          · simp
          · intro a' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hs, hsd, sub_self]
      rw [hce0, zero_add]
      have hc : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
      rw [hc, Finset.sum_singleton]
    have hphiY1 : 2 * (1 - q) ≤ parallelPhi (J.map (fun t => (t.1, t.2.2 0))) R := by
      unfold parallelPhi
      rw [Finset.le_inf'_iff]; intro S _
      -- Check all 4 subsets S ⊆ Fin 2: H(V_S | E_q(A), E_q(B)) = |S| * (1 - q)!
      -- Since A, B and their erasures are independent:
      -- S = ∅: 0 + 2(1-q); S = {0}: H(A | E_q(A)) + (1-q) = 2(1-q); S = {1}: H(B | E_q(B)) + (1-q) = 2(1-q);
      -- S = univ: H(A, B | E_q(A), E_q(B)) = 2(1-q)!
      -- Notice: for EVERY S, H(V_S | Y_0) = |S| * (1 - q) because (V_0, E_q(A)) ⊥ (V_1, E_q(B))!
      have hce_S : condEntropy ((J.map (fun t => (t.1, t.2.2 0))).map (fun t => ((fun l : S => t.1 l.1), t.2))) =
          (S.card : ℝ) * (1 - q) := by
        -- Compute directly for the 4 subsets via Finset.mem_univ!
        have hH_er1 : condEntropy (jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0.le hq1.le)) = 1 - q :=
          condEntropy_erasure_unif hq0 hq1
        -- Joint law of (V_0, V_1, E_q(A), E_q(B)) under J is the product of two copies of jointOfChannel unif E_q!
        let P1 := jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel q hq0.le hq1.le)
        have hJ_prod : J.map (fun t => ((t.1 0, t.1 1), (t.2.2 0 : Option Bool × Option Bool))) =
            (P1.prod P1).map (fun pq => ((pq.1.1, pq.2.1), (pq.1.2, pq.2.2))) := by
          apply ProbDist.ext_pmf; funext ⟨⟨a, b⟩, ⟨ea, eb⟩⟩
          dsimp only [ProbDist.map, ProbDist.prod, J, coupleAux, detChannel, pointMass, P, P1, jointOfChannel]
          -- Both equal (1/4) * E_q(a, ea) * E_q(b, eb)!
          trans ((1 / 4 : ℝ) * (erasureChannel q hq0.le hq1.le a).pmf ea * (erasureChannel q hq0.le hq1.le b).pmf eb)
          swap
          · symm; rw [Finset.sum_eq_single ((a, ea), (b, eb))]
            · simp [ProbDist.uniform]; ring
            · intro pq _ hne; rw [if_neg]; intro heq
              apply hne; rcases pq with ⟨⟨a', ea'⟩, ⟨b', eb'⟩⟩
              have h1 := Prod.mk.inj (Prod.mk.inj heq).1
              have h2 := Prod.mk.inj (Prod.mk.inj heq).2
              rcases h1 with ⟨rfl, rfl⟩; rcases h2 with ⟨rfl, rfl⟩; rfl
            · intro h; exact absurd (Finset.mem_univ _) h
          -- LHS: unique f = ![a, b], unique ab = (a, b), sum over y with y 0 = (ea, eb)!
          let f0 : Fin 2 → Bool := fun l => if l = 0 then a else b
          rw [Fintype.sum_prod_type, Finset.sum_eq_single f0]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single (a, b)]
            · dsimp only
              have hf_eq : (fun l : Fin 2 => g l (a, b)) = f0 := funext fun l => by fin_cases l <;> rfl
              simp only [hf_eq, ↓reduceIte, mul_one]
              trans ((ProbDist.uniform (α := Bool × Bool)).pmf (a, b) *
                ∑ ys : ∀ j : Fin 3, Y j, if (ys 0 : Option Bool × Option Bool) = (ea, eb) then (W (a, b)).pmf ys else 0)
              · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
                have hf0 : (f0 0, f0 1) = (a, b) := rfl
                by_cases h2 : (ys 0 : Option Bool × Option Bool) = (ea, eb)
                · trans ((ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (W (a, b)).pmf ys)
                  · exact if_pos (Prod.ext hf0 h2)
                  · exact (congrArg _ (if_pos h2)).symm
                · trans (0 : ℝ)
                  · exact if_neg (fun h => h2 (Prod.mk.inj h).2)
                  · symm; rw [if_neg h2, mul_zero]
              · dsimp only [W]
                let e := fin3OutEquiv (Option Bool × Option Bool) Bool Bool
                let d := ((erasureChannel q hq0.le hq1.le a).prod (erasureChannel q hq0.le hq1.le b)).prod
                  ((pointMass b).prod (pointMass a))
                have hmap_e : ∀ x, (d.map e).pmf (e x) = d.pmf x := fun x => by
                  dsimp only [ProbDist.map]; rw [Finset.sum_eq_single x]
                  · simp
                  · intro x' _ hne; simp [e.injective.ne hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                have heq := (Fintype.sum_equiv e (fun x => if ((e x) 0 : Option Bool × Option Bool) = (ea, eb) then d.pmf x else 0)
                  (fun ys => if (ys 0 : Option Bool × Option Bool) = (ea, eb) then (d.map e).pmf ys else 0) (fun x => by rw [hmap_e x])).symm
                have hsum_y : ∑ x : (Option Bool × Option Bool) × Bool × Bool,
                    (if ((e x) 0 : Option Bool × Option Bool) = (ea, eb) then d.pmf x else 0) =
                    (erasureChannel q hq0.le hq1.le a).pmf ea * (erasureChannel q hq0.le hq1.le b).pmf eb := by
                  change (d.map Prod.fst).pmf (ea, eb) = _
                  rw [← fst_eq_map, probDist_prod_fst_local]; rfl
                rw [heq, hsum_y]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]; ring
            · intro ab _ hne; exact Finset.sum_eq_zero fun _ _ => by
                have : (fun l : Fin 2 => g l ab) ≠ f0 := fun h => hne (Prod.ext (congrFun h 0) (congrFun h 1))
                simp [this, Ne.symm this]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro f' _ hne; rw [Fintype.sum_prod_type]; exact Finset.sum_eq_zero fun ab _ => Finset.sum_eq_zero fun ys _ => by
              have hne' : (f' 0, f' 1) ≠ (a, b) := fun h => hne (funext fun l => by
                fin_cases l; exact (Prod.mk.inj h).1; exact (Prod.mk.inj h).2)
              dsimp only; split_ifs with h1 <;> first | exact absurd (Prod.mk.inj h1).1 hne' | simp
          · intro h; exact absurd (Finset.mem_univ _) h
        -- Now check S ∈ {∅, {0}, {1}, {0, 1}}!
        rw [InfoTheory.Bridge.map_comp_eq]
        have hS_cases : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = Finset.univ := by
          by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
          · exact Or.inr (Or.inr (Or.inr (by ext l; fin_cases l <;> simp [h0, h1])))
          · exact Or.inr (Or.inl (by ext l; fin_cases l <;> simp [h0, h1]))
          · exact Or.inr (Or.inr (Or.inl (by ext l; fin_cases l <;> simp [h0, h1])))
          · exact Or.inl (by ext l; fin_cases l <;> simp [h0, h1])
        rcases hS_cases with rfl | rfl | rfl | rfl
        · simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
          apply le_antisymm _ (condEntropy_nonneg _)
          calc _ ≤ log2 (Fintype.card (∀ l : (∅ : Finset (Fin 2)), Bool) : ℝ) :=
                le_trans (condEntropy_le_shannonEntropy _) (shannonEntropy_le_log2_card _)
            _ = 0 := by
                haveI : Unique (∀ l : (∅ : Finset (Fin 2)), Bool) :=
                  ⟨⟨fun l => absurd l.2 (Finset.notMem_empty _)⟩, fun f => funext fun l => absurd l.2 (Finset.notMem_empty _)⟩
                rw [Fintype.card_unique]; simp [log2]
        · simp only [Finset.card_singleton, Nat.cast_one, one_mul]
          let e0 : (∀ _ : ({0} : Finset (Fin 2)), Bool) ≃ Bool :=
            { toFun := fun f => f ⟨0, Finset.mem_singleton_self 0⟩, invFun := fun b _ => b
              left_inv := fun f => funext fun ⟨l, hl⟩ => by have hl0 : l = 0 := Finset.mem_singleton.mp hl; subst hl0; rfl
              right_inv := fun _ => rfl }
          have h1 := condEntropy_map_prodCongr (J.map (fun t => ((fun l : ({0} : Finset (Fin 2)) => t.1 l.1), t.2.2 0)))
            e0 (Equiv.cast (show Y 0 = (Option Bool × Option Bool) from rfl))
          rw [InfoTheory.Bridge.map_comp_eq] at h1
          change condEntropy (J.map (fun t => ((fun l : ({0} : Finset (Fin 2)) => t.1 l.1), t.2.2 0))) = 1 - q
          rw [← h1]
          have h2 : J.map (fun t => (t.1 0, (t.2.2 0 : Option Bool × Option Bool))) = (P1.prod P1).map (fun pq => (pq.1.1, (pq.1.2, pq.2.2))) := by
            have := congrArg (ProbDist.map (fun p : (Bool × Bool) × (Option Bool × Option Bool) => (p.1.1, p.2))) hJ_prod
            rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at this; exact this
          have hcomp : J.map ((fun x : (∀ _ : ({0} : Finset (Fin 2)), Bool) × Y 0 => (e0 x.1, (Equiv.cast (show Y 0 = (Option Bool × Option Bool) from rfl)) x.2)) ∘
              (fun t => ((fun l : ({0} : Finset (Fin 2)) => t.1 l.1), t.2.2 0))) =
              J.map (fun t => (t.1 0, (t.2.2 0 : Option Bool × Option Bool))) := rfl
          refine (congrArg condEntropy hcomp).trans ?_
          rw [h2]
          -- (pq.1.1, (pq.1.2, pq.2.2)) has pq.2.2 independent of (pq.1.1, pq.1.2), so H(A | E_q(A), E_q(B)) = H(A | E_q(A)) = 1 - q!
          have hce_ind : condEntropy ((P1.prod P1).map (fun pq => (pq.1.1, (pq.1.2, pq.2.2)))) = condEntropy P1 := by
            unfold condEntropy
            have hfst_map : (P1.prod P1).map (fun pq => (pq.1.1, (pq.1.2, pq.2.2))) =
                (P1.prod P1.snd).map (fun ab => (ab.1.1, (ab.1.2, ab.2))) := by
              apply ProbDist.ext_pmf; funext ⟨a, ea, eb⟩
              dsimp only [ProbDist.map, ProbDist.prod, ProbDist.snd]
              trans (P1.pmf (a, ea) * ∑ x : Bool, P1.pmf (x, eb))
              · rw [Fintype.sum_prod_type, Finset.sum_eq_single (a, ea)]
                · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single eb]
                  · simp only [↓reduceIte, ← Finset.mul_sum]
                  · intro eb' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro p _ hne; exact Finset.sum_eq_zero fun _ _ => by
                    rw [if_neg]; intro heq; exact hne (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1)
                · intro h; exact absurd (Finset.mem_univ _) h
              · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single (a, ea)]
                · dsimp only; rw [Finset.sum_eq_single eb]
                  · simp
                  · intro eb' _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro p _ hne; exact Finset.sum_eq_zero fun _ _ => by
                    rw [if_neg]; intro heq; exact hne (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).1)
                · intro h; exact absurd (Finset.mem_univ _) h
            have hs1 : shannonEntropy ((P1.prod P1).map (fun pq => (pq.1.1, (pq.1.2, pq.2.2)))) =
                shannonEntropy P1 + shannonEntropy P1.snd := by
              rw [hfst_map, InfoTheory.Bridge.shannonEntropy_map_injective _
                (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) (Prod.mk.inj (Prod.mk.inj h).2).2),
                InfoTheory.Bridge.shannonEntropy_prod]
            have hs2 : shannonEntropy (((P1.prod P1).map (fun pq => (pq.1.1, (pq.1.2, pq.2.2)))).snd) =
                shannonEntropy P1.snd + shannonEntropy P1.snd := by
              rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
              have hprod2 : (P1.prod P1).map (fun pq => (pq.1.2, pq.2.2)) = P1.snd.prod P1.snd := by
                apply ProbDist.ext_pmf; funext ⟨ea, eb⟩
                dsimp only [ProbDist.map, ProbDist.prod, ProbDist.snd]
                rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single ea]
                · trans (∑ a : Bool, P1.pmf (a, ea) * ∑ x : Bool, P1.pmf (x, eb))
                  · refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single eb]
                    · simp only [↓reduceIte, ← Finset.mul_sum]
                    · intro y _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · rw [← Finset.sum_mul]
                · intro ea' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              change shannonEntropy ((P1.prod P1).map (fun pq => (pq.1.2, pq.2.2))) = _
              rw [hprod2, InfoTheory.Bridge.shannonEntropy_prod]
            rw [hs1, hs2]; ring
          rw [hce_ind, hH_er1]
        · simp only [Finset.card_singleton, Nat.cast_one, one_mul]
          let e1 : (∀ _ : ({1} : Finset (Fin 2)), Bool) ≃ Bool :=
            { toFun := fun f => f ⟨1, Finset.mem_singleton_self 1⟩, invFun := fun b _ => b
              left_inv := fun f => funext fun ⟨l, hl⟩ => by have hl1 : l = 1 := Finset.mem_singleton.mp hl; subst hl1; rfl
              right_inv := fun _ => rfl }
          have h1 := condEntropy_map_prodCongr (J.map (fun t => ((fun l : ({1} : Finset (Fin 2)) => t.1 l.1), t.2.2 0)))
            e1 (Equiv.cast (show Y 0 = (Option Bool × Option Bool) from rfl))
          rw [InfoTheory.Bridge.map_comp_eq] at h1
          change condEntropy (J.map (fun t => ((fun l : ({1} : Finset (Fin 2)) => t.1 l.1), t.2.2 0))) = 1 - q
          rw [← h1]
          have h2 : J.map (fun t => (t.1 1, (t.2.2 0 : Option Bool × Option Bool))) = (P1.prod P1).map (fun pq => (pq.2.1, (pq.1.2, pq.2.2))) := by
            have := congrArg (ProbDist.map (fun p : (Bool × Bool) × (Option Bool × Option Bool) => (p.1.2, p.2))) hJ_prod
            rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at this; exact this
          have hcomp : J.map ((fun x : (∀ _ : ({1} : Finset (Fin 2)), Bool) × Y 0 => (e1 x.1, (Equiv.cast (show Y 0 = (Option Bool × Option Bool) from rfl)) x.2)) ∘
              (fun t => ((fun l : ({1} : Finset (Fin 2)) => t.1 l.1), t.2.2 0))) =
              J.map (fun t => (t.1 1, (t.2.2 0 : Option Bool × Option Bool))) := rfl
          refine (congrArg condEntropy hcomp).trans ?_
          rw [h2]
          have hce_ind : condEntropy ((P1.prod P1).map (fun pq => (pq.2.1, (pq.1.2, pq.2.2)))) = condEntropy P1 := by
            unfold condEntropy
            have hfst_map : (P1.prod P1).map (fun pq => (pq.2.1, (pq.1.2, pq.2.2))) =
                (P1.snd.prod P1).map (fun ab => (ab.2.1, (ab.1, ab.2.2))) := by
              apply ProbDist.ext_pmf; funext ⟨b, ea, eb⟩
              dsimp only [ProbDist.map, ProbDist.prod, ProbDist.snd]
              trans ((∑ x : Bool, P1.pmf (x, ea)) * P1.pmf (b, eb))
              · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (b, eb)]
                · dsimp only; rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single ea]
                  · simp only [↓reduceIte, ← Finset.sum_mul]
                  · intro ea' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro p _ hne; exact Finset.sum_eq_zero fun _ _ => by
                    rw [if_neg]; intro heq; exact hne (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).2)
                · intro h; exact absurd (Finset.mem_univ _) h
              · symm; rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single (b, eb)]
                · dsimp only; rw [Finset.sum_eq_single ea]
                  · simp
                  · intro ea' _ hne; simp [hne]
                  · intro h; exact absurd (Finset.mem_univ _) h
                · intro p _ hne; exact Finset.sum_eq_zero fun _ _ => by
                    rw [if_neg]; intro heq; exact hne (Prod.ext (Prod.mk.inj heq).1 (Prod.mk.inj (Prod.mk.inj heq).2).2)
                · intro h; exact absurd (Finset.mem_univ _) h
            have hs1 : shannonEntropy ((P1.prod P1).map (fun pq => (pq.2.1, (pq.1.2, pq.2.2)))) =
                shannonEntropy P1.snd + shannonEntropy P1 := by
              rw [hfst_map, InfoTheory.Bridge.shannonEntropy_map_injective _
                (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2)),
                InfoTheory.Bridge.shannonEntropy_prod]
            have hs2 : shannonEntropy (((P1.prod P1).map (fun pq => (pq.2.1, (pq.1.2, pq.2.2)))).snd) =
                shannonEntropy P1.snd + shannonEntropy P1.snd := by
              rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
              have hprod2 : (P1.prod P1).map (fun pq => (pq.1.2, pq.2.2)) = P1.snd.prod P1.snd := by
                apply ProbDist.ext_pmf; funext ⟨ea, eb⟩
                dsimp only [ProbDist.map, ProbDist.prod, ProbDist.snd]
                rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single ea]
                · trans (∑ a : Bool, P1.pmf (a, ea) * ∑ x : Bool, P1.pmf (x, eb))
                  · refine Finset.sum_congr rfl fun a _ => ?_
                    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single eb]
                    · simp only [↓reduceIte, ← Finset.mul_sum]
                    · intro y _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                    · intro h; exact absurd (Finset.mem_univ _) h
                  · rw [← Finset.sum_mul]
                · intro ea' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              change shannonEntropy ((P1.prod P1).map (fun pq => (pq.1.2, pq.2.2))) = _
              rw [hprod2, InfoTheory.Bridge.shannonEntropy_prod]
            rw [hs1, hs2]; ring
          rw [hce_ind, hH_er1]
        · simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
          let e2 : (∀ _ : (Finset.univ : Finset (Fin 2)), Bool) ≃ Bool × Bool :=
            { toFun := fun f => (f ⟨0, Finset.mem_univ _⟩, f ⟨1, Finset.mem_univ _⟩)
              invFun := fun p l => if l.1 = 0 then p.1 else p.2
              left_inv := fun f => funext fun ⟨l, hl⟩ => by fin_cases l <;> rfl
              right_inv := fun ⟨_, _⟩ => rfl }
          have h1 := condEntropy_map_prodCongr (J.map (fun t => ((fun l : (Finset.univ : Finset (Fin 2)) => t.1 l.1), t.2.2 0)))
            e2 (Equiv.cast (show Y 0 = (Option Bool × Option Bool) from rfl))
          rw [InfoTheory.Bridge.map_comp_eq] at h1
          change condEntropy (J.map (fun t => ((fun l : (Finset.univ : Finset (Fin 2)) => t.1 l.1), t.2.2 0))) = 2 * (1 - q)
          rw [← h1]
          have hcomp : J.map ((fun x : (∀ _ : (Finset.univ : Finset (Fin 2)), Bool) × Y 0 => (e2 x.1, (Equiv.cast (show Y 0 = (Option Bool × Option Bool) from rfl)) x.2)) ∘
              (fun t => ((fun l : (Finset.univ : Finset (Fin 2)) => t.1 l.1), t.2.2 0))) =
              J.map (fun t => ((t.1 0, t.1 1), (t.2.2 0 : Option Bool × Option Bool))) := rfl
          refine (congrArg condEntropy hcomp).trans ?_
          rw [hJ_prod, condEntropy_prod, hH_er1]; ring
      rw [hce_S]
      have hsumR : ∑ l ∈ Sᶜ, R l = ((Sᶜ).card : ℝ) * (1 - q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      rw [hsumR]
      have hsc : (S.card : ℝ) + ((Sᶜ).card : ℝ) = 2 := by
        have := Finset.card_add_card_compl S; rw [Fintype.card_fin] at this; exact_mod_cast this
      nlinarith
    have hv1 : v 1 = sourceHY P 0 - parallelPhiConst (J.map fun t => t.1) R + parallelPhi (J.map fun t => (t.1, t.2.2 0)) R := rfl
    have hv2 : v 2 = sourceHY P 1 - parallelPhiConst (J.map fun t => t.1) R + parallelPhi (J.map fun t => (t.1, t.2.2 1)) R := rfl
    have hv3 : v 3 = sourceHY P 2 - parallelPhiConst (J.map fun t => t.1) R + parallelPhi (J.map fun t => (t.1, t.2.2 2)) R := rfl
    unfold dot w; rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
    rw [hv1, hv2, hv3, hHY1_eq, hHY2_eq, hphiC]
    dsimp only [c]; nlinarith
  have hsup_eq : kSourceSupport P w = c + 2 * (1 - q) := by
    obtain ⟨v, hv_det, hv_dot⟩ := hRparDet_att
    have hv_reg : v ∈ kSourceRegion P := by
      rcases hv_det with ⟨d, hd, V, _, _, g, R, hR, rfl⟩
      exact RparStoch_clconv_subset_kSourceRegion P (subset_closure (subset_convexHull ℝ _ ⟨d, hd, V, inferInstance, _, R, hR, rfl⟩))
    exact le_antisymm hconv (hv_dot ▸ dot_le_kSourceSupport P w hv_reg)
  -- Step 4: Upper bound on conv ⋃_m Rm P m via prod_erasure_mi_ge!
  have hRm_le : ∀ v ∈ ⋃ m : ℕ, Rm P m, dot w v ≤ c + max (1 - q) (2 - 3 * q) := by
    rintro v hv
    rw [Set.mem_iUnion] at hv
    rcases hv with ⟨r, C, cvec, ⟨hc0, hcf⟩, rfl⟩
    -- Obtain winning stages sB (for Y_1 = B) and sA (for Y_2 = A) in Fin (r + 2)
    obtain ⟨sB, _, hsB⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun s : Fin (r + 2) => condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s t))) + cvec s)
    obtain ⟨sA, _, hsA⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun s : Fin (r + 2) => condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal s t))) + cvec s)
    -- Express g_j = H(Y_j) - v_j!
    let g1 := sourceHY P 0 - C.tuple cvec 1
    let g2 := sourceHY P 1 - C.tuple cvec 2
    let g3 := sourceHY P 2 - C.tuple cvec 3
    have hg1_nn : 0 ≤ g1 := by
      dsimp only [g1]
      have hle := Finset.inf'_le (f := fun s : Fin (r + 2) =>
        condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s t))) + cvec s) (Finset.mem_univ 0)
      have hH0 : condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 0 t))) = sourceHY P 0 := by
        let eU : C.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
        have h := condEntropy_map_prodCongr (C.joint.map (fun t => (t.2.2 0, C.stageVal 0 t))) (Equiv.refl _) eU
        rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
        have hm : C.joint.map (fun t => t.2.2 0) = P.map (fun t => t.2 0) := by
          have h' := congrArg (ProbDist.map (fun xy : (Bool × Bool) × (∀ j : Fin 3, Y j) => xy.2 0)) C.margXY
          rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
        rw [← h]
        change shannonEntropy (C.joint.map (fun t => t.2.2 0)) = sourceHY P 0
        rw [hm]; rfl
      have hle' : C.tuple cvec 1 ≤ condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal 0 t))) + cvec 0 := hle
      rw [hc0, hH0, add_zero] at hle'; linarith
    -- For every stage s, α s = I(U_s; A) ∈ [0, 1], β s = I(U_s; B) ∈ [0, 1], ι s = I(U_s; Y_0) ≥ q(α s + β s)!
    let α : Fin (r + 2) → ℝ := fun s => mutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.2 2)))
    let β : Fin (r + 2) → ℝ := fun s => mutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.2 1)))
    let ι : Fin (r + 2) → ℝ := fun s => mutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.2 0)))
    have hmi_stage : ∀ (j : Fin 3) (s : Fin (r + 2)),
        mutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.2 j))) =
        sourceHY P j - condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) := by
      intro j s
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (C.joint.map (fun t => (C.stageVal s t, t.2.2 j))).map Prod.swap = C.joint.map (fun t => (t.2.2 j, C.stageVal s t)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))).fst = P.map (fun t => t.2 j) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have h' := congrArg (ProbDist.map (fun xy : (Bool × Bool) × (∀ j : Fin 3, Y j) => xy.2 j)) C.margXY
        rw [InfoTheory.Bridge.map_comp_eq] at h'; exact h'
      rw [hsw, hfst]; rfl
    -- By prod_erasure_mi_ge, ι s ≥ q * (α s + β s) for every s!
    have hι_ge : ∀ s : Fin (r + 2), q * (α s + β s) ≤ ι s := by
      intro s
      have hmap_id_C : C.joint.map (fun t => (t.1, t.2.1, t.2.2)) = C.joint := by
        apply ProbDist.ext_pmf; funext ⟨u, x, y⟩; dsimp only [ProbDist.map]
        rw [Finset.sum_eq_single (u, x, y)]
        · simp
        · intro t _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmk_C : IsMarkovChain C.joint := by
        have := C.markovY; rwa [hmap_id_C] at this
      obtain ⟨QU, hQU⟩ := exists_channel_of_markov P C.joint C.margXY hmk_C
      -- U_s is a deterministic function of (U_1, ..., U_r, X) — construct channel Qs : Channel (Bool × Bool) (C.stageType s)!
      let ys0 : ∀ j : Fin 3, Y j := fin3OutEquiv (Option Bool × Option Bool) Bool Bool ((none, none), false, false)
      let Qs : Channel (Bool × Bool) (C.stageType s) := fun x =>
        (QU x).map (fun u => C.stageVal s (u, x, ys0))
      have hQs_eq : C.joint.map (fun t => (C.stageVal s t, t.2.1, t.2.2 0)) =
          { pmf := fun t => (jointOfChannel (ProbDist.uniform (α := Bool × Bool))
              (fun ab => (erasureChannel q hq0.le hq1.le ab.1).prod (erasureChannel q hq0.le hq1.le ab.2))).pmf (t.2.1, t.2.2) * (Qs t.2.1).pmf t.1
            nonneg := fun t => mul_nonneg ((jointOfChannel _ _).nonneg _) ((Qs _).nonneg _)
            sum_one := by
              rw [Fintype.sum_prod_type, Finset.sum_comm]
              simp_rw [← Finset.mul_sum, (Qs _).sum_one, mul_one]; exact (jointOfChannel _ _).sum_one } := by
        rw [← hQU]
        apply ProbDist.ext_pmf; funext ⟨us, ab, y0⟩
        dsimp only [ProbDist.map, coupleAux, Qs, jointOfChannel]
        rw [Fintype.sum_prod_type]
        have hP0 : P.map (fun t => (t.1, t.2 0)) =
            jointOfChannel (ProbDist.uniform (α := Bool × Bool))
              (fun ab => (erasureChannel q hq0.le hq1.le ab.1).prod (erasureChannel q hq0.le hq1.le ab.2)) := by
          apply ProbDist.ext_pmf; funext ⟨x, eaeb⟩
          dsimp only [P, ProbDist.map, jointOfChannel]
          rw [Fintype.sum_prod_type]; dsimp only
          rw [Finset.sum_eq_single x]
          · trans ((ProbDist.uniform (α := Bool × Bool)).pmf x *
              ∑ ys : ∀ j : Fin 3, Y j, if ys 0 = eaeb then (W x).pmf ys else 0)
            · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => by split_ifs <;> simp_all
            · congr 1; dsimp only [W]
              let e := fin3OutEquiv (Option Bool × Option Bool) Bool Bool
              let d := ((erasureChannel q hq0.le hq1.le x.1).prod (erasureChannel q hq0.le hq1.le x.2)).prod
                ((pointMass x.2).prod (pointMass x.1))
              have hmap_e : ∀ z, (d.map e).pmf (e z) = d.pmf z := fun z => by
                dsimp only [ProbDist.map]; rw [Finset.sum_eq_single z]
                · simp
                · intro z' _ hne; simp [e.injective.ne hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              have heq := (Fintype.sum_equiv e (fun z => if (e z) 0 = eaeb then d.pmf z else 0)
                (fun ys => if ys 0 = eaeb then (d.map e).pmf ys else 0) (fun z => by rw [hmap_e z])).symm
              rw [heq]
              change (d.map Prod.fst).pmf eaeb = _
              rw [← fst_eq_map, probDist_prod_fst_local]
          · intro x' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hP0_val : (ProbDist.uniform (α := Bool × Bool)).pmf ab *
            ((erasureChannel q hq0.le hq1.le ab.1).prod (erasureChannel q hq0.le hq1.le ab.2)).pmf y0 =
            (P.map (fun t => (t.1, t.2 0))).pmf (ab, y0) :=
          (congrArg (fun d => d.pmf (ab, (y0 : Option Bool × Option Bool))) hP0).symm
        erw [hP0_val]; dsimp only [ProbDist.map]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Fintype.sum_prod_type, Finset.sum_eq_single ab]
        · rw [Fintype.sum_prod_type, Finset.sum_eq_single ab]
          · rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ys _ => ?_
            have hsv : C.stageVal s (u, ab, ys) = C.stageVal s (u, ab, ys0) := rfl
            by_cases h1 : C.stageVal s (u, ab, ys0) = us
            · by_cases h2 : ys 0 = y0 <;> simp [hsv, h1, h2]
            · simp [hsv, h1]
          · intro ab' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro ab' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hge := prod_erasure_mi_ge hq0.le hq1.le Qs
      -- Match the 3 mutual informations with α s, β s, ι s!
      have h_a : C.joint.map (fun t => (C.stageVal s t, t.2.2 2)) = C.joint.map (fun t => (C.stageVal s t, t.2.1.1)) := by
        apply ProbDist.ext_pmf; funext ⟨us, a⟩
        dsimp only [ProbDist.map]; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : C.joint.pmf t = 0
        · simp [ht]
        · have h2 : t.2.2 2 = t.2.1.1 := by
            by_contra hne; apply ht
            have hP0 : P.pmf t.2 = 0 := by
              dsimp only [P, W, jointOfChannel]
              have : ((((erasureChannel q hq0.le hq1.le t.2.1.1).prod (erasureChannel q hq0.le hq1.le t.2.1.2)).prod
                  ((pointMass t.2.1.2).prod (pointMass t.2.1.1))).map (fin3OutEquiv _ _ _)).pmf t.2.2 = 0 := by
                dsimp only [ProbDist.map]; refine Finset.sum_eq_zero fun x _ => ?_
                by_cases heq : fin3OutEquiv _ _ _ x = t.2.2
                · rw [if_pos heq]; have : x.2.2 ≠ t.2.1.1 := by rw [← heq] at hne; exact hne
                  simp [ProbDist.prod, pointMass, this]
                · rw [if_neg heq]
              simp [this]
            have hle : C.joint.pmf t ≤ P.pmf t.2 := by
              have hpmf := congrArg (fun d => d.pmf t.2) C.margXY
              rw [← hpmf]; dsimp only [ProbDist.map]
              have := Finset.single_le_sum (f := fun t' => if (t'.2.1, t'.2.2) = t.2 then C.joint.pmf t' else 0)
                (fun t' _ => by split_ifs; exact C.joint.nonneg t'; exact le_rfl) (Finset.mem_univ t)
              simpa using this
            exact le_antisymm (by linarith) (C.joint.nonneg t)
          by_cases h1 : (C.stageVal s t, t.2.1.1) = (us, a)
          · have h1' : (C.stageVal s t, t.2.2 2) = (us, a) := by rw [h2]; exact h1
            rw [if_pos h1', if_pos h1]
          · have h1' : (C.stageVal s t, t.2.2 2) ≠ (us, a) := by rw [h2]; exact h1
            rw [if_neg h1', if_neg h1]
      have h_b : C.joint.map (fun t => (C.stageVal s t, t.2.2 1)) = C.joint.map (fun t => (C.stageVal s t, t.2.1.2)) := by
        apply ProbDist.ext_pmf; funext ⟨us, b⟩
        dsimp only [ProbDist.map]; refine Finset.sum_congr rfl fun t _ => ?_
        by_cases ht : C.joint.pmf t = 0
        · simp [ht]
        · have h2 : t.2.2 1 = t.2.1.2 := by
            by_contra hne; apply ht
            have hP0 : P.pmf t.2 = 0 := by
              dsimp only [P, W, jointOfChannel]
              have : ((((erasureChannel q hq0.le hq1.le t.2.1.1).prod (erasureChannel q hq0.le hq1.le t.2.1.2)).prod
                  ((pointMass t.2.1.2).prod (pointMass t.2.1.1))).map (fin3OutEquiv _ _ _)).pmf t.2.2 = 0 := by
                dsimp only [ProbDist.map]; refine Finset.sum_eq_zero fun x _ => ?_
                by_cases heq : fin3OutEquiv _ _ _ x = t.2.2
                · rw [if_pos heq]; have : x.2.1 ≠ t.2.1.2 := by rw [← heq] at hne; exact hne
                  simp [ProbDist.prod, pointMass, this]
                · rw [if_neg heq]
              simp [this]
            have hle : C.joint.pmf t ≤ P.pmf t.2 := by
              have hpmf := congrArg (fun d => d.pmf t.2) C.margXY
              rw [← hpmf]; dsimp only [ProbDist.map]
              have := Finset.single_le_sum (f := fun t' => if (t'.2.1, t'.2.2) = t.2 then C.joint.pmf t' else 0)
                (fun t' _ => by split_ifs; exact C.joint.nonneg t'; exact le_rfl) (Finset.mem_univ t)
              simpa using this
            exact le_antisymm (by linarith) (C.joint.nonneg t)
          by_cases h1 : (C.stageVal s t, t.2.1.2) = (us, b)
          · have h1' : (C.stageVal s t, t.2.2 1) = (us, b) := by rw [h2]; exact h1
            rw [if_pos h1', if_pos h1]
          · have h1' : (C.stageVal s t, t.2.2 1) ≠ (us, b) := by rw [h2]; exact h1
            rw [if_neg h1', if_neg h1]
      dsimp only [α, β, ι]
      rw [h_a, h_b]
      have hm1 : C.joint.map (fun t => (C.stageVal s t, t.2.1.1)) =
          (C.joint.map (fun t => (C.stageVal s t, t.2.1, t.2.2 0))).map (fun t => (t.1, t.2.1.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hm2 : C.joint.map (fun t => (C.stageVal s t, t.2.1.2)) =
          (C.joint.map (fun t => (C.stageVal s t, t.2.1, t.2.2 0))).map (fun t => (t.1, t.2.1.2)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hm0 : C.joint.map (fun t => (C.stageVal s t, t.2.2 0)) =
          (C.joint.map (fun t => (C.stageVal s t, t.2.1, t.2.2 0))).map (fun t => (t.1, t.2.2)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hm1, hm2, hm0, hQs_eq]; exact hge
    -- Monotonicity of α and β along the chain C!
    have hmono : ∀ (j : Fin 3) (s₁ s₂ : Fin (r + 2)), s₁ ≤ s₂ →
        mutualInfo (C.joint.map (fun t => (C.stageVal s₁ t, t.2.2 j))) ≤
        mutualInfo (C.joint.map (fun t => (C.stageVal s₂ t, t.2.2 j))) := by
      intro j s₁ s₂ hs
      have h1 := (nestedChain_prefix_info C).2.2 (fun xy => xy.2 j) s₁
      have h2 := (nestedChain_prefix_info C).2.2 (fun xy => xy.2 j) s₂
      rw [← h1, ← h2]
      rw [mutualInfo_comm', mutualInfo_comm' (C.joint.map (fun t => ((fun k : {k : Fin (r + 1) // k.1 < s₂.1} => C.stageVal k.1.succ t), t.2.2 j))),
        InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
      have hle := mutualInfo_map_snd_le_local
        (C.joint.map (fun t => (t.2.2 j, (fun k : {k : Fin (r + 1) // k.1 < s₂.1} => C.stageVal k.1.succ t))))
        (fun p (k : {k : Fin (r + 1) // k.1 < s₁.1}) => p ⟨k.1, lt_of_lt_of_le k.2 hs⟩)
      rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle
    -- Bounds α s, β s ∈ [0, 1]
    have hα_bd : ∀ s, 0 ≤ α s ∧ α s ≤ 1 := fun s =>
      ⟨InfoTheory.Bridge.mutualInfo_nonneg _, by dsimp only [α]; rw [hmi_stage 2 s, hHY2_eq]; linarith [condEntropy_nonneg (C.joint.map (fun t => (t.2.2 2, C.stageVal s t)))]⟩
    have hβ_bd : ∀ s, 0 ≤ β s ∧ β s ≤ 1 := fun s =>
      ⟨InfoTheory.Bridge.mutualInfo_nonneg _, by dsimp only [β]; rw [hmi_stage 1 s, hHY1_eq]; linarith [condEntropy_nonneg (C.joint.map (fun t => (t.2.2 1, C.stageVal s t)))]⟩
    -- Subtract g1 ≥ ι s - c s at sA and sB!
    have hg1_s : ∀ s : Fin (r + 2), ι s - cvec s ≤ g1 := fun s => by
      dsimp only [g1, ι]; rw [hmi_stage 0 s]
      have hle : C.tuple cvec 1 ≤ condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s t))) + cvec s :=
        Finset.inf'_le _ (Finset.mem_univ s)
      linarith
    have hg2_eq : g2 = β sB - cvec sB := by
      dsimp only [g2, β]; rw [hmi_stage 1 sB]
      have htv : C.tuple cvec 2 = condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal sB t))) + cvec sB := hsB
      linarith
    have hg3_eq : g3 = α sA - cvec sA := by
      dsimp only [g3, α]; rw [hmi_stage 2 sA]
      have htv : C.tuple cvec 3 = condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal sA t))) + cvec sA := hsA
      linarith
    have hdot_eq : dot w (C.tuple cvec) = c + g2 + g3 - b₁ * g1 := by
      unfold dot w c g1 g2 g3; rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, hHY1_eq, hHY2_eq]; ring
    have hsum_le : dot w (C.tuple cvec) ≤ c + ((1 - q) * α sA - q * β sA) + ((1 - q) * β sB - q * α sB) := by
      have hA := hg1_s sA; have hB := hg1_s sB
      have hιA := hι_ge sA; have hιB := hι_ge sB
      rw [hdot_eq, hg2_eq, hg3_eq]; nlinarith
    rcases le_total sA sB with hle | hle
    · have hα_le : α sA ≤ α sB := hmono 2 sA sB hle
      have hβA_nn := (hβ_bd sA).1; have hαB := hα_bd sB; have hβB := hβ_bd sB
      have hcomb : ((1 - q) * α sA - q * β sA) + ((1 - q) * β sB - q * α sB) ≤
          (1 - 2 * q) * α sB + (1 - q) * β sB := by nlinarith
      have hmax_bd : (1 - 2 * q) * α sB + (1 - q) * β sB ≤ max (1 - q) (2 - 3 * q) := by
        rcases le_total (1 - 2 * q) 0 with h12 | h12
        · exact le_trans (by nlinarith) (le_max_left _ _)
        · exact le_trans (by nlinarith) (le_max_right _ _)
      linarith
    · have hβ_le : β sB ≤ β sA := hmono 1 sB sA hle
      have hαB_nn := (hα_bd sB).1; have hαA := hα_bd sA; have hβA := hβ_bd sA
      have hcomb : ((1 - q) * α sA - q * β sA) + ((1 - q) * β sB - q * α sB) ≤
          (1 - 2 * q) * β sA + (1 - q) * α sA := by nlinarith
      have hmax_bd : (1 - 2 * q) * β sA + (1 - q) * α sA ≤ max (1 - q) (2 - 3 * q) := by
        rcases le_total (1 - 2 * q) 0 with h12 | h12
        · exact le_trans (by nlinarith) (le_max_left _ _)
        · exact le_trans (by nlinarith) (le_max_right _ _)
      linarith
  have hcvx : Convex ℝ { v : Fin 4 → ℝ | dot w v ≤ c + max (1 - q) (2 - 3 * q) } := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    have hu₁' : dot w u₁ ≤ c + max (1 - q) (2 - 3 * q) := hu₁
    have hu₂' : dot w u₂ ≤ c + max (1 - q) (2 - 3 * q) := hu₂
    change dot w (a • u₁ + b • u₂) ≤ c + max (1 - q) (2 - 3 * q)
    have hlin : dot w (a • u₁ + b • u₂) = a * dot w u₁ + b * dot w u₂ := by
      unfold dot
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin]
    have h1 := mul_le_mul_of_nonneg_left hu₁' ha
    have h2 := mul_le_mul_of_nonneg_left hu₂' hb
    calc a * dot w u₁ + b * dot w u₂
        ≤ a * (c + max (1 - q) (2 - 3 * q)) + b * (c + max (1 - q) (2 - 3 * q)) := add_le_add h1 h2
      _ = (a + b) * (c + max (1 - q) (2 - 3 * q)) := by ring
      _ = c + max (1 - q) (2 - 3 * q) := by rw [hab, one_mul]
  have hRm_sub : (⋃ m : ℕ, Rm P m) ⊆ { v : Fin 4 → ℝ | dot w v ≤ c + max (1 - q) (2 - 3 * q) } := hRm_le
  have hbound := convexHull_min hRm_sub hcvx
  have hgap : c + max (1 - q) (2 - 3 * q) < c + 2 * (1 - q) := by
    rw [add_lt_add_iff_left, max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hGapValue : c + 2 * (1 - q) - (c + max (1 - q) (2 - 3 * q)) =
      min q (1 - q) := by
    rcases le_total q (1 - q) with h | h
    · rw [max_eq_right (by linarith), min_eq_left h]
      ring
    · rw [max_eq_left (by linarith), min_eq_right h]
      ring
  have hConstant : c = 2 * b₁ * (binaryEntropy q + q) - 2 := by
    let W₁ : Channel (Bool × Bool) (Option Bool × Option Bool) := fun ab =>
      (erasureChannel q hq0.le hq1.le ab.1).prod (erasureChannel q hq0.le hq1.le ab.2)
    have hRow (ab : Bool × Bool) : (W ab).map (fun y => y 0) = W₁ ab := by
      dsimp only [W]
      rw [InfoTheory.Bridge.map_comp_eq]
      change ((W₁ ab).prod ((pointMass ab.2).prod (pointMass ab.1))).map Prod.fst = _
      rw [← fst_eq_map, probDist_prod_fst_local]
    have hOut : P.map (fun t => t.2 0) = pushforward (ProbDist.uniform (α := Bool × Bool)) W₁ := by
      apply ProbDist.ext_pmf
      funext y
      dsimp only [P, ProbDist.map, pushforward, ProbDist.snd, jointOfChannel]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ab _ => ?_
      rw [← hRow ab]
      dsimp only [ProbDist.map]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases h : u 0 = y <;> simp [h]
    have hUniform : (ProbDist.uniform (α := Bool × Bool)) =
        (ProbDist.uniform (α := Bool)).prod (ProbDist.uniform (α := Bool)) := by
      apply ProbDist.ext_pmf
      funext ab
      norm_num [ProbDist.prod, ProbDist.uniform, Fintype.card_prod, Fintype.card_bool]
    have hFormula := prod_erasure_entropy hq0.le hq1.le (ProbDist.uniform (α := Bool × Bool))
    change shannonEntropy (pushforward (ProbDist.uniform (α := Bool × Bool)) W₁) = _ at hFormula
    dsimp only [c, sourceHY]
    rw [hOut]
    erw [hFormula]
    rw [hUniform, InfoTheory.Bridge.shannonEntropy_prod, probDist_prod_fst_local,
      probDist_prod_snd_local, hH_bool]
    ring
  refine ⟨hsup_eq, hRparDet_att, hbound, hgap, ?_,
    (chain_det_hull_subset_stoch P).trans (RparStoch_clconv_subset_kSourceRegion P),
    hConstant, hGapValue⟩
  apply (Set.ssubset_iff_of_subset
    ((convexHull_mono Set.subset_union_right).trans subset_closure)).mpr
  obtain ⟨v, hv, hval⟩ := hRparDet_att
  refine ⟨v, subset_closure (subset_convexHull ℝ _ (Or.inl hv)), ?_⟩
  intro hv'
  have hle := hbound hv'
  change dot w v ≤ c + max (1 - q) (2 - 3 * q) at hle
  rw [hval] at hle
  exact (not_lt_of_ge hle) hgap

set_option maxHeartbeats 1100000 in
/-- Explicit numerical specialization of **Theorem 3(c)** at `q = 1/2`, `b₁ = 2`:
    `s_P(w) = 5` (attained in `RparDet P`) versus `sup_{conv ⋃_m R_m} w · v = 9/2`,
attained in `Rm P 1` by exposing the first bit and binning at half a bit. -/
theorem hierarchy_part_c_half :
    let Y : Fin 3 → Type := Fin3Out (Option Bool × Option Bool) Bool Bool
    let W : Channel (Bool × Bool) (∀ j : Fin 3, Y j) := fun ab =>
      (((erasureChannel (1 / 2) (by norm_num) (by norm_num) ab.1).prod
        (erasureChannel (1 / 2) (by norm_num) (by norm_num) ab.2)).prod
        ((pointMass ab.2).prod (pointMass ab.1))).map
        (fin3OutEquiv (Option Bool × Option Bool) Bool Bool)
    let P : ProbDist ((Bool × Bool) × (∀ j : Fin 3, Y j)) := jointOfChannel (ProbDist.uniform (α := Bool × Bool)) W
    let w : Fin 4 → ℝ := ![0, 2, -1, -1]
    kSourceSupport P w = 5 ∧
    (∃ v ∈ RparDet P, dot w v = 5) ∧
    (∀ v ∈ convexHull ℝ (⋃ m : ℕ, Rm P m), dot w v ≤ 9 / 2) ∧
    (∃ v ∈ Rm P 1, dot w v = 9 / 2) := by
  have hmain := hierarchy_part_c (q := 1 / 2) (b₁ := 2) (by norm_num) (by norm_num) (by norm_num)
  classical
  dsimp only at hmain ⊢
  -- Compute sourceHY P 0 = 3 (since E_{1/2}(A) and E_{1/2}(B) are independent with entropy 3/2 each!)
  let Y : Fin 3 → Type := Fin3Out (Option Bool × Option Bool) Bool Bool
  let W : Channel (Bool × Bool) (∀ j : Fin 3, Y j) := fun ab =>
    (((erasureChannel (1 / 2) (by norm_num) (by norm_num) ab.1).prod
      (erasureChannel (1 / 2) (by norm_num) (by norm_num) ab.2)).prod
      ((pointMass ab.2).prod (pointMass ab.1))).map
      (fin3OutEquiv (Option Bool × Option Bool) Bool Bool)
  let P : ProbDist ((Bool × Bool) × (∀ j : Fin 3, Y j)) := jointOfChannel (ProbDist.uniform (α := Bool × Bool)) W
  let μ : ProbDist Bool := ProbDist.uniform
  let post (a : Bool) : ProbDist (Bool × Bool) := (pointMass a).prod μ
  let E : Channel Bool (Option Bool) := erasureChannel (1 / 2) (by norm_num) (by norm_num)
  let D (ab : Bool × Bool) := ((E ab.1).prod (E ab.2)).prod
    ((pointMass ab.2).prod (pointMass ab.1))
  have hPX : P.fst = μ.prod μ := by
    apply ProbDist.ext_pmf; funext ab
    change (∑ y, (ProbDist.uniform (α := Bool × Bool)).pmf ab * (W ab).pmf y) =
      μ.pmf ab.1 * μ.pmf ab.2
    rw [← Finset.mul_sum, (W ab).sum_one, mul_one]
    norm_num [μ, ProbDist.uniform, Fintype.card_prod, Fintype.card_bool]
  have havg (ab : Bool × Bool) : P.fst.pmf ab = ∑ a, μ.pmf a * (post a).pmf ab := by
    rw [hPX, Fintype.sum_bool]
    rcases ab with ⟨a, b⟩
    cases a <;> norm_num [post, μ, ProbDist.prod, ProbDist.uniform, pointMass, Fintype.card_bool]
  have hchannel (j : Fin 3) (ab : Bool × Bool) :
      sourceChannel P j ab = (W ab).map (fun y => y j) := by
    apply ProbDist.ext_pmf; funext y
    have heq := congrArg (fun d => d.pmf (ab, y)) (sourceChannel_joint P j)
    change (P.map (fun t => (t.1, t.2 j))).pmf (ab, y) =
      P.fst.pmf ab * (sourceChannel P j ab).pmf y at heq
    have hPab : P.fst.pmf ab = 1 / 4 := by
      rw [hPX]; norm_num [μ, ProbDist.prod, ProbDist.uniform, Fintype.card_bool]
    have hmap : (P.map (fun t => (t.1, t.2 j))).pmf (ab, y) =
        (1 / 4 : ℝ) * ((W ab).map (fun ys => ys j)).pmf y := by
      dsimp only [P, ProbDist.map, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ab]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ys _ => ?_
        by_cases h : ys j = y <;> simp [h, ProbDist.uniform, Fintype.card_prod, Fintype.card_bool] <;> ring
      · intro ab' _ hne
        exact Finset.sum_eq_zero fun ys _ => by simp [hne]
      · intro h
        exact (h (Finset.mem_univ _)).elim
    rw [hPab, hmap] at heq
    linarith
  have hc0 : sourceChannel P 0 = fun ab => (E ab.1).prod (E ab.2) := by
    funext ab
    rw [hchannel]
    change ((D ab).map (fin3OutEquiv _ _ _)).map (fun y => y 0) = _
    rw [InfoTheory.Bridge.map_comp_eq]
    change (D ab).map Prod.fst = _
    rw [← fst_eq_map, probDist_prod_fst_local]
  have htail (ab : Bool × Bool) :
      (D ab).map Prod.snd = (pointMass ab.2).prod (pointMass ab.1) := by
    rw [← snd_eq_map]
    exact probDist_prod_snd_local _ _
  have hc1 : sourceChannel P 1 = fun ab => @pointMass Bool Bool.fintype instDecidableEqBool ab.2 := by
    funext ab
    rw [hchannel]
    change ((D ab).map (fin3OutEquiv _ _ _)).map (fun y => y 1) = _
    rw [InfoTheory.Bridge.map_comp_eq]
    change (D ab).map (Prod.fst ∘ Prod.snd) = _
    rw [← InfoTheory.Bridge.map_comp_eq, htail ab, ← fst_eq_map, probDist_prod_fst_local]
    all_goals
      apply ProbDist.ext_pmf
      funext b
      by_cases h : b = ab.2 <;> simp [pointMass, h] <;> first | rfl | exact h
  have hc2 : sourceChannel P 2 = fun ab => @pointMass Bool Bool.fintype instDecidableEqBool ab.1 := by
    funext ab
    rw [hchannel]
    change ((D ab).map (fin3OutEquiv _ _ _)).map (fun y => y 2) = _
    rw [InfoTheory.Bridge.map_comp_eq]
    change (D ab).map (Prod.snd ∘ Prod.snd) = _
    rw [← InfoTheory.Bridge.map_comp_eq, htail ab, ← snd_eq_map, probDist_prod_snd_local]
    all_goals
      apply ProbDist.ext_pmf
      funext b
      by_cases h : b = ab.1 <;> simp [pointMass, h] <;> first | rfl | exact h
  have hdet (p : ProbDist (Bool × Bool)) (f : Bool × Bool → Bool) :
      pushforward p (fun ab => pointMass (f ab)) = p.map f := by
    apply ProbDist.ext_pmf; funext b
    dsimp only [pushforward, jointOfChannel, ProbDist.snd, ProbDist.map, pointMass]
    refine Finset.sum_congr rfl fun ab _ => ?_
    by_cases h : f ab = b
    · simp [h]
    · simp [h, Ne.symm h]
  have hdet1 (p : ProbDist (Bool × Bool)) :
      pushforward p (fun ab => pointMass ab.2) = p.snd :=
    (hdet p Prod.snd).trans (snd_eq_map p).symm
  have hdet2 (p : ProbDist (Bool × Bool)) :
      pushforward p (fun ab => pointMass ab.1) = p.fst :=
    (hdet p Prod.fst).trans (fst_eq_map p).symm
  have hY (j : Fin 3) : sourceHY P j = shannonEntropy (pushforward P.fst (sourceChannel P j)) := by
    have h := congrArg ProbDist.snd (sourceChannel_joint P j)
    rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq] at h
    exact congrArg shannonEntropy h
  have hμ : shannonEntropy μ = 1 := by
    rw [InfoTheory.Known.shannonEntropy_uniform]
    have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    norm_num [log2, Fintype.card_bool, hlog]
  have hpoint (a : Bool) : shannonEntropy (pointMass a) = 0 := by
    cases a <;> norm_num [shannonEntropy, Fintype.sum_bool, pointMass, negPLogP, log2]
  have hpost (a : Bool) : shannonEntropy (post a) = 1 := by
    change shannonEntropy ((pointMass a).prod μ) = 1
    rw [InfoTheory.Bridge.shannonEntropy_prod, hpoint, hμ, zero_add]
  have hEProd (p : ProbDist (Bool × Bool)) :
      shannonEntropy (pushforward p (fun ab => (E ab.1).prod (E ab.2))) =
        2 * binaryEntropy (1 / 2) + (1 / 2 : ℝ) ^ 2 * shannonEntropy p +
          (1 / 2 : ℝ) * (1 - 1 / 2) * (shannonEntropy p.fst + shannonEntropy p.snd) :=
    prod_erasure_entropy (q := 1 / 2) (by norm_num) (by norm_num) p
  have hHY0 : sourceHY P 0 = 3 := by
    rw [hY, hc0, hPX]
    erw [hEProd (μ.prod μ)]
    rw [InfoTheory.Known.binaryEntropy_half, InfoTheory.Bridge.shannonEntropy_prod,
      probDist_prod_fst_local, probDist_prod_snd_local, hμ]
    norm_num
  have hDetSource1 (p : ProbDist (Bool × Bool)) :
      shannonEntropy (pushforward p (sourceChannel P 1)) = shannonEntropy p.snd := by
    have h := congrArg (fun K : Channel (Bool × Bool) (Y 1) =>
      shannonEntropy (pushforward p K)) hc1
    exact h.trans (congrArg shannonEntropy (hdet1 p))
  have hDetSource2 (p : ProbDist (Bool × Bool)) :
      shannonEntropy (pushforward p (sourceChannel P 2)) = shannonEntropy p.fst := by
    have h := congrArg (fun K : Channel (Bool × Bool) (Y 2) =>
      shannonEntropy (pushforward p K)) hc2
    exact h.trans (congrArg shannonEntropy (hdet2 p))
  have hHY1 : sourceHY P 1 = 1 := by
    calc
      _ = shannonEntropy (pushforward P.fst (sourceChannel P 1)) := hY 1
      _ = shannonEntropy P.fst.snd := hDetSource1 P.fst
      _ = 1 := by rw [hPX, probDist_prod_snd_local, hμ]
  have hHY2 : sourceHY P 2 = 1 := by
    calc
      _ = shannonEntropy (pushforward P.fst (sourceChannel P 2)) := hY 2
      _ = shannonEntropy P.fst.fst := hDetSource2 P.fst
      _ = 1 := by rw [hPX, probDist_prod_fst_local, hμ]
  let HY (j : Fin 3) := ∑ a : Bool, μ.pmf a * shannonEntropy (pushforward (post a) (sourceChannel P j))
  have hHYpost0 : HY 0 = 5 / 2 := by
    have hE (a : Bool) : shannonEntropy (pushforward (post a) (sourceChannel P 0)) = 5 / 2 := by
      rw [hc0]
      erw [hEProd (post a)]
      rw [InfoTheory.Known.binaryEntropy_half, hpost]
      simp only [post, probDist_prod_fst_local, probDist_prod_snd_local, hpoint, hμ]
      norm_num
    simp only [HY, hE, ← Finset.sum_mul, μ.sum_one, one_mul]
  have hHYpost1 : HY 1 = 1 := by
    have h (a : Bool) : shannonEntropy (pushforward (post a) (sourceChannel P 1)) = 1 := by
      refine (hDetSource1 (post a)).trans ?_
      change shannonEntropy ((pointMass a).prod μ).snd = 1
      rw [probDist_prod_snd_local, hμ]
    simp only [HY, h, mul_one, μ.sum_one]
  have hHYpost2 : HY 2 = 0 := by
    have h (a : Bool) : shannonEntropy (pushforward (post a) (sourceChannel P 2)) = 0 := by
      refine (hDetSource2 (post a)).trans ?_
      change shannonEntropy ((pointMass a).prod μ).fst = 0
      rw [probDist_prod_fst_local, hpoint]
    simp only [HY, h, mul_zero, Finset.sum_const_zero]
  have hHXpost : ∑ a, μ.pmf a * shannonEntropy (post a) = 1 := by
    simp only [hpost, mul_one, μ.sum_one]
  -- Revealing the first input bit costs its half-bit mutual information with the erasures.
  have hwitness : ![3 / 2, 3, 1, 1 / 2] ∈ Rm P 1 := by
    obtain ⟨v, hv, h0, hle, hhigh, hlow⟩ := singleStage_binned_RmBounded1 P μ post havg 0
      (by simp [Fintype.card_prod, Fintype.card_bool])
    change v 0 = (∑ a, μ.pmf a * shannonEntropy (post a)) + (sourceHY P 0 - HY 0) at h0
    change ∀ j : Fin 3, v j.succ ≤ HY j + (sourceHY P 0 - HY 0) at hle
    change ∀ j : Fin 3, sourceHY P j - HY j ≤ sourceHY P 0 - HY 0 → sourceHY P j ≤ v j.succ at hhigh
    change ∀ j : Fin 3, sourceHY P 0 - HY 0 ≤ sourceHY P j - HY j → HY j + (sourceHY P 0 - HY 0) ≤ v j.succ at hlow
    rw [hHXpost, hHY0, hHYpost0] at h0
    have hv1upper : v 1 ≤ sourceHY P 0 := by
      have h := hle 0
      change v 1 ≤ HY 0 + (sourceHY P 0 - HY 0) at h
      linarith
    have hv1 := le_antisymm hv1upper (hhigh 0 le_rfl)
    have hv2hi : sourceHY P 1 - HY 1 ≤ sourceHY P 0 - HY 0 := by
      rw [hHY0, hHY1, hHYpost0, hHYpost1]; norm_num
    have hv2upper : v 2 ≤ sourceHY P 1 := by
      obtain ⟨C, c, _, hc, rfl⟩ := hv
      change C.tuple c 2 ≤ sourceHY P 1
      exact ((kSourceRegion_universal_bounds P (Rm_subset_kSourceRegion P 1 ⟨C, c, hc, rfl⟩)).2.1 1).2
    have hv2 := le_antisymm hv2upper (hhigh 1 hv2hi)
    have hv3lo : sourceHY P 0 - HY 0 ≤ sourceHY P 2 - HY 2 := by
      rw [hHY0, hHY2, hHYpost0, hHYpost2]; norm_num
    have hv3 := le_antisymm (hle 2) (hlow 2 hv3lo)
    have heq : v = ![3 / 2, 3, 1, 1 / 2] := by
      funext i; fin_cases i
      · norm_num at h0; exact h0
      · rw [hHY0] at hv1; exact hv1
      · rw [hHY1] at hv2; exact hv2
      · rw [hHY0, hHYpost0, hHYpost2] at hv3; norm_num at hv3; exact hv3
    obtain ⟨C, c, _, hc, htuple⟩ := hv
    exact ⟨C, c, hc, heq.symm.trans htuple⟩
  have hc : 2 * sourceHY P 0 - 2 = 4 := by rw [hHY0]; norm_num
  have h1 : (2 * sourceHY P 0 - 2) + 2 * (1 - (1 / 2 : ℝ)) = 5 := by rw [hc]; norm_num
  have h2 : (2 * sourceHY P 0 - 2) + max (1 - (1 / 2 : ℝ)) (2 - 3 * (1 / 2 : ℝ)) = 9 / 2 := by rw [hc]; norm_num
  refine ⟨by rw [hmain.1, h1], ?_, ?_, ⟨_, hwitness, ?_⟩⟩
  · rcases hmain.2.1 with ⟨v, hv, hdv⟩; exact ⟨v, hv, by rw [hdv, h1]⟩
  · intro v hv; exact le_trans (hmain.2.2.1 v hv) (le_of_eq h2)
  · norm_num [dot, Fin.sum_univ_four]

end InfoTheory.PaperProofs.FourSourceEntropyBinning
