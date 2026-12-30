import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.Defs
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.BasicHelpers
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.InfoTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.MultiLetterTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ParallelBinning
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.ConverseTools
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart1b
import InfoTheory.PaperProofs.FourSourceEntropyBinningSupport.HierarchyPart2b

/-!
# Theorem 3(d) (`thm:hierarchy`): Factor-of-Two Separation

Proves Theorem 3(d) of the manuscript:
On `X = (A, B)` fair bits, `Y₁ = (E_q(A), E_q(B))` (`q = 249 / 1000`), `Y₂ = B_{1/2}(B)`,
`Y₃ = B_{1/2}(A)`, `w = ![0, 2, -1, -1]`, with `c = 2 H(Y₁) - 2` and
`d = max_{z ∈ [0, 1]} [J(z/2) - q J(z)] > 0`:
- **(i)** `s_P(w) = c + 2 d`, attained in `RparStoch P`, with `2 d ≥ 115 / 10000000` (`1.15 × 10⁻⁵`).
- **(ii)** `∀ v ∈ conv ⋃_m Rm P m, dot w v ≤ c + d`, and `∃ v ∈ Rm P 1, dot w v = c + d`.
- **(iii)** `∀ v ∈ RparDet P, dot w v ≤ c` (and `c` attained at `F = const`).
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

private lemma mutualInfo_map_fst_le_local {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : α → γ) :
    mutualInfo (P.map (fun p => (f p.1, p.2))) ≤ mutualInfo P := by
  rw [mutualInfo_comm', mutualInfo_comm' P]
  have h1 : (P.map (fun p => (f p.1, p.2))).map Prod.swap = (P.map Prod.swap).map (fun p => (p.1, f p.2)) := by
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
  rw [h1]; exact mutualInfo_map_snd_le_local (P.map Prod.swap) f

private lemma condEntropy_le_condEntropy_map_snd_local {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (f : β → γ) :
    condEntropy P ≤ condEntropy (P.map (fun p => (p.1, f p.2))) := by
  have h := condEntropy_le_of_factor P Prod.fst Prod.snd f
  have hPid : P.map (fun p : α × β => (p.1, p.2)) = P := by
    apply ProbDist.ext_pmf; funext ⟨a, b⟩; dsimp only [ProbDist.map]
    rw [Finset.sum_eq_single (a, b)]
    · simp
    · intro p _ hne; simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rwa [hPid] at h

private lemma shannonEntropy_congr_type {α β : Type} [instα : Fintype α] [instβ : Fintype β]
    (h : α = β) (p : @ProbDist α instα) (q : @ProbDist β instβ)
    (hpmf : ∀ a, p.pmf a = q.pmf (h ▸ a)) : shannonEntropy p = shannonEntropy q := by
  subst h; have hinst : instα = instβ := Subsingleton.elim _ _; subst hinst
  have hpq : p = q := ProbDist.ext_pmf (funext hpmf); subst hpq; rfl

private lemma mutualInfo_congr_snd_type {α β γ : Type} [Fintype α] [instβ : Fintype β] [instγ : Fintype γ]
    (h : β = γ) (p : @ProbDist (α × β) _) (q : @ProbDist (α × γ) _)
    (hpmf : ∀ a b, p.pmf (a, b) = q.pmf (a, h ▸ b)) : mutualInfo p = mutualInfo q := by
  subst h; have hinst : instβ = instγ := Subsingleton.elim _ _; subst hinst
  have hpq : p = q := ProbDist.ext_pmf (funext fun ⟨a, b⟩ => hpmf a b); subst hpq; rfl

private lemma condEntropy_congr_snd_type {α β γ : Type} [Fintype α] [instβ : Fintype β] [instγ : Fintype γ]
    (h : β = γ) (p : @ProbDist (α × β) _) (q : @ProbDist (α × γ) _)
    (hpmf : ∀ a b, p.pmf (a, b) = q.pmf (a, h ▸ b)) : condEntropy p = condEntropy q := by
  subst h; have hinst : instβ = instγ := Subsingleton.elim _ _; subst hinst
  have hpq : p = q := ProbDist.ext_pmf (funext fun ⟨a, b⟩ => hpmf a b); subst hpq; rfl

/-- Every deterministic function `T = g(A, B)` on uniform `Bool × Bool` has every fiber's
    `A`-bias `|2 Pr[A = true | T = t] - 1|` in `{0, 1/3, 1}`! -/
lemma det_fn_bool_prod_bias {T : Type} [Fintype T] [DecidableEq T] (g : Bool × Bool → T) (t : T)
    (ht : 0 < ((ProbDist.uniform (α := Bool × Bool)).map g).pmf t) :
    let pA : ℝ := (∑ ab : Bool × Bool, if g ab = t ∧ ab.1 = true then (1 / 4 : ℝ) else 0) /
      ((ProbDist.uniform (α := Bool × Bool)).map g).pmf t
    |2 * pA - 1| = 0 ∨ |2 * pA - 1| = 1 / 3 ∨ |2 * pA - 1| = 1 := by
  classical
  intro pA
  let fib : Finset (Bool × Bool) := Finset.univ.filter fun ab => g ab = t
  let fibT : Finset (Bool × Bool) := fib.filter fun ab => ab.1 = true
  have hden : ((ProbDist.uniform (α := Bool × Bool)).map g).pmf t = (fib.card : ℝ) / 4 := by
    dsimp only [ProbDist.map, ProbDist.uniform]
    simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
    have : (∑ ab : Bool × Bool, if g ab = t then 1 / ((2 : ℝ) * 2) else 0) =
        ∑ ab ∈ fib, (1 / 4 : ℝ) := by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun ab _ => by split_ifs <;> norm_num
    rw [this, Finset.sum_const, nsmul_eq_mul]; ring
  have hnum : (∑ ab : Bool × Bool, if g ab = t ∧ ab.1 = true then (1 / 4 : ℝ) else 0) = (fibT.card : ℝ) / 4 := by
    have : (∑ ab : Bool × Bool, if g ab = t ∧ ab.1 = true then (1 / 4 : ℝ) else 0) =
        ∑ ab ∈ fibT, (1 / 4 : ℝ) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ab _ => by by_cases h1 : g ab = t <;> by_cases h2 : ab.1 = true <;> simp [h1, h2]
    rw [this, Finset.sum_const, nsmul_eq_mul]; ring
  have hpA_eq : pA = (fibT.card : ℝ) / (fib.card : ℝ) := by
    dsimp only [pA]; rw [hnum, hden]; field_simp
  have hcard_pos : 1 ≤ fib.card := by
    by_contra h0; push Not at h0
    have hfc : fib.card = 0 := by omega
    rw [hden, hfc] at ht; norm_num at ht
  have hcard_le4 : fib.card ≤ 4 := by
    calc fib.card ≤ Fintype.card (Bool × Bool) := Finset.card_le_univ _
      _ = 4 := by decide
  have hT_le2 : fibT.card ≤ 2 := by
    have hsub : fibT ⊆ Finset.univ.filter (fun ab : Bool × Bool => ab.1 = true) :=
      fun ab hab => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩
    calc fibT.card ≤ (Finset.univ.filter (fun ab : Bool × Bool => ab.1 = true)).card := Finset.card_le_card hsub
      _ = 2 := by decide
  have hF_le2 : fib.card - fibT.card ≤ 2 := by
    let fibF : Finset (Bool × Bool) := fib.filter fun ab => ab.1 = false
    have hdisj : Disjoint fibT fibF := by
      rw [Finset.disjoint_filter]; intro ab _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
    have hunion : fibT ∪ fibF = fib := by
      ext ab; simp only [Finset.mem_union, Finset.mem_filter, fibT, fibF]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; cases hab : ab.1
        · exact Or.inr ⟨h, rfl⟩
        · exact Or.inl ⟨h, rfl⟩
    have hsum : fibT.card + fibF.card = fib.card := by rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hsub : fibF ⊆ Finset.univ.filter (fun ab : Bool × Bool => ab.1 = false) :=
      fun ab hab => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hab).2⟩
    have hle2 : fibF.card ≤ 2 := le_trans (Finset.card_le_card hsub) (by decide)
    omega
  have hT_le_fib : fibT.card ≤ fib.card := Finset.card_le_card (Finset.filter_subset _ _)
  rw [hpA_eq]
  interval_cases hfc : fib.card <;> interval_cases hft : fibT.card <;>
    (try omega) <;> norm_num

/-! ### Shared definitions and channel marginals for Theorem 3(d) -/

private noncomputable abbrev d_q : ℝ := 249 / 1000
private abbrev d_Y : Fin 3 → Type := Fin3Out (Option Bool × Option Bool) Bool Bool

private noncomputable def d_W : Channel (Bool × Bool) (∀ j : Fin 3, d_Y j) := fun ab =>
  (((erasureChannel d_q (by norm_num) (by norm_num) ab.1).prod
    (erasureChannel d_q (by norm_num) (by norm_num) ab.2)).prod
    ((bscChannel (1 / 2) (by norm_num) (by norm_num) ab.2).prod
     (bscChannel (1 / 2) (by norm_num) (by norm_num) ab.1))).map
    (fin3OutEquiv (Option Bool × Option Bool) Bool Bool)

private noncomputable def d_P : ProbDist ((Bool × Bool) × (∀ j : Fin 3, d_Y j)) :=
  jointOfChannel (ProbDist.uniform (α := Bool × Bool)) d_W

private noncomputable def d_w : Fin 4 → ℝ := ![0, 2, -1, -1]
private noncomputable def d_c : ℝ := 2 * sourceHY d_P 0 - 2

private lemma d_H_bool : shannonEntropy (ProbDist.uniform (α := Bool)) = 1 := by
  unfold shannonEntropy ProbDist.uniform negPLogP log2
  rw [Fintype.sum_bool]
  simp only [Fintype.card_bool, Nat.cast_ofNat]
  norm_num
  rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  ring

private lemma d_W_map_0 (ab : Bool × Bool) :
    (d_W ab).map (fun ys => (ys 0 : Option Bool × Option Bool)) =
      (erasureChannel d_q (by norm_num) (by norm_num) ab.1).prod
      (erasureChannel d_q (by norm_num) (by norm_num) ab.2) := by
  dsimp only [d_W]
  refine (InfoTheory.Bridge.map_comp_eq _ _ _).trans ?_
  change ProbDist.map Prod.fst _ = _
  rw [← fst_eq_map, probDist_prod_fst_local]

private lemma d_W_map_1 (ab : Bool × Bool) :
    (d_W ab).map (fun ys => (ys 1 : Bool)) = bscChannel (1 / 2) (by norm_num) (by norm_num) ab.2 := by
  dsimp only [d_W]
  refine (InfoTheory.Bridge.map_comp_eq _ _ _).trans ?_
  change ProbDist.map (Prod.fst ∘ Prod.snd) _ = _
  rw [← InfoTheory.Bridge.map_comp_eq, ← fst_eq_map, ← snd_eq_map, probDist_prod_snd_local, probDist_prod_fst_local]

private lemma d_W_map_2 (ab : Bool × Bool) :
    (d_W ab).map (fun ys => (ys 2 : Bool)) = bscChannel (1 / 2) (by norm_num) (by norm_num) ab.1 := by
  dsimp only [d_W]
  refine (InfoTheory.Bridge.map_comp_eq _ _ _).trans ?_
  change ProbDist.map (Prod.snd ∘ Prod.snd) _ = _
  rw [← InfoTheory.Bridge.map_comp_eq, ← snd_eq_map, ← snd_eq_map, probDist_prod_snd_local, probDist_prod_snd_local]

private lemma d_W_map_01 (ab : Bool × Bool) :
    (d_W ab).map (fun ys => (ys 0).1) = erasureChannel d_q (by norm_num) (by norm_num) ab.1 := by
  dsimp only [d_W]
  refine (InfoTheory.Bridge.map_comp_eq _ _ _).trans ?_
  change ProbDist.map (Prod.fst ∘ Prod.fst) _ = _
  rw [← InfoTheory.Bridge.map_comp_eq, ← fst_eq_map, ← fst_eq_map, probDist_prod_fst_local, probDist_prod_fst_local]

private lemma d_W_map_02 (ab : Bool × Bool) :
    (d_W ab).map (fun ys => (ys 0).2) = erasureChannel d_q (by norm_num) (by norm_num) ab.2 := by
  dsimp only [d_W]
  refine (InfoTheory.Bridge.map_comp_eq _ _ _).trans ?_
  change ProbDist.map (Prod.snd ∘ Prod.fst) _ = _
  rw [← InfoTheory.Bridge.map_comp_eq, ← snd_eq_map, ← fst_eq_map, probDist_prod_fst_local, probDist_prod_snd_local]

open Classical in
private lemma d_W_sum_0 (ab : Bool × Bool) (y0 : Option Bool × Option Bool) :
    ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 0 : Option Bool × Option Bool) = y0 then (d_W ab).pmf ys else 0) =
      ((erasureChannel d_q (by norm_num) (by norm_num) ab.1).prod
       (erasureChannel d_q (by norm_num) (by norm_num) ab.2)).pmf y0 :=
  congrArg (fun d => d.pmf y0) (d_W_map_0 ab)

open Classical in
private lemma d_W_sum_1 (ab : Bool × Bool) (y1 : Bool) :
    ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 1 : Bool) = y1 then (d_W ab).pmf ys else 0) =
      (bscChannel (1 / 2) (by norm_num) (by norm_num) ab.2).pmf y1 :=
  congrArg (fun d => d.pmf y1) (d_W_map_1 ab)

open Classical in
private lemma d_W_sum_2 (ab : Bool × Bool) (y2 : Bool) :
    ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 2 : Bool) = y2 then (d_W ab).pmf ys else 0) =
      (bscChannel (1 / 2) (by norm_num) (by norm_num) ab.1).pmf y2 :=
  congrArg (fun d => d.pmf y2) (d_W_map_2 ab)

private lemma d_W_sum_01 (ab : Bool × Bool) (ea : Option Bool) :
    ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 0).1 = ea then (d_W ab).pmf ys else 0) =
      (erasureChannel d_q (by norm_num) (by norm_num) ab.1).pmf ea := by
  have h := congrArg (fun d => d.pmf ea) (d_W_map_01 ab)
  dsimp only [ProbDist.map] at h
  refine (Finset.sum_congr rfl fun ys _ => ?_).trans h
  by_cases h1 : (ys 0).1 = ea
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]

private lemma d_W_sum_02 (ab : Bool × Bool) (eb : Option Bool) :
    ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 0).2 = eb then (d_W ab).pmf ys else 0) =
      (erasureChannel d_q (by norm_num) (by norm_num) ab.2).pmf eb := by
  have h := congrArg (fun d => d.pmf eb) (d_W_map_02 ab)
  dsimp only [ProbDist.map] at h
  refine (Finset.sum_congr rfl fun ys _ => ?_).trans h
  by_cases h1 : (ys 0).2 = eb
  · rw [if_pos h1, if_pos h1]
  · rw [if_neg h1, if_neg h1]

private lemma d_HY1_eq : sourceHY d_P 1 = 1 := by
  classical
  unfold sourceHY
  have hm : ∀ b : Bool, (d_P.map (fun t => t.2 1)).pmf b = (ProbDist.uniform (α := Bool)).pmf b := by
    intro b
    dsimp only [d_P, ProbDist.map, jointOfChannel]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ab : Bool × Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
        (if ys 1 = b then (ProbDist.uniform (α := Bool × Bool)).pmf ab * (d_W ab).pmf ys else 0) =
        (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) ab.2).pmf b := fun ab => by
      have hpull : ∀ ys : ∀ j : Fin 3, d_Y j,
          (if ys 1 = b then (ProbDist.uniform (α := Bool × Bool)).pmf ab * (d_W ab).pmf ys else 0) =
          (ProbDist.uniform (α := Bool × Bool)).pmf ab * (if (ys 1 : Bool) = b then (d_W ab).pmf ys else 0) := fun ys => by
        by_cases h : (ys 1 : Bool) = b
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, mul_zero]
      simp_rw [hpull, ← Finset.mul_sum]
      rw [d_W_sum_1 ab b]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]
    trans (∑ ab : Bool × Bool, (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) ab.2).pmf b)
    · exact Finset.sum_congr rfl fun ab _ => hinner ab
    · rw [Fintype.sum_prod_type]
      cases b <;> simp [bscChannel, bscProbChannel, ProbDist.uniform] <;> norm_num
  exact (shannonEntropy_congr_type (show d_Y 1 = Bool from rfl) _ _ hm).trans d_H_bool

private lemma d_HY2_eq : sourceHY d_P 2 = 1 := by
  classical
  unfold sourceHY
  have hm : ∀ a : Bool, (d_P.map (fun t => t.2 2)).pmf a = (ProbDist.uniform (α := Bool)).pmf a := by
    intro a
    dsimp only [d_P, ProbDist.map, jointOfChannel]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ ab : Bool × Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
        (if ys 2 = a then (ProbDist.uniform (α := Bool × Bool)).pmf ab * (d_W ab).pmf ys else 0) =
        (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) ab.1).pmf a := fun ab => by
      have hpull : ∀ ys : ∀ j : Fin 3, d_Y j,
          (if ys 2 = a then (ProbDist.uniform (α := Bool × Bool)).pmf ab * (d_W ab).pmf ys else 0) =
          (ProbDist.uniform (α := Bool × Bool)).pmf ab * (if (ys 2 : Bool) = a then (d_W ab).pmf ys else 0) := fun ys => by
        by_cases h : (ys 2 : Bool) = a
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h, mul_zero]
      simp_rw [hpull, ← Finset.mul_sum]
      rw [d_W_sum_2 ab a]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]
    trans (∑ ab : Bool × Bool, (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) ab.1).pmf a)
    · exact Finset.sum_congr rfl fun ab _ => hinner ab
    · rw [Fintype.sum_prod_type]
      cases a <;> simp [bscChannel, bscProbChannel, ProbDist.uniform] <;> norm_num
  exact (shannonEntropy_congr_type (show d_Y 2 = Bool from rfl) _ _ hm).trans d_H_bool

private noncomputable def d_avgA {U : Type} [Fintype U] (Q : Channel (Bool × Bool) U) : Channel Bool U := fun a =>
  { pmf := fun u => (1 / 2 : ℝ) * (Q (a, true)).pmf u + (1 / 2 : ℝ) * (Q (a, false)).pmf u
    nonneg := fun u => add_nonneg (mul_nonneg (by norm_num) ((Q _).nonneg u)) (mul_nonneg (by norm_num) ((Q _).nonneg u))
    sum_one := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (Q _).sum_one, (Q _).sum_one]; norm_num }

private noncomputable def d_avgB {U : Type} [Fintype U] (Q : Channel (Bool × Bool) U) : Channel Bool U := fun b =>
  { pmf := fun u => (1 / 2 : ℝ) * (Q (true, b)).pmf u + (1 / 2 : ℝ) * (Q (false, b)).pmf u
    nonneg := fun u => add_nonneg (mul_nonneg (by norm_num) ((Q _).nonneg u)) (mul_nonneg (by norm_num) ((Q _).nonneg u))
    sum_one := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, (Q _).sum_one, (Q _).sum_one]; norm_num }

private lemma d_coupleAux_Y2 {U : Type} [Fintype U] (Q : Channel (Bool × Bool) U) :
    (coupleAux d_P Q).map (fun t => (t.1, t.2.1.1, (t.2.2 2 : Bool))) =
      { pmf := fun t => (jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel (1 / 2) (by norm_num) (by norm_num))).pmf (t.2.1, t.2.2) * (d_avgA Q t.2.1).pmf t.1
        nonneg := fun t => mul_nonneg ((jointOfChannel _ _).nonneg _) ((d_avgA Q _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (d_avgA Q _).sum_one, mul_one]; exact (jointOfChannel _ _).sum_one } := by
  classical
  apply ProbDist.ext_pmf; funext ⟨u, a, y2⟩
  dsimp only [ProbDist.map, coupleAux, d_P, jointOfChannel, d_avgA]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · have hterm : ∀ b : Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
          (if (u, a, (ys 2 : Bool)) = (u, a, y2) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) *
            (d_W (a, b)).pmf ys * (Q (a, b)).pmf u else 0) =
          (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) a).pmf y2 * (Q (a, b)).pmf u := fun b => by
        have hpmf := congrArg (fun d => d.pmf y2) (d_W_map_2 (a, b))
        dsimp only [ProbDist.map] at hpmf
        have hrew : ∑ ys : ∀ j : Fin 3, d_Y j,
            (if (u, a, (ys 2 : Bool)) = (u, a, y2) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys * (Q (a, b)).pmf u else 0) =
            ((ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (Q (a, b)).pmf u) *
              ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 2 : Bool) = y2 then (d_W (a, b)).pmf ys else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
          by_cases h2 : (ys 2 : Bool) = y2
          · rw [if_pos (show (u, a, (ys 2 : Bool)) = (u, a, y2) by rw [h2]; rfl), if_pos h2]; ring
          · rw [if_neg (show (u, a, (ys 2 : Bool)) ≠ (u, a, y2) from fun h => h2 (Prod.mk.inj (Prod.mk.inj h).2).2), if_neg h2, mul_zero]
        rw [hrew, d_W_sum_2 (a, b) y2]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]; ring
      trans (∑ b : Bool, (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) a).pmf y2 * (Q (a, b)).pmf u)
      · exact Finset.sum_congr rfl fun b _ => hterm b
      · rw [Fintype.sum_bool]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_bool]; ring
    · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj h).1)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma d_coupleAux_Y1 {U : Type} [Fintype U] (Q : Channel (Bool × Bool) U) :
    (coupleAux d_P Q).map (fun t => (t.1, t.2.1.2, (t.2.2 1 : Bool))) =
      { pmf := fun t => (jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel (1 / 2) (by norm_num) (by norm_num))).pmf (t.2.1, t.2.2) * (d_avgB Q t.2.1).pmf t.1
        nonneg := fun t => mul_nonneg ((jointOfChannel _ _).nonneg _) ((d_avgB Q _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (d_avgB Q _).sum_one, mul_one]; exact (jointOfChannel _ _).sum_one } := by
  classical
  apply ProbDist.ext_pmf; funext ⟨u, b, y1⟩
  dsimp only [ProbDist.map, coupleAux, d_P, jointOfChannel, d_avgB]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hterm : ∀ a : Bool, ∑ b' : Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
        (if (u, b', (ys 1 : Bool)) = (u, b, y1) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b') *
          (d_W (a, b')).pmf ys * (Q (a, b')).pmf u else 0) =
        (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) b).pmf y1 * (Q (a, b)).pmf u := fun a => by
      rw [Finset.sum_eq_single b]
      · have hpmf := congrArg (fun d => d.pmf y1) (d_W_map_1 (a, b))
        dsimp only [ProbDist.map] at hpmf
        have hrew : ∑ ys : ∀ j : Fin 3, d_Y j,
            (if (u, b, (ys 1 : Bool)) = (u, b, y1) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys * (Q (a, b)).pmf u else 0) =
            ((ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (Q (a, b)).pmf u) *
              ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 1 : Bool) = y1 then (d_W (a, b)).pmf ys else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
          by_cases h2 : (ys 1 : Bool) = y1
          · rw [if_pos (show (u, b, (ys 1 : Bool)) = (u, b, y1) by rw [h2]; rfl), if_pos h2]; ring
          · rw [if_neg (show (u, b, (ys 1 : Bool)) ≠ (u, b, y1) from fun h => h2 (Prod.mk.inj (Prod.mk.inj h).2).2), if_neg h2, mul_zero]
        rw [hrew, d_W_sum_1 (a, b) y1]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]; ring
      · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1)
      · intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ a : Bool, (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) b).pmf y1 * (Q (a, b)).pmf u)
    · exact Finset.sum_congr rfl fun a _ => hterm a
    · rw [Fintype.sum_bool]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_bool]; ring
  · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj h).1)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma d_coupleAux_Y0 {U : Type} [Fintype U] (Q : Channel (Bool × Bool) U) :
    (coupleAux d_P Q).map (fun t => (t.1, t.2.1, (t.2.2 0 : Option Bool × Option Bool))) =
      { pmf := fun t => (jointOfChannel (ProbDist.uniform (α := Bool × Bool))
          (fun ab => (erasureChannel d_q (by norm_num) (by norm_num) ab.1).prod (erasureChannel d_q (by norm_num) (by norm_num) ab.2))).pmf (t.2.1, t.2.2) * (Q t.2.1).pmf t.1
        nonneg := fun t => mul_nonneg ((jointOfChannel _ _).nonneg _) ((Q _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (Q _).sum_one, mul_one]; exact (jointOfChannel _ _).sum_one } := by
  classical
  apply ProbDist.ext_pmf; funext ⟨u, ab, y0⟩
  dsimp only [ProbDist.map, coupleAux, d_P, jointOfChannel]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Finset.sum_eq_single ab]
    · have hpmf := congrArg (fun d => d.pmf y0) (d_W_map_0 ab)
      dsimp only [ProbDist.map] at hpmf
      have hrew : ∑ ys : ∀ j : Fin 3, d_Y j,
          (if (u, ab, (ys 0 : Option Bool × Option Bool)) = (u, ab, y0) then (ProbDist.uniform (α := Bool × Bool)).pmf ab * (d_W ab).pmf ys * (Q ab).pmf u else 0) =
          ((ProbDist.uniform (α := Bool × Bool)).pmf ab * (Q ab).pmf u) *
            ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 0 : Option Bool × Option Bool) = y0 then (d_W ab).pmf ys else 0) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
        by_cases h2 : (ys 0 : Option Bool × Option Bool) = y0
        · rw [if_pos (show (u, ab, (ys 0 : Option Bool × Option Bool)) = (u, ab, y0) by rw [h2]; rfl), if_pos h2]; ring
        · rw [if_neg (show (u, ab, (ys 0 : Option Bool × Option Bool)) ≠ (u, ab, y0) from fun h => h2 (Prod.mk.inj (Prod.mk.inj h).2).2), if_neg h2, mul_zero]
      dsimp only
      refine (Finset.sum_congr rfl fun ys _ => ?_).trans (by rw [hrew, d_W_sum_0 ab y0]; ring)
      by_cases h : (u, ab, (ys 0 : Option Bool × Option Bool)) = (u, ab, y0)
      · exact (if_pos h).trans (if_pos h).symm
      · exact (if_neg h).trans (if_neg h).symm
    · intro ab' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj h).1)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma d_coupleAux_Y01 {U : Type} [Fintype U] (Q : Channel (Bool × Bool) U) :
    (coupleAux d_P Q).map (fun t => (t.1, t.2.1.1, (t.2.2 0).1)) =
      { pmf := fun t => (jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel d_q (by norm_num) (by norm_num))).pmf (t.2.1, t.2.2) * (d_avgA Q t.2.1).pmf t.1
        nonneg := fun t => mul_nonneg ((jointOfChannel _ _).nonneg _) ((d_avgA Q _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (d_avgA Q _).sum_one, mul_one]; exact (jointOfChannel _ _).sum_one } := by
  classical
  apply ProbDist.ext_pmf; funext ⟨u, a, ea⟩
  dsimp only [ProbDist.map, coupleAux, d_P, jointOfChannel, d_avgA]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single a]
    · have hterm : ∀ b : Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
          (if (u, a, (ys 0).1) = (u, a, ea) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys * (Q (a, b)).pmf u else 0) =
          (1 / 4 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (Q (a, b)).pmf u := fun b => by
        have hpmf := congrArg (fun d => d.pmf ea) (d_W_map_01 (a, b))
        dsimp only [ProbDist.map] at hpmf
        have hrew : ∑ ys : ∀ j : Fin 3, d_Y j,
            (if (u, a, (ys 0).1) = (u, a, ea) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys * (Q (a, b)).pmf u else 0) =
            ((ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (Q (a, b)).pmf u) *
              ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 0).1 = ea then (d_W (a, b)).pmf ys else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
          by_cases h2 : (ys 0).1 = ea
          · rw [if_pos (show (u, a, (ys 0).1) = (u, a, ea) by rw [h2]), if_pos h2]; ring
          · rw [if_neg (show (u, a, (ys 0).1) ≠ (u, a, ea) from fun h => h2 (Prod.mk.inj (Prod.mk.inj h).2).2), if_neg h2, mul_zero]
        rw [hrew, d_W_sum_01 (a, b) ea]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]; ring
      trans (∑ b : Bool, (1 / 4 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (Q (a, b)).pmf u)
      · refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only; refine (Finset.sum_congr rfl fun ys _ => ?_).trans (hterm b)
        by_cases h : (u, a, (ys 0).1) = (u, a, ea)
        · rw [if_pos h, if_pos h]
        · rw [if_neg h, if_neg h]
      · rw [Fintype.sum_bool]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_bool]; ring
    · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj h).1)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma d_coupleAux_Y02 {U : Type} [Fintype U] (Q : Channel (Bool × Bool) U) :
    (coupleAux d_P Q).map (fun t => (t.1, t.2.1.2, (t.2.2 0).2)) =
      { pmf := fun t => (jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel d_q (by norm_num) (by norm_num))).pmf (t.2.1, t.2.2) * (d_avgB Q t.2.1).pmf t.1
        nonneg := fun t => mul_nonneg ((jointOfChannel _ _).nonneg _) ((d_avgB Q _).nonneg _)
        sum_one := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
          simp_rw [← Finset.mul_sum, (d_avgB Q _).sum_one, mul_one]; exact (jointOfChannel _ _).sum_one } := by
  classical
  apply ProbDist.ext_pmf; funext ⟨u, b, eb⟩
  dsimp only [ProbDist.map, coupleAux, d_P, jointOfChannel, d_avgB]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hterm : ∀ a : Bool, ∑ b' : Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
        (if (u, b', (ys 0).2) = (u, b, eb) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b') * (d_W (a, b')).pmf ys * (Q (a, b')).pmf u else 0) =
        (1 / 4 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) b).pmf eb * (Q (a, b)).pmf u := fun a => by
      rw [Finset.sum_eq_single b]
      · have hpmf := congrArg (fun d => d.pmf eb) (d_W_map_02 (a, b))
        dsimp only [ProbDist.map] at hpmf
        have hrew : ∑ ys : ∀ j : Fin 3, d_Y j,
            (if (u, b, (ys 0).2) = (u, b, eb) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys * (Q (a, b)).pmf u else 0) =
            ((ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (Q (a, b)).pmf u) *
              ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 0).2 = eb then (d_W (a, b)).pmf ys else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
          by_cases h2 : (ys 0).2 = eb
          · rw [if_pos (show (u, b, (ys 0).2) = (u, b, eb) by rw [h2]), if_pos h2]; ring
          · rw [if_neg (show (u, b, (ys 0).2) ≠ (u, b, eb) from fun h => h2 (Prod.mk.inj (Prod.mk.inj h).2).2), if_neg h2, mul_zero]
        rw [hrew, d_W_sum_02 (a, b) eb]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]; ring
      · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj (Prod.mk.inj h).2).1)
      · intro h; exact absurd (Finset.mem_univ _) h
    trans (∑ a : Bool, (1 / 4 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) b).pmf eb * (Q (a, b)).pmf u)
    · refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only; refine (Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun ys _ => ?_).trans (hterm a)
      by_cases h : (u, b', (ys 0).2) = (u, b, eb)
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    · rw [Fintype.sum_bool]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_bool]; ring
  · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj h).1)
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma d_coupleAux_prod_erasure {U : Type} [Fintype U] (Q : Channel (Bool × Bool) U) :
    d_q * (mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, t.2.1.1))) +
        mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, t.2.1.2)))) ≤
      mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, t.2.2 0))) := by
  have hEr := prod_erasure_mi_ge (q := d_q) (by norm_num) (by norm_num) Q
  have hcast : mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, t.2.2 0))) =
      mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, (t.2.2 0 : Option Bool × Option Bool)))) :=
    mutualInfo_congr_snd_type (show d_Y 0 = (Option Bool × Option Bool) from rfl) _ _ (fun _ _ => rfl)
  have m1 : (coupleAux d_P Q).map (fun t => (t.1, t.2.1.1)) =
      ((coupleAux d_P Q).map (fun t => (t.1, t.2.1, (t.2.2 0 : Option Bool × Option Bool)))).map (fun t => (t.1, t.2.1.1)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have m2 : (coupleAux d_P Q).map (fun t => (t.1, t.2.1.2)) =
      ((coupleAux d_P Q).map (fun t => (t.1, t.2.1, (t.2.2 0 : Option Bool × Option Bool)))).map (fun t => (t.1, t.2.1.2)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have m0 : (coupleAux d_P Q).map (fun t => (t.1, (t.2.2 0 : Option Bool × Option Bool))) =
      ((coupleAux d_P Q).map (fun t => (t.1, t.2.1, (t.2.2 0 : Option Bool × Option Bool)))).map (fun t => (t.1, t.2.2)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hcast, m1, m2, m0, d_coupleAux_Y0]; exact hEr

private lemma d_aux_bounds {zStar : ℝ}
    (hmax_d : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ zStar → Jfunc ((1 / 2) * z) - d_q * Jfunc z < Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar)
    {U : Type} [Fintype U] (Q : Channel (Bool × Bool) U) :
    let d := Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar
    let J := coupleAux d_P Q
    mutualInfo (J.map (fun t => (t.1, t.2.2 2))) - d_q * mutualInfo (J.map (fun t => (t.1, t.2.1.1))) ≤ d ∧
    mutualInfo (J.map (fun t => (t.1, t.2.2 2))) ≤ (1 / 4 : ℝ) * mutualInfo (J.map (fun t => (t.1, t.2.1.1))) ∧
    mutualInfo (J.map (fun t => (t.1, t.2.2 1))) - d_q * mutualInfo (J.map (fun t => (t.1, t.2.1.2))) ≤ d ∧
    mutualInfo (J.map (fun t => (t.1, t.2.2 1))) ≤ (1 / 4 : ℝ) * mutualInfo (J.map (fun t => (t.1, t.2.1.2))) := by
  intro d J
  obtain ⟨postA, _, hIA, hIZ_A⟩ := binary_bsc_mutualInfo (r := 1 / 2) (by norm_num) (by norm_num) (d_avgA Q)
  obtain ⟨postB, _, hIB, hIZ_B⟩ := binary_bsc_mutualInfo (r := 1 / 2) (by norm_num) (by norm_num) (d_avgB Q)
  have hA1 : mutualInfo (J.map (fun t => (t.1, t.2.2 2))) =
      mutualInfo ((J.map (fun t => (t.1, t.2.1.1, (t.2.2 2 : Bool)))).map (fun t => (t.1, t.2.2))) := by
    have hcast := mutualInfo_congr_snd_type (show d_Y 2 = Bool from rfl) (J.map (fun t => (t.1, t.2.2 2)))
      (J.map (fun t => (t.1, (t.2.2 2 : Bool)))) (fun _ _ => rfl)
    rw [hcast, InfoTheory.Bridge.map_comp_eq]; rfl
  have hA2 : J.map (fun t => (t.1, t.2.1.1)) = (J.map (fun t => (t.1, t.2.1.1, (t.2.2 2 : Bool)))).map (fun t => (t.1, t.2.1)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  have hB1 : mutualInfo (J.map (fun t => (t.1, t.2.2 1))) =
      mutualInfo ((J.map (fun t => (t.1, t.2.1.2, (t.2.2 1 : Bool)))).map (fun t => (t.1, t.2.2))) := by
    have hcast := mutualInfo_congr_snd_type (show d_Y 1 = Bool from rfl) (J.map (fun t => (t.1, t.2.2 1)))
      (J.map (fun t => (t.1, (t.2.2 1 : Bool)))) (fun _ _ => rfl)
    rw [hcast, InfoTheory.Bridge.map_comp_eq]; rfl
  have hB2 : J.map (fun t => (t.1, t.2.1.2)) = (J.map (fun t => (t.1, t.2.1.2, (t.2.2 1 : Bool)))).map (fun t => (t.1, t.2.1)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hA1, hA2, d_coupleAux_Y2, hIA, hIZ_A, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ = ∑ u : U, (ProbDist.map Prod.fst _).pmf u * (Jfunc ((1 / 2) * |2 * (postA u).pmf true - 1|) - d_q * Jfunc |2 * (postA u).pmf true - 1|) :=
            Finset.sum_congr rfl fun u _ => by ring
      _ ≤ ∑ u : U, (ProbDist.map Prod.fst _).pmf u * d := Finset.sum_le_sum fun u _ => by
            refine mul_le_mul_of_nonneg_left ?_ ((ProbDist.map _ _).nonneg u)
            have h0 := (postA u).nonneg true
            have h1 : (postA u).pmf true ≤ 1 := by have hs := (postA u).sum_one; rw [Fintype.sum_bool] at hs; linarith [(postA u).nonneg false]
            have hz_mem : |2 * (postA u).pmf true - 1| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
            by_cases heq : |2 * (postA u).pmf true - 1| = zStar
            · rw [heq]
            · exact (hmax_d _ hz_mem heq).le
      _ = d := by rw [← Finset.sum_mul, (ProbDist.map _ _).sum_one, one_mul]
  · rw [hA1, hA2, d_coupleAux_Y2, hIA, hIZ_A, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have h0 := (postA u).nonneg true
    have h1 : (postA u).pmf true ≤ 1 := by have hs := (postA u).sum_one; rw [Fintype.sum_bool] at hs; linarith [(postA u).nonneg false]
    have hle := Jfunc_half_le_quarter (abs_nonneg (2 * (postA u).pmf true - 1)) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [show (1 / 2 : ℝ) * |2 * (postA u).pmf true - 1| = |2 * (postA u).pmf true - 1| / 2 by ring]
    calc _ ≤ _ * ((1 / 4 : ℝ) * Jfunc |2 * (postA u).pmf true - 1|) := mul_le_mul_of_nonneg_left hle (ProbDist.nonneg _ u)
      _ = _ := by ring
  · rw [hB1, hB2, d_coupleAux_Y1, hIB, hIZ_B, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ = ∑ u : U, (ProbDist.map Prod.fst _).pmf u * (Jfunc ((1 / 2) * |2 * (postB u).pmf true - 1|) - d_q * Jfunc |2 * (postB u).pmf true - 1|) :=
            Finset.sum_congr rfl fun u _ => by ring
      _ ≤ ∑ u : U, (ProbDist.map Prod.fst _).pmf u * d := Finset.sum_le_sum fun u _ => by
            refine mul_le_mul_of_nonneg_left ?_ ((ProbDist.map _ _).nonneg u)
            have h0 := (postB u).nonneg true
            have h1 : (postB u).pmf true ≤ 1 := by have hs := (postB u).sum_one; rw [Fintype.sum_bool] at hs; linarith [(postB u).nonneg false]
            have hz_mem : |2 * (postB u).pmf true - 1| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩
            by_cases heq : |2 * (postB u).pmf true - 1| = zStar
            · rw [heq]
            · exact (hmax_d _ hz_mem heq).le
      _ = d := by rw [← Finset.sum_mul, (ProbDist.map _ _).sum_one, one_mul]
  · rw [hB1, hB2, d_coupleAux_Y1, hIB, hIZ_B, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    have h0 := (postB u).nonneg true
    have h1 : (postB u).pmf true ≤ 1 := by have hs := (postB u).sum_one; rw [Fintype.sum_bool] at hs; linarith [(postB u).nonneg false]
    have hle := Jfunc_half_le_quarter (abs_nonneg (2 * (postB u).pmf true - 1)) (abs_le.mpr ⟨by linarith, by linarith⟩)
    rw [show (1 / 2 : ℝ) * |2 * (postB u).pmf true - 1| = |2 * (postB u).pmf true - 1| / 2 by ring]
    calc _ ≤ _ * ((1 / 4 : ℝ) * Jfunc |2 * (postB u).pmf true - 1|) := mul_le_mul_of_nonneg_left hle (ProbDist.nonneg _ u)
      _ = _ := by ring

/-! ### Part (i) Converse: `kSourceSupport d_P d_w ≤ d_c + 2 * d` -/

private lemma d_conv {zStar : ℝ}
    (hmax_d : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ zStar → Jfunc ((1 / 2) * z) - d_q * Jfunc z < Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar) :
    kSourceSupport d_P d_w ≤ d_c + 2 * (Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar) := by
  classical
  let d := Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar
  rw [kSourceSupport_le_iff]
  have hset : ∀ v ∈ kSourceSet d_P, dot d_w v ≤ d_c + 2 * d := by
    rintro _ ⟨n, K, f, hn, _, rfl⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    let Pn := prodDist d_P n
    let F : (Fin n → (Bool × Bool) × (∀ j : Fin 3, d_Y j)) → Fin K := fun t => f (fun i => (t i).1)
    have hdpi_A : mutualInfo (Pn.map (fun t => (F t, fun i => ((t i).2 0).1))) ≤
        mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 0))) := by
      have := mutualInfo_map_snd_le_local (Pn.map (fun t => (F t, fun i => (t i).2 0))) (fun y i => (y i).1)
      rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
    have hdpi_B : mutualInfo (Pn.map (fun t => (F t, fun i => ((t i).2 0).2))) ≤
        mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 0))) := by
      have := mutualInfo_map_snd_le_local (Pn.map (fun t => (F t, fun i => (t i).2 0))) (fun y i => (y i).2)
      rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
    have hdiff_pair : ∀ (zOut : (∀ j : Fin 3, d_Y j) → Bool) (erOut : (∀ j : Fin 3, d_Y j) → Option Bool)
        (h1l : ∀ (U : Type) [Fintype U] (Q : Channel (Bool × Bool) U),
          mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, zOut t.2.2))) -
          mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, erOut t.2.2))) ≤ d),
        mutualInfo (Pn.map (fun t => (F t, fun i => zOut (t i).2))) -
        mutualInfo (Pn.map (fun t => (F t, fun i => erOut (t i).2))) ≤ (n : ℝ) * d := by
      intro zOut erOut h1l
      let Qall : ProbDist (Fin K × (Fin n → Bool) × (Fin n → Option Bool)) :=
        Pn.map (fun t => (F t, (fun i => zOut (t i).2), (fun i => erOut (t i).2)))
      let P0 := d_P.map (fun t => (zOut t.2, erOut t.2))
      have hiid : Qall.map (fun t => fun i => (t.2.1 i, t.2.2 i)) = prodDist P0 n := by
        dsimp only [Qall, P0, Pn]; rw [InfoTheory.Bridge.map_comp_eq, ← prodDist_map d_P _ n]; rfl
      have hcsi := mutualInfo_diff_csiszar Qall P0 hiid
      have hQ1 : Qall.map (fun t => (t.1, t.2.1)) = Pn.map (fun t => (F t, fun i => zOut (t i).2)) := by
        dsimp only [Qall]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hQ0 : Qall.map (fun t => (t.1, t.2.2)) = Pn.map (fun t => (F t, fun i => erOut (t i).2)) := by
        dsimp only [Qall]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [← hQ1, ← hQ0, hcsi]
      calc ∑ i : Fin n, _ ≤ ∑ _i : Fin n, d := Finset.sum_le_sum fun i _ => by
            let Vi := Fin K × (Fin i.1 → Bool) × (Fin (n - 1 - i.1) → Option Bool)
            let restDist : ProbDist ({k : Fin n // k ≠ i} → (Bool × Bool) × (∀ l : Fin 3, d_Y l)) :=
              { pmf := fun g => ∏ k : {k : Fin n // k ≠ i}, d_P.pmf (g k)
                nonneg := fun g => Finset.prod_nonneg fun k _ => d_P.nonneg _
                sum_one := by
                  rw [← Fintype.prod_sum (fun (_ : {k : Fin n // k ≠ i}) xy => d_P.pmf xy)]
                  exact Finset.prod_eq_one fun _ _ => d_P.sum_one }
            let mkVi : (Bool × Bool) → ({k : Fin n // k ≠ i} → (Bool × Bool) × (∀ l : Fin 3, d_Y l)) → Vi := fun x g =>
              (f (fun k => if h : k = i then x else (g ⟨k, h⟩).1),
               fun k => zOut (g ⟨⟨k.1, lt_trans k.2 i.2⟩, by intro heq; have hk := k.2; have hval := congrArg Fin.val heq; dsimp only at hval; omega⟩).2,
               fun k => erOut (g ⟨⟨i.1 + 1 + k.1, by have hk := k.2; have hi := i.2; omega⟩, by intro heq; have hk := k.2; have hval := congrArg Fin.val heq; dsimp only at hval; omega⟩).2)
            let Qi : Channel (Bool × Bool) Vi := fun x => restDist.map (mkVi x)
            have hQi : coupleAux d_P Qi = Pn.map (fun t => ((F t, InfoTheory.Bridge.prefixVec i (fun k => zOut (t k).2),
                InfoTheory.Bridge.suffixVec i (fun k => erOut (t k).2)), ((t i).1, (t i).2))) := by
              let eI : (Fin n → (Bool × Bool) × (∀ l : Fin 3, d_Y l)) ≃
                  (((Bool × Bool) × (∀ l : Fin 3, d_Y l)) × ({k : Fin n // k ≠ i} → (Bool × Bool) × (∀ l : Fin 3, d_Y l))) :=
                { toFun := fun t => (t i, fun k => t k.1)
                  invFun := fun p k => if h : k = i then p.1 else p.2 ⟨k, h⟩
                  left_inv := fun t => by funext k; dsimp only; split_ifs with h <;> subst_vars <;> rfl
                  right_inv := fun ⟨a', g⟩ => Prod.ext (by simp) (funext fun ⟨k, hk⟩ => by simp [hk]) }
              apply ProbDist.ext_pmf; funext ⟨v, x, y⟩
              dsimp only [coupleAux, Qi, ProbDist.map]
              rw [Finset.mul_sum]; symm
              rw [← Fintype.sum_equiv eI.symm (fun p =>
                if (mkVi p.1.1 p.2, p.1) = (v, (x, y)) then d_P.pmf p.1 * restDist.pmf p.2 else 0) _]
              · rw [Fintype.sum_prod_type, Finset.sum_eq_single (x, y)]
                · refine Finset.sum_congr rfl fun g _ => by by_cases h : mkVi x g = v <;> simp [h]
                · intro xy' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro ⟨xy', g⟩
                have hpmf : Pn.pmf (eI.symm (xy', g)) = d_P.pmf xy' * restDist.pmf g := by
                  dsimp only [Pn, prodDist, restDist, eI, Equiv.coe_fn_symm_mk]
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
                  simp only [↓reduceDIte]; congr 1
                  refine Finset.prod_bij (fun k hk => ⟨k, Finset.ne_of_mem_erase hk⟩)
                    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
                    (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩, rfl⟩)
                    (fun k hk => by simp [Finset.ne_of_mem_erase hk])
                have hval : ((F (eI.symm (xy', g)),
                    InfoTheory.Bridge.prefixVec i (fun k => zOut (eI.symm (xy', g) k).2),
                    InfoTheory.Bridge.suffixVec i (fun k => erOut (eI.symm (xy', g) k).2)),
                    ((eI.symm (xy', g) i).1, (eI.symm (xy', g) i).2)) = (mkVi xy'.1 g, xy') := by
                  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (by simp [eI])
                  · dsimp only [F, mkVi, eI, Equiv.coe_fn_symm_mk]; congr 1; funext k; split_ifs <;> rfl
                  · funext k; dsimp only [InfoTheory.Bridge.prefixVec, mkVi, eI, Equiv.coe_fn_symm_mk]
                    rw [dif_neg (by intro heq; have hk := k.2; have hval := congrArg Fin.val heq; dsimp only at hval; omega)]
                  · funext k; dsimp only [InfoTheory.Bridge.suffixVec, mkVi, eI, Equiv.coe_fn_symm_mk]
                    rw [dif_neg (by intro heq; have hk := k.2; have hval := congrArg Fin.val heq; dsimp only at hval; omega)]
                simp only [hpmf, hval]
            have hle := h1l Vi Qi
            rw [hQi, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hle
            dsimp only [Qall]; rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; exact hle
        _ = (n : ℝ) * d := by simp [Finset.sum_const, nsmul_eq_mul]
    have h1l_A : ∀ (U : Type) [Fintype U] (Q : Channel (Bool × Bool) U),
        mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, (t.2.2 2 : Bool)))) -
        mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, (t.2.2 0).1))) ≤ d := by
      intro U _ Q
      have hEr : mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, (t.2.2 0).1))) =
          d_q * mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, t.2.1.1))) := by
        have h1 := binary_erasure_mutualInfo (q := d_q) (by norm_num) (by norm_num) (d_avgA Q)
        have hm1 : (coupleAux d_P Q).map (fun t => (t.1, (t.2.2 0).1)) = ((coupleAux d_P Q).map (fun t => (t.1, t.2.1.1, (t.2.2 0).1))).map (fun t => (t.1, t.2.2)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        have hm2 : (coupleAux d_P Q).map (fun t => (t.1, t.2.1.1)) = ((coupleAux d_P Q).map (fun t => (t.1, t.2.1.1, (t.2.2 0).1))).map (fun t => (t.1, t.2.1)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hm1, hm2, d_coupleAux_Y01]; exact h1
      have hcast := mutualInfo_congr_snd_type (show d_Y 2 = Bool from rfl)
        ((coupleAux d_P Q).map (fun t => (t.1, t.2.2 2))) ((coupleAux d_P Q).map (fun t => (t.1, (t.2.2 2 : Bool)))) (fun _ _ => rfl)
      rw [hEr, ← hcast]; exact (d_aux_bounds hmax_d Q).1
    have h1l_B : ∀ (U : Type) [Fintype U] (Q : Channel (Bool × Bool) U),
        mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, (t.2.2 1 : Bool)))) -
        mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, (t.2.2 0).2))) ≤ d := by
      intro U _ Q
      have hEr : mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, (t.2.2 0).2))) =
          d_q * mutualInfo ((coupleAux d_P Q).map (fun t => (t.1, t.2.1.2))) := by
        have h1 := binary_erasure_mutualInfo (q := d_q) (by norm_num) (by norm_num) (d_avgB Q)
        have hm1 : (coupleAux d_P Q).map (fun t => (t.1, (t.2.2 0).2)) = ((coupleAux d_P Q).map (fun t => (t.1, t.2.1.2, (t.2.2 0).2))).map (fun t => (t.1, t.2.2)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        have hm2 : (coupleAux d_P Q).map (fun t => (t.1, t.2.1.2)) = ((coupleAux d_P Q).map (fun t => (t.1, t.2.1.2, (t.2.2 0).2))).map (fun t => (t.1, t.2.1)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hm1, hm2, d_coupleAux_Y02]; exact h1
      have hcast := mutualInfo_congr_snd_type (show d_Y 1 = Bool from rfl)
        ((coupleAux d_P Q).map (fun t => (t.1, t.2.2 1))) ((coupleAux d_P Q).map (fun t => (t.1, (t.2.2 1 : Bool)))) (fun _ _ => rfl)
      rw [hEr, ← hcast]; exact (d_aux_bounds hmax_d Q).2.2.1
    have hA : mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 2))) -
        mutualInfo (Pn.map (fun t => (F t, fun i => ((t i).2 0).1))) ≤ (n : ℝ) * d := by
      have h := hdiff_pair (fun ys => (ys 2 : Bool)) (fun ys => (ys 0).1) h1l_A
      have hc : mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 2))) =
          mutualInfo (Pn.map (fun t => (F t, fun i => ((t i).2 2 : Bool)))) :=
        mutualInfo_congr_snd_type (show (Fin n → d_Y 2) = (Fin n → Bool) from rfl) _ _ (fun _ _ => rfl)
      rw [hc]; exact h
    have hB : mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 1))) -
        mutualInfo (Pn.map (fun t => (F t, fun i => ((t i).2 0).2))) ≤ (n : ℝ) * d := by
      have h := hdiff_pair (fun ys => (ys 1 : Bool)) (fun ys => (ys 0).2) h1l_B
      have hc : mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 1))) =
          mutualInfo (Pn.map (fun t => (F t, fun i => ((t i).2 1 : Bool)))) :=
        mutualInfo_congr_snd_type (show (Fin n → d_Y 1) = (Fin n → Bool) from rfl) _ _ (fun _ _ => rfl)
      rw [hc]; exact h
    have hI_j : ∀ j : Fin 3,
        mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 j))) =
        (n : ℝ) * sourceHY d_P j - condEntropy (Pn.map (fun t => (fun i => (t i).2 j, F t))) := by
      intro j
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
      have hsw : (Pn.map (fun t => (F t, fun i => (t i).2 j))).map Prod.swap = Pn.map (fun t => (fun i => (t i).2 j, F t)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : (Pn.map (fun t => (fun i => (t i).2 j, F t))).fst = prodDist (d_P.map (fun t => t.2 j)) n := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq, ← prodDist_map d_P (fun t => t.2 j) n]; rfl
      rw [hsw, hfst, shannonEntropy_prodDist]; rfl
    have hdot_eq : (n : ℝ) * dot d_w (kSourceTuple d_P n K f) =
        (n : ℝ) * d_c +
        mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 1))) +
        mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 2))) -
        2 * mutualInfo (Pn.map (fun t => (F t, fun i => (t i).2 0))) := by
      rw [hI_j 0, hI_j 1, hI_j 2, d_HY1_eq, d_HY2_eq]
      unfold dot kSourceTuple d_w d_c; rw [Fin.sum_univ_four]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        zero_mul, zero_add]
      change (n : ℝ) * (2 * (condEntropy (Pn.map (fun t => (fun i => (t i).2 0, F t))) / (n : ℝ)) +
        (-1) * (condEntropy (Pn.map (fun t => (fun i => (t i).2 1, F t))) / (n : ℝ)) +
        (-1) * (condEntropy (Pn.map (fun t => (fun i => (t i).2 2, F t))) / (n : ℝ))) = _
      field_simp [hn_pos.ne']; ring
    nlinarith
  have hcont : Continuous (fun v : Fin 4 → ℝ => dot d_w v) := by unfold dot; fun_prop
  have hsub : kSourceSet d_P ⊆ { v : Fin 4 → ℝ | dot d_w v ≤ d_c + 2 * d } := hset
  intro v hv; exact closure_minimal hsub (isClosed_le hcont continuous_const) hv

/-! ### Part (ii) Upper Bound: `∀ v ∈ ⋃ m, Rm d_P m, dot d_w v ≤ d_c + d` -/

private lemma d_Rm_le {zStar : ℝ}
    (hmax_d : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ zStar → Jfunc ((1 / 2) * z) - d_q * Jfunc z < Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar) :
    ∀ v ∈ ⋃ m : ℕ, Rm d_P m, dot d_w v ≤ d_c + (Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar) := by
  classical
  let d := Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar
  rintro v hv; rw [Set.mem_iUnion] at hv
  rcases hv with ⟨r, C, cvec, ⟨hc0, hcf⟩, rfl⟩
  obtain ⟨sB, _, hsB⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun s : Fin (r + 2) => condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal s t))) + cvec s)
  obtain ⟨sA, _, hsA⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun s : Fin (r + 2) => condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal s t))) + cvec s)
  let g1 := sourceHY d_P 0 - C.tuple cvec 1
  let g2 := sourceHY d_P 1 - C.tuple cvec 2
  let g3 := sourceHY d_P 2 - C.tuple cvec 3
  let α : Fin (r + 2) → ℝ := fun s => mutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.1.1)))
  let β : Fin (r + 2) → ℝ := fun s => mutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.1.2)))
  let iA : Fin (r + 2) → ℝ := fun s => mutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.2 2)))
  let iB : Fin (r + 2) → ℝ := fun s => mutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.2 1)))
  let ι : Fin (r + 2) → ℝ := fun s => mutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.2 0)))
  have hmi_stage : ∀ (j : Fin 3) (s : Fin (r + 2)),
      mutualInfo (C.joint.map (fun t => (C.stageVal s t, t.2.2 j))) =
      sourceHY d_P j - condEntropy (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))) := by
    intro j s
    rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
    have hsw : (C.joint.map (fun t => (C.stageVal s t, t.2.2 j))).map Prod.swap = C.joint.map (fun t => (t.2.2 j, C.stageVal s t)) := by
      rw [InfoTheory.Bridge.map_comp_eq]; rfl
    have hfst : (C.joint.map (fun t => (t.2.2 j, C.stageVal s t))).fst = d_P.map (fun t => t.2 j) := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      have hm := congrArg (ProbDist.map (fun xy : (Bool × Bool) × (∀ j : Fin 3, d_Y j) => xy.2 j)) C.margXY
      rw [InfoTheory.Bridge.map_comp_eq] at hm; exact hm
    rw [hsw, hfst]; rfl
  have hstage_bds : ∀ s : Fin (r + 2),
      d_q * (α s + β s) ≤ ι s ∧
      iA s ≤ (1 / 4 : ℝ) * α s ∧ iA s - d_q * α s ≤ d ∧
      iB s ≤ (1 / 4 : ℝ) * β s ∧ iB s - d_q * β s ≤ d := by
    intro s
    have hmap_id_C : C.joint.map (fun t => (t.1, t.2.1, t.2.2)) = C.joint := by
      apply ProbDist.ext_pmf; funext ⟨u, x, y⟩; dsimp only [ProbDist.map]
      rw [Finset.sum_eq_single (u, x, y)]
      · simp
      · intro t _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hmk_C : IsMarkovChain C.joint := by
      have := C.markovY; rwa [hmap_id_C] at this
    obtain ⟨QU, hQU⟩ := exists_channel_of_markov d_P C.joint C.margXY hmk_C
    let ys0 : ∀ j : Fin 3, d_Y j := fin3OutEquiv (Option Bool × Option Bool) Bool Bool ((none, none), false, false)
    let Qs : Channel (Bool × Bool) (C.stageType s) := fun x =>
      (QU x).map (fun u => C.stageVal s (u, x, ys0))
    have hcp : C.joint.map (fun t => (C.stageVal s t, t.2)) = coupleAux d_P Qs := by
      rw [← hQU]; apply ProbDist.ext_pmf; funext ⟨us, ab, ys⟩
      dsimp only [ProbDist.map, coupleAux, Qs]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single ab]
      · rw [Finset.sum_eq_single ys]
        · have hsv : C.stageVal s (u, ab, ys) = C.stageVal s (u, ab, ys0) := rfl
          by_cases h : C.stageVal s (u, ab, ys0) = us <;> simp [hsv, h]
        · intro ys' _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ab' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hα_eq : α s = mutualInfo ((coupleAux d_P Qs).map (fun t => (t.1, t.2.1.1))) := by
      dsimp only [α]; rw [← hcp, InfoTheory.Bridge.map_comp_eq]; rfl
    have hβ_eq : β s = mutualInfo ((coupleAux d_P Qs).map (fun t => (t.1, t.2.1.2))) := by
      dsimp only [β]; rw [← hcp, InfoTheory.Bridge.map_comp_eq]; rfl
    have hiA_eq : iA s = mutualInfo ((coupleAux d_P Qs).map (fun t => (t.1, t.2.2 2))) := by
      dsimp only [iA]; rw [← hcp, InfoTheory.Bridge.map_comp_eq]; rfl
    have hiB_eq : iB s = mutualInfo ((coupleAux d_P Qs).map (fun t => (t.1, t.2.2 1))) := by
      dsimp only [iB]; rw [← hcp, InfoTheory.Bridge.map_comp_eq]; rfl
    have hι_eq : ι s = mutualInfo ((coupleAux d_P Qs).map (fun t => (t.1, t.2.2 0))) := by
      dsimp only [ι]; rw [← hcp, InfoTheory.Bridge.map_comp_eq]; rfl
    rw [hα_eq, hβ_eq, hiA_eq, hiB_eq, hι_eq]
    have hA := d_aux_bounds hmax_d Qs
    exact ⟨d_coupleAux_prod_erasure Qs, hA.2.1, hA.1, hA.2.2.2, hA.2.2.1⟩
  have hmonoA : ∀ s₁ s₂ : Fin (r + 2), s₁ ≤ s₂ → α s₁ ≤ α s₂ := fun s₁ s₂ hs => by
    have h1 := (nestedChain_prefix_info C).2.2 (fun xy => xy.1.1) s₁
    have h2 := (nestedChain_prefix_info C).2.2 (fun xy => xy.1.1) s₂
    dsimp only [α]; rw [← h1, ← h2]
    have hle := mutualInfo_map_fst_le_local
      (C.joint.map (fun t => ((fun k : {k : Fin (r + 1) // k.1 < s₂.1} => C.stageVal k.1.succ t), t.2.1.1)))
      (fun p (k : {k : Fin (r + 1) // k.1 < s₁.1}) => p ⟨k.1, lt_of_lt_of_le k.2 hs⟩)
    rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle
  have hmonoB : ∀ s₁ s₂ : Fin (r + 2), s₁ ≤ s₂ → β s₁ ≤ β s₂ := fun s₁ s₂ hs => by
    have h1 := (nestedChain_prefix_info C).2.2 (fun xy => xy.1.2) s₁
    have h2 := (nestedChain_prefix_info C).2.2 (fun xy => xy.1.2) s₂
    dsimp only [β]; rw [← h1, ← h2]
    have hle := mutualInfo_map_fst_le_local
      (C.joint.map (fun t => ((fun k : {k : Fin (r + 1) // k.1 < s₂.1} => C.stageVal k.1.succ t), t.2.1.2)))
      (fun p (k : {k : Fin (r + 1) // k.1 < s₁.1}) => p ⟨k.1, lt_of_lt_of_le k.2 hs⟩)
    rw [InfoTheory.Bridge.map_comp_eq] at hle; exact hle
  have hg1_s : ∀ s : Fin (r + 2), ι s - cvec s ≤ g1 := fun s => by
    dsimp only [g1, ι]; rw [hmi_stage 0 s]
    have hle : C.tuple cvec 1 ≤ condEntropy (C.joint.map (fun t => (t.2.2 0, C.stageVal s t))) + cvec s :=
      Finset.inf'_le _ (Finset.mem_univ s)
    linarith
  have hg2_eq : g2 = iB sB - cvec sB := by
    dsimp only [g2, iB]; rw [hmi_stage 1 sB]
    have ht2 : C.tuple cvec 2 = condEntropy (C.joint.map (fun t => (t.2.2 1, C.stageVal sB t))) + cvec sB := by
      unfold NestedChain.tuple; exact hsB
    rw [ht2]; ring
  have hg3_eq : g3 = iA sA - cvec sA := by
    dsimp only [g3, iA]; rw [hmi_stage 2 sA]
    have ht3 : C.tuple cvec 3 = condEntropy (C.joint.map (fun t => (t.2.2 2, C.stageVal sA t))) + cvec sA := by
      unfold NestedChain.tuple; exact hsA
    rw [ht3]; ring
  have hdot_eq : dot d_w (C.tuple cvec) = d_c + g2 + g3 - 2 * g1 := by
    unfold dot d_w d_c g1 g2 g3; rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add, d_HY1_eq, d_HY2_eq]; ring
  obtain ⟨hErA, hqA, hdA, _, _⟩ := hstage_bds sA
  obtain ⟨hErB, _, _, hqB, hdB⟩ := hstage_bds sB
  have hα_nn : ∀ s, 0 ≤ α s := fun _ => InfoTheory.Bridge.mutualInfo_nonneg _
  have hβ_nn : ∀ s, 0 ≤ β s := fun _ => InfoTheory.Bridge.mutualInfo_nonneg _
  rw [hdot_eq, hg2_eq, hg3_eq]
  change d_c + (iB sB - cvec sB) + (iA sA - cvec sA) - 2 * g1 ≤ d_c + d
  rcases le_total sA sB with hle | hle
  · have hα_le := hmonoA sA sB hle
    have h1 := hg1_s sA; have h2 := hg1_s sB
    have hq_val : d_q = 249 / 1000 := rfl
    rw [hq_val] at hErA hdA hErB hdB
    linarith [hα_nn sA, hβ_nn sA, hα_nn sB]
  · have hβ_le := hmonoB sB sA hle
    have h1 := hg1_s sA; have h2 := hg1_s sB
    have hq_val : d_q = 249 / 1000 := rfl
    rw [hq_val] at hErA hdA hErB hdB
    linarith [hβ_nn sB, hα_nn sB, hβ_nn sA]

/-! ### Part (iii) Upper Bound: `∀ v ∈ RparDet d_P, dot d_w v ≤ d_c` -/

private lemma d_RparDet_le : ∀ v ∈ RparDet d_P, dot d_w v ≤ d_c := by
  classical
  rintro _ ⟨d_par, hd_par, V, _, _, g, R, hR, rfl⟩
  let J := coupleAux d_P (detChannel (fun x l => g l x))
  have hdet_S : ∀ S : Finset (Fin d_par),
      condEntropy (J.map (fun t => ((fun l : S => t.1 l.1), t.2.2 0))) ≤
        condEntropy (J.map (fun t => ((fun l : S => t.1 l.1), t.2.2 2))) ∧
      condEntropy (J.map (fun t => ((fun l : S => t.1 l.1), t.2.2 0))) ≤
        condEntropy (J.map (fun t => ((fun l : S => t.1 l.1), t.2.2 1))) := by
    intro S
    let gS : Bool × Bool → (∀ l : S, V l.1) := fun ab l => g l.1 ab
    let QS : Channel (Bool × Bool) (∀ l : S, V l.1) := detChannel gS
    have hJ_S : J.map (fun t => ((fun l : S => t.1 l.1), t.2)) = coupleAux d_P QS := by
      apply ProbDist.ext_pmf; funext ⟨vs, ab, ys⟩
      dsimp only [ProbDist.map, J, coupleAux, detChannel, pointMass, QS]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (fun l => g l ab)]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single ab]
        · rw [Finset.sum_eq_single ys]
          · simp [gS, eq_comm]
          · intro ys' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro ab' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro v' _ hne; exact Finset.sum_eq_zero fun xy' _ => by
          by_cases hab : xy'.1 = ab
          · rw [hab]; simp [hne]
          · rw [if_neg]; intro heq; exact hab (Prod.mk.inj (Prod.mk.inj heq).2).1
      · intro h; exact absurd (Finset.mem_univ _) h
    have hA_det : mutualInfo ((coupleAux d_P QS).map (fun t => (t.1, t.2.2 2))) ≤
        d_q * mutualInfo ((coupleAux d_P QS).map (fun t => (t.1, t.2.1.1))) := by
      obtain ⟨postA, hpostA, hIA, hIZ_A⟩ := binary_bsc_mutualInfo (r := 1 / 2) (by norm_num) (by norm_num) (d_avgA QS)
      have hA1 : mutualInfo ((coupleAux d_P QS).map (fun t => (t.1, t.2.2 2))) =
          mutualInfo (((coupleAux d_P QS).map (fun t => (t.1, t.2.1.1, (t.2.2 2 : Bool)))).map (fun t => (t.1, t.2.2))) := by
        have hcast := mutualInfo_congr_snd_type (show d_Y 2 = Bool from rfl)
          ((coupleAux d_P QS).map (fun t => (t.1, t.2.2 2))) ((coupleAux d_P QS).map (fun t => (t.1, (t.2.2 2 : Bool)))) (fun _ _ => rfl)
        rw [hcast, InfoTheory.Bridge.map_comp_eq]; rfl
      have hA2 : (coupleAux d_P QS).map (fun t => (t.1, t.2.1.1)) =
          ((coupleAux d_P QS).map (fun t => (t.1, t.2.1.1, (t.2.2 2 : Bool)))).map (fun t => (t.1, t.2.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hA1, hA2, d_coupleAux_Y2, hIA, hIZ_A, Finset.mul_sum]
      let J_detA : ProbDist ((∀ l : S, V l.1) × Bool × Bool) :=
        { pmf := fun t => (jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel (1 / 2) (by norm_num) (by norm_num))).pmf (t.2.1, t.2.2) * (d_avgA QS t.2.1).pmf t.1
          nonneg := fun t => mul_nonneg ((jointOfChannel _ _).nonneg _) ((d_avgA QS _).nonneg _)
          sum_one := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            simp_rw [← Finset.mul_sum, (d_avgA QS _).sum_one, mul_one]; exact (jointOfChannel _ _).sum_one }
      change ∑ u, (J_detA.map Prod.fst).pmf u * _ ≤ ∑ u, d_q * ((J_detA.map Prod.fst).pmf u * _)
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : 0 < (J_detA.map Prod.fst).pmf u
      · have hpU_eq : (J_detA.map Prod.fst).pmf u = ((ProbDist.uniform (α := Bool × Bool)).map gS).pmf u := by
          dsimp only [J_detA, ProbDist.map, jointOfChannel, ProbDist.uniform, d_avgA, QS, detChannel, pointMass]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · simp only [↓reduceIte, Fintype.sum_prod_type]
            simp only [Fintype.card_bool, Nat.cast_ofNat]
            have hinner : ∀ a : Bool, ∑ y2 : Bool, (1 / 2 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) a).pmf y2 *
                ((1 / 2 : ℝ) * (if u = gS (a, true) then 1 else 0) + (1 / 2 : ℝ) * (if u = gS (a, false) then 1 else 0)) =
                (1 / 4 : ℝ) * (if gS (a, true) = u then 1 else 0) + (1 / 4 : ℝ) * (if gS (a, false) = u then 1 else 0) := fun a => by
              have hsum1 := (bscChannel (1 / 2) (by norm_num) (by norm_num) a).sum_one
              have hpull : ∀ c : ℝ, ∑ y2 : Bool, (1 / 2 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) a).pmf y2 * c = (1 / 2 : ℝ) * c := fun c => by
                have : ∀ y2, (1 / 2 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) a).pmf y2 * c =
                    ((1 / 2 : ℝ) * c) * (bscChannel (1 / 2) (by norm_num) (by norm_num) a).pmf y2 := fun _ => by ring
                simp_rw [this, ← Finset.mul_sum, hsum1, mul_one]
              rw [hpull]; by_cases h1 : gS (a, true) = u <;> by_cases h2 : gS (a, false) = u
              · simp [h1, h2]; ring
              · simp [h1, h2, Ne.symm h2]; ring
              · simp [h1, h2, Ne.symm h1]; ring
              · simp [h1, h2, Ne.symm h1, Ne.symm h2]
            simp_rw [hinner]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Fintype.sum_bool]; simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
            by_cases h1 : gS (a, true) = u <;> by_cases h2 : gS (a, false) = u <;> simp [h1, h2] <;> norm_num
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hpost_val : (postA u).pmf true =
            (∑ ab : Bool × Bool, if gS ab = u ∧ ab.1 = true then (1 / 4 : ℝ) else 0) /
              ((ProbDist.uniform (α := Bool × Bool)).map gS).pmf u := by
          rw [hpostA u true hu, hpU_eq]; congr 1
          dsimp only [ProbDist.map, jointOfChannel, ProbDist.uniform, d_avgA, QS, detChannel, pointMass]
          rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single true]
            · simp only [↓reduceIte, Fintype.card_bool, Nat.cast_ofNat]
              rw [Fintype.sum_bool, Fintype.sum_prod_type]
              simp only [Fintype.sum_bool, bscChannel, bscProbChannel, and_true, and_false, ↓reduceIte, add_zero]
              by_cases h1 : gS (true, true) = u <;> by_cases h2 : gS (true, false) = u
              · simp [h1, h2]; norm_num
              · simp [h1, h2, Ne.symm h2]; norm_num
              · simp [h1, h2, Ne.symm h1]; norm_num
              · simp [h1, h2, Ne.symm h1, Ne.symm h2]
            · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hbias := det_fn_bool_prod_bias gS u (by rwa [← hpU_eq])
        rw [← hpost_val] at hbias
        have hle := hierarchy_part_d_det_bias_le hbias
        rw [show (1 / 2 : ℝ) * |2 * (postA u).pmf true - 1| = |2 * (postA u).pmf true - 1| / 2 by ring,
          show d_q = 249 / 1000 from rfl]
        exact (mul_le_mul_of_nonneg_left hle hu.le).trans_eq (by ring)
      · have hu0 : (J_detA.map Prod.fst).pmf u = 0 := le_antisymm (not_lt.mp hu) ((J_detA.map Prod.fst).nonneg u)
        simp [hu0]
    have hB_det : mutualInfo ((coupleAux d_P QS).map (fun t => (t.1, t.2.2 1))) ≤
        d_q * mutualInfo ((coupleAux d_P QS).map (fun t => (t.1, t.2.1.2))) := by
      obtain ⟨postB, hpostB, hIB, hIZ_B⟩ := binary_bsc_mutualInfo (r := 1 / 2) (by norm_num) (by norm_num) (d_avgB QS)
      have hB1 : mutualInfo ((coupleAux d_P QS).map (fun t => (t.1, t.2.2 1))) =
          mutualInfo (((coupleAux d_P QS).map (fun t => (t.1, t.2.1.2, (t.2.2 1 : Bool)))).map (fun t => (t.1, t.2.2))) := by
        have hcast := mutualInfo_congr_snd_type (show d_Y 1 = Bool from rfl)
          ((coupleAux d_P QS).map (fun t => (t.1, t.2.2 1))) ((coupleAux d_P QS).map (fun t => (t.1, (t.2.2 1 : Bool)))) (fun _ _ => rfl)
        rw [hcast, InfoTheory.Bridge.map_comp_eq]; rfl
      have hB2 : (coupleAux d_P QS).map (fun t => (t.1, t.2.1.2)) =
          ((coupleAux d_P QS).map (fun t => (t.1, t.2.1.2, (t.2.2 1 : Bool)))).map (fun t => (t.1, t.2.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hB1, hB2, d_coupleAux_Y1, hIB, hIZ_B, Finset.mul_sum]
      let J_detB : ProbDist ((∀ l : S, V l.1) × Bool × Bool) :=
        { pmf := fun t => (jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel (1 / 2) (by norm_num) (by norm_num))).pmf (t.2.1, t.2.2) * (d_avgB QS t.2.1).pmf t.1
          nonneg := fun t => mul_nonneg ((jointOfChannel _ _).nonneg _) ((d_avgB QS _).nonneg _)
          sum_one := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            simp_rw [← Finset.mul_sum, (d_avgB QS _).sum_one, mul_one]; exact (jointOfChannel _ _).sum_one }
      change ∑ u, (J_detB.map Prod.fst).pmf u * _ ≤ ∑ u, d_q * ((J_detB.map Prod.fst).pmf u * _)
      refine Finset.sum_le_sum fun u _ => ?_
      by_cases hu : 0 < (J_detB.map Prod.fst).pmf u
      · let gS' : Bool × Bool → (∀ l : S, V l.1) := fun ba => gS (ba.2, ba.1)
        have hpU_eq : (J_detB.map Prod.fst).pmf u = ((ProbDist.uniform (α := Bool × Bool)).map gS').pmf u := by
          dsimp only [J_detB, ProbDist.map, jointOfChannel, ProbDist.uniform, d_avgB, QS, detChannel, pointMass, gS']
          rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · simp only [↓reduceIte, Fintype.sum_prod_type]
            simp only [Fintype.card_bool, Nat.cast_ofNat]
            have hinner : ∀ b : Bool, ∑ y1 : Bool, (1 / 2 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) b).pmf y1 *
                ((1 / 2 : ℝ) * (if u = gS (true, b) then 1 else 0) + (1 / 2 : ℝ) * (if u = gS (false, b) then 1 else 0)) =
                (1 / 4 : ℝ) * (if gS (true, b) = u then 1 else 0) + (1 / 4 : ℝ) * (if gS (false, b) = u then 1 else 0) := fun b => by
              have hsum1 := (bscChannel (1 / 2) (by norm_num) (by norm_num) b).sum_one
              have hpull : ∀ c : ℝ, ∑ y1 : Bool, (1 / 2 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) b).pmf y1 * c = (1 / 2 : ℝ) * c := fun c => by
                have : ∀ y1, (1 / 2 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) b).pmf y1 * c =
                    ((1 / 2 : ℝ) * c) * (bscChannel (1 / 2) (by norm_num) (by norm_num) b).pmf y1 := fun _ => by ring
                simp_rw [this, ← Finset.mul_sum, hsum1, mul_one]
              rw [hpull]; by_cases h1 : gS (true, b) = u <;> by_cases h2 : gS (false, b) = u
              · simp [h1, h2]; ring
              · simp [h1, h2, Ne.symm h2]; ring
              · simp [h1, h2, Ne.symm h1]; ring
              · simp [h1, h2, Ne.symm h1, Ne.symm h2]
            simp_rw [hinner]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Fintype.sum_bool]; simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat]
            by_cases h1 : gS (true, b) = u <;> by_cases h2 : gS (false, b) = u <;> simp [h1, h2] <;> norm_num
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hpost_val : (postB u).pmf true =
            (∑ ba : Bool × Bool, if gS' ba = u ∧ ba.1 = true then (1 / 4 : ℝ) else 0) /
              ((ProbDist.uniform (α := Bool × Bool)).map gS').pmf u := by
          rw [hpostB u true hu, hpU_eq]; congr 1
          dsimp only [ProbDist.map, jointOfChannel, ProbDist.uniform, d_avgB, QS, detChannel, pointMass, gS']
          rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
          · rw [Fintype.sum_prod_type, Finset.sum_eq_single true]
            · simp only [↓reduceIte, Fintype.card_bool, Nat.cast_ofNat]
              rw [Fintype.sum_bool, Fintype.sum_prod_type]
              simp only [Fintype.sum_bool, bscChannel, bscProbChannel, and_true, and_false, ↓reduceIte, add_zero]
              by_cases h1 : gS (true, true) = u <;> by_cases h2 : gS (false, true) = u
              · simp [h1, h2]; norm_num
              · simp [h1, h2, Ne.symm h2]; norm_num
              · simp [h1, h2, Ne.symm h1]; norm_num
              · simp [h1, h2, Ne.symm h1, Ne.symm h2]
            · intro b' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hbias := det_fn_bool_prod_bias gS' u (by rwa [← hpU_eq])
        rw [← hpost_val] at hbias
        have hle := hierarchy_part_d_det_bias_le hbias
        rw [show (1 / 2 : ℝ) * |2 * (postB u).pmf true - 1| = |2 * (postB u).pmf true - 1| / 2 by ring,
          show d_q = 249 / 1000 from rfl]
        exact (mul_le_mul_of_nonneg_left hle hu.le).trans_eq (by ring)
      · have hu0 : (J_detB.map Prod.fst).pmf u = 0 := le_antisymm (not_lt.mp hu) ((J_detB.map Prod.fst).nonneg u)
        simp [hu0]
    have hEr' := d_coupleAux_prod_erasure QS
    have hmi_ce : ∀ j : Fin 3,
        mutualInfo ((coupleAux d_P QS).map (fun t => (t.1, t.2.2 j))) =
        shannonEntropy ((coupleAux d_P QS).map Prod.fst) - condEntropy (J.map (fun t => ((fun l : S => t.1 l.1), t.2.2 j))) := by
      intro j; rw [mutualInfo_eq_shannon_sub_cond']
      have hfst : ((coupleAux d_P QS).map (fun t => (t.1, t.2.2 j))).fst = (coupleAux d_P QS).map Prod.fst := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
      have hm : (coupleAux d_P QS).map (fun t => (t.1, t.2.2 j)) = J.map (fun t => ((fun l : S => t.1 l.1), t.2.2 j)) := by
        rw [← hJ_S, InfoTheory.Bridge.map_comp_eq]; rfl
      rw [hfst, hm]
    rw [hmi_ce 0] at hEr'
    rw [hmi_ce 2] at hA_det; rw [hmi_ce 1] at hB_det
    have hnnA := InfoTheory.Bridge.mutualInfo_nonneg ((coupleAux d_P QS).map (fun t => (t.1, t.2.1.1)))
    have hnnB := InfoTheory.Bridge.mutualInfo_nonneg ((coupleAux d_P QS).map (fun t => (t.1, t.2.1.2)))
    dsimp only [d_q] at *; constructor <;> nlinarith
  have hphi2 : parallelPhi (J.map (fun t => (t.1, t.2.2 0))) R ≤ parallelPhi (J.map (fun t => (t.1, t.2.2 2))) R := by
    unfold parallelPhi; rw [Finset.le_inf'_iff]; intro S _
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ S)) ?_
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    have h1 := (hdet_S S).1; exact add_le_add h1 le_rfl
  have hphi1 : parallelPhi (J.map (fun t => (t.1, t.2.2 0))) R ≤ parallelPhi (J.map (fun t => (t.1, t.2.2 1))) R := by
    unfold parallelPhi; rw [Finset.le_inf'_iff]; intro S _
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ S)) ?_
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
    have h2 := (hdet_S S).2; exact add_le_add h2 le_rfl
  unfold dot d_w parallelTuple; rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
  change 2 * (sourceHY d_P 0 - parallelPhiConst (J.map fun t => t.1) R + parallelPhi (J.map fun t => (t.1, t.2.2 0)) R) +
    (-1) * (sourceHY d_P 1 - parallelPhiConst (J.map fun t => t.1) R + parallelPhi (J.map fun t => (t.1, t.2.2 1)) R) +
    (-1) * (sourceHY d_P 2 - parallelPhiConst (J.map fun t => t.1) R + parallelPhi (J.map fun t => (t.1, t.2.2 2)) R) ≤ d_c
  dsimp only [d_c]; rw [d_HY1_eq, d_HY2_eq]; linarith

/-! ### Part (ii) Attainment in `Rm d_P 1` and Part (i) Attainment in `RparStoch d_P` -/

private lemma d_Jfunc_monotone : MonotoneOn Jfunc (Set.Icc (0 : ℝ) 1) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 1) Jfunc_continuous.continuousOn
    (fun x hx => by
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hx
      exact (Jfunc_hasDerivAt (by linarith [hx'.1]) hx'.2).differentiableAt.differentiableWithinAt)
    (fun x hx => by
      have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := by simpa [interior_Icc] using hx
      rw [(Jfunc_hasDerivAt (by linarith [hx'.1]) hx'.2).deriv]
      exact div_nonneg (myAtanh_pos hx'.1 hx'.2).le (Real.log_pos (by norm_num)).le)

private lemma d_QA_mi {zStar : ℝ} (hzStar : zStar ∈ Set.Ioo (0 : ℝ) 1) :
    let Q_A : Channel (Bool × Bool) Bool := fun ab => bscChannel zStar hzStar.1.le hzStar.2.le ab.1
    mutualInfo ((coupleAux d_P Q_A).map (fun t => (t.1, t.2.1.1))) = Jfunc zStar ∧
    mutualInfo ((coupleAux d_P Q_A).map (fun t => (t.1, t.2.2 2))) = Jfunc ((1 / 2) * zStar) := by
  intro Q_A
  let QA_eff : Channel Bool Bool := bscChannel zStar hzStar.1.le hzStar.2.le
  have havg : d_avgA Q_A = QA_eff := by
    funext a; apply ProbDist.ext_pmf; funext u; dsimp only [d_avgA, Q_A, QA_eff]; ring
  obtain ⟨postA, hpostA, hIA, hIZ⟩ := binary_bsc_mutualInfo (r := 1 / 2) (by norm_num) (by norm_num) QA_eff
  let J_eff : ProbDist (Bool × Bool × Bool) :=
    { pmf := fun t => (jointOfChannel (ProbDist.uniform (α := Bool)) (bscChannel (1 / 2) (by norm_num) (by norm_num))).pmf (t.2.1, t.2.2) * (QA_eff t.2.1).pmf t.1
      nonneg := fun t => mul_nonneg ((jointOfChannel _ _).nonneg _) ((QA_eff _).nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp_rw [← Finset.mul_sum, (QA_eff _).sum_one, mul_one]; exact (jointOfChannel _ _).sum_one }
  have hbias : ∀ u : Bool, |2 * (postA u).pmf true - 1| = zStar := by
    intro u
    have hpu : (J_eff.map Prod.fst).pmf u = 1 / 2 := by
      dsimp only [J_eff, ProbDist.map, jointOfChannel, ProbDist.uniform, QA_eff, bscChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · simp only [↓reduceIte, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
        cases u <;> simp [bscProbChannel] <;> ring
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hp_val := hpostA u true (by rw [hpu]; norm_num)
    have hnum : (J_eff.map (fun t => (t.2.1, t.1))).pmf (true, u) =
        (if u = true then (1 + zStar) / 4 else (1 - zStar) / 4) := by
      dsimp only [J_eff, ProbDist.map, jointOfChannel, ProbDist.uniform, QA_eff, bscChannel]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single true]
        · simp only [↓reduceIte, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat]
          cases u <;> simp [bscProbChannel] <;> ring
        · intro a' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hp_val, hnum, hpu]
    cases u
    · simp; rw [show 2 * ((1 - zStar) / 4 * 2) - 1 = -zStar by ring, abs_neg, abs_of_nonneg hzStar.1.le]
    · simp; rw [show 2 * ((1 + zStar) / 4 * 2) - 1 = zStar by ring, abs_of_nonneg hzStar.1.le]
  have hA1 : mutualInfo ((coupleAux d_P Q_A).map (fun t => (t.1, t.2.2 2))) =
      mutualInfo (((coupleAux d_P Q_A).map (fun t => (t.1, t.2.1.1, (t.2.2 2 : Bool)))).map (fun t => (t.1, t.2.2))) := by
    have hcast := mutualInfo_congr_snd_type (show d_Y 2 = Bool from rfl)
      ((coupleAux d_P Q_A).map (fun t => (t.1, t.2.2 2))) ((coupleAux d_P Q_A).map (fun t => (t.1, (t.2.2 2 : Bool))))
      (fun u y => by dsimp only [ProbDist.map]; rfl)
    rw [hcast, InfoTheory.Bridge.map_comp_eq]; rfl
  have hA2 : (coupleAux d_P Q_A).map (fun t => (t.1, t.2.1.1)) =
      ((coupleAux d_P Q_A).map (fun t => (t.1, t.2.1.1, (t.2.2 2 : Bool)))).map (fun t => (t.1, t.2.1)) := by
    rw [InfoTheory.Bridge.map_comp_eq]; rfl
  rw [hA1, hA2, d_coupleAux_Y2, havg, hIA, hIZ]
  constructor <;> (simp_rw [hbias]; rw [← Finset.sum_mul, ProbDist.sum_one, one_mul])

set_option maxHeartbeats 600000 in
private lemma d_R1_att {zStar : ℝ} (hzStar : zStar ∈ Set.Ioo (0 : ℝ) 1)
    (hmax_d : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ zStar → Jfunc ((1 / 2) * z) - d_q * Jfunc z < Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar) :
    ∃ v ∈ Rm d_P 1, dot d_w v = d_c + (Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar) := by
  classical
  let d := Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar
  let Q_A : Channel (Bool × Bool) Bool := fun ab => bscChannel zStar hzStar.1.le hzStar.2.le ab.1
  let C1 := nestedChainOfChannel d_P Q_A
  let c1 : Fin 3 → ℝ := ![0, d_q * Jfunc zStar, d_q * Jfunc zStar + condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1)))]
  have hJ_nn : 0 ≤ Jfunc zStar := by
    have h0 : Jfunc 0 = 0 := by
      unfold Jfunc binaryEntropy negPLogP log2; rw [if_neg (by norm_num), if_neg (by norm_num)]
      rw [show (1 + (0 : ℝ)) / 2 = (2 : ℝ)⁻¹ by norm_num, show (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']; ring
    rw [← h0]; exact d_Jfunc_monotone ⟨le_rfl, zero_le_one⟩ ⟨hzStar.1.le, hzStar.2.le⟩ hzStar.1.le
  have hIA_eq := d_QA_mi hzStar
  have hfeas1 : C1.FeasibleCosts c1 := by
    refine ⟨rfl, fun s => ?_⟩
    fin_cases s
    · change 0 ≤ c1 1 - c1 0 ∧ c1 1 - c1 0 ≤ C1.stageStepInfo 0
      have hc10 : c1 1 - c1 0 = d_q * Jfunc zStar := by simp [c1]
      rw [hc10]
      refine ⟨mul_nonneg (by norm_num) hJ_nn, ?_⟩
      have hstep0 : C1.stageStepInfo 0 = mutualInfo ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))) := by
        unfold NestedChain.stageStepInfo
        rw [condMutualInfo_eq_condEntropy_sub', mutualInfo_eq_shannon_sub_cond',
          InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        have h1 : condEntropy (C1.joint.map (fun t => (t.2.1, C1.stageVal 0 t))) = shannonEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))).fst := by
          let eU : C1.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
          have h := condEntropy_map_prodCongr (C1.joint.map (fun t => (t.2.1, C1.stageVal 0 t))) (Equiv.refl _) eU
          rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
          rw [← h, fst_eq_map, InfoTheory.Bridge.map_comp_eq]
          have hc1 := congrArg (ProbDist.map Prod.fst) C1.margXY
          have hc2 := congrArg (ProbDist.map Prod.fst) (coupleAux_marg d_P Q_A)
          rw [InfoTheory.Bridge.map_comp_eq] at hc1 hc2
          exact congrArg shannonEntropy (hc1.trans hc2.symm)
        have h2 : condEntropy (C1.joint.map (fun t => (t.2.1, (C1.stageVal 1 t, C1.stageVal 0 t)))) =
            condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))) := by
          let eVU : (C1.stageType 1 × C1.stageType 0) ≃ Bool :=
            (Equiv.prodCongr (Equiv.cast (by dsimp only [C1]; unfold NestedChain.stageType nestedChainOfChannel; simp))
              (Equiv.cast (by unfold NestedChain.stageType; simp))).trans (Equiv.prodPUnit Bool)
          have h := condEntropy_map_prodCongr (C1.joint.map (fun t => (t.2.1, (C1.stageVal 1 t, C1.stageVal 0 t)))) (Equiv.refl _) eVU
          rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
          have hm : C1.joint.map ((fun ab => ((Equiv.refl (Bool × Bool)) ab.1, eVU ab.2)) ∘ fun t => (t.2.1, (C1.stageVal 1 t, C1.stageVal 0 t))) =
              (coupleAux d_P Q_A).map (fun t => (t.2.1, t.1)) := by
            refine (InfoTheory.Bridge.map_comp_eq _ _ _).trans ?_; rfl
          exact congrArg condEntropy hm
        change condEntropy (C1.joint.map (fun t => (t.2.1, C1.stageVal 0 t))) -
            condEntropy (C1.joint.map (fun t => (t.2.1, (C1.stageVal 1 t, C1.stageVal 0 t)))) = _
        rw [h1, h2]
      rw [hstep0]
      have hdpi : mutualInfo ((coupleAux d_P Q_A).map (fun t => (t.1, t.2.1.1))) ≤
          mutualInfo ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))) := by
        rw [mutualInfo_comm' ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1)))]
        have hsw : ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))).map Prod.swap = (coupleAux d_P Q_A).map (fun t => (t.1, t.2.1)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        rw [hsw]
        have := mutualInfo_map_snd_le_local ((coupleAux d_P Q_A).map (fun t => (t.1, t.2.1))) Prod.fst
        rw [InfoTheory.Bridge.map_comp_eq] at this; exact this
      rw [hIA_eq.1] at hdpi; dsimp only [d_q]; nlinarith
    · change 0 ≤ c1 2 - c1 1 ∧ c1 2 - c1 1 ≤ C1.stageStepInfo 1
      have hc21 : c1 2 - c1 1 = condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))) := by simp [c1]
      rw [hc21]
      have hstep1 : C1.stageStepInfo 1 = condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))) := by
        unfold NestedChain.stageStepInfo
        rw [condMutualInfo_eq_condEntropy_sub', InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]
        have h1 : condEntropy (C1.joint.map (fun t => (t.2.1, C1.stageVal 1 t))) = condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))) := by
          let eV : C1.stageType 1 ≃ Bool := Equiv.cast (by dsimp only [C1]; unfold NestedChain.stageType nestedChainOfChannel; simp)
          have h := condEntropy_map_prodCongr (C1.joint.map (fun t => (t.2.1, C1.stageVal 1 t))) (Equiv.refl _) eV
          rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
          have hm : C1.joint.map ((fun ab => ((Equiv.refl (Bool × Bool)) ab.1, eV ab.2)) ∘ fun t => (t.2.1, C1.stageVal 1 t)) =
              (coupleAux d_P Q_A).map (fun t => (t.2.1, t.1)) := by
            refine (InfoTheory.Bridge.map_comp_eq _ _ _).trans ?_; rfl
          exact congrArg condEntropy hm
        have h2 : condEntropy (C1.joint.map (fun t => (t.2.1, (C1.stageVal 2 t, C1.stageVal 1 t)))) = 0 := by
          apply le_antisymm _ (condEntropy_nonneg _)
          let eX : C1.stageType 2 → Bool × Bool := fun x => (show C1.stageType 2 = (Bool × Bool) by unfold NestedChain.stageType; simp) ▸ x
          unfold condEntropy
          have hs := InfoTheory.Bridge.shannonEntropy_map_injective (C1.joint.map (fun t => (C1.stageVal 2 t, C1.stageVal 1 t)))
            (f := fun p => (eX p.1, p)) (fun a b h => (Prod.mk.inj h).2)
          rw [InfoTheory.Bridge.map_comp_eq] at hs
          have hfun : (fun p => (eX p.1, p)) ∘ (fun t => (C1.stageVal 2 t, C1.stageVal 1 t)) = (fun t => (t.2.1, (C1.stageVal 2 t, C1.stageVal 1 t))) := by
            funext t; refine Prod.ext ?_ rfl; dsimp only [eX, NestedChain.stageVal]; norm_num; rfl
          rw [hfun] at hs
          have hsd : (C1.joint.map (fun t => (t.2.1, (C1.stageVal 2 t, C1.stageVal 1 t)))).snd = C1.joint.map (fun t => (C1.stageVal 2 t, C1.stageVal 1 t)) := by
            rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hs, hsd, sub_self]
        change condEntropy (C1.joint.map (fun t => (t.2.1, C1.stageVal 1 t))) -
            condEntropy (C1.joint.map (fun t => (t.2.1, (C1.stageVal 2 t, C1.stageVal 1 t)))) = _
        rw [h1, h2, sub_zero]
      rw [hstep1]; exact ⟨condEntropy_nonneg _, le_rfl⟩
  have hC1_ge : d_c + d ≤ dot d_w (C1.tuple c1) := by
    have hY0_ge : sourceHY d_P 0 ≤ C1.tuple c1 1 := by
      have ht1 : C1.tuple c1 1 = Finset.univ.inf' Finset.univ_nonempty
          (fun s : Fin 3 => condEntropy (C1.joint.map (fun t => (t.2.2 0, C1.stageVal s t))) + c1 s) := rfl
      rw [ht1, Finset.le_inf'_iff]; intro s _
      have hI0 : mutualInfo (C1.joint.map (fun t => (C1.stageVal s t, t.2.2 0))) =
          sourceHY d_P 0 - condEntropy (C1.joint.map (fun t => (t.2.2 0, C1.stageVal s t))) := by
        rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond']
        have hsw : (C1.joint.map (fun t => (C1.stageVal s t, t.2.2 0))).map Prod.swap = C1.joint.map (fun t => (t.2.2 0, C1.stageVal s t)) := by
          rw [InfoTheory.Bridge.map_comp_eq]; rfl
        have hfst : (C1.joint.map (fun t => (t.2.2 0, C1.stageVal s t))).fst = d_P.map (fun t => t.2 0) := by
          rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
          have hm := congrArg (ProbDist.map (fun xy : (Bool × Bool) × (∀ j : Fin 3, d_Y j) => xy.2 0)) C1.margXY
          rw [InfoTheory.Bridge.map_comp_eq] at hm; exact hm
        rw [hsw, hfst]; rfl
      have hmi1_aux : sourceHY d_P 0 - condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, t.1))) = d_q * Jfunc zStar := by
        let J_A : ProbDist (Option Bool × Bool) := (coupleAux d_P Q_A).map (fun t => ((t.2.2 0).1, t.1))
        let P_B : ProbDist (Option Bool) := pushforward (ProbDist.uniform (α := Bool)) (erasureChannel d_q (by norm_num) (by norm_num))
        have hprod_Y0 : (coupleAux d_P Q_A).map (fun t => ((t.2.2 0 : Option Bool × Option Bool), t.1)) =
            (J_A.prod P_B).map (fun p => ((p.1.1, p.2), p.1.2)) := by
          apply ProbDist.ext_pmf; funext ⟨⟨ea, eb⟩, u⟩
          dsimp only [ProbDist.map, ProbDist.prod, J_A, P_B, pushforward, coupleAux, d_P, jointOfChannel, Q_A]
          have hLHS : ∑ t : Bool × (Bool × Bool) × (∀ j : Fin 3, d_Y j),
              (if ((t.2.2 0 : Option Bool × Option Bool), t.1) = ((ea, eb), u) then (ProbDist.uniform (α := Bool × Bool)).pmf t.2.1 *
                (d_W t.2.1).pmf t.2.2 * (bscChannel zStar hzStar.1.le hzStar.2.le t.2.1.1).pmf t.1 else 0) =
              (∑ a : Bool, (1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u) *
              (∑ b : Bool, (1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) b).pmf eb) := by
            rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
            · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
              have hinner : ∀ a b : Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
                  (if ((ys 0 : Option Bool × Option Bool), u) = ((ea, eb), u) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) *
                    (d_W (a, b)).pmf ys * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u else 0) =
                  ((1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u) *
                  ((1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) b).pmf eb) := fun a b => by
                have hpmf := congrArg (fun d => d.pmf (ea, eb)) (d_W_map_0 (a, b))
                dsimp only [ProbDist.map] at hpmf
                have hrew : ∑ ys : ∀ j : Fin 3, d_Y j,
                    (if ((ys 0 : Option Bool × Option Bool), u) = ((ea, eb), u) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u else 0) =
                    ((ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u) *
                      ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 0 : Option Bool × Option Bool) = (ea, eb) then (d_W (a, b)).pmf ys else 0) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
                  by_cases h2 : (ys 0 : Option Bool × Option Bool) = (ea, eb)
                  · rw [if_pos (show ((ys 0 : Option Bool × Option Bool), u) = ((ea, eb), u) by rw [h2]; rfl), if_pos h2]; ring
                  · rw [if_neg (show ((ys 0 : Option Bool × Option Bool), u) ≠ ((ea, eb), u) from fun h => h2 (Prod.mk.inj h).1), if_neg h2, mul_zero]
                rw [hrew, d_W_sum_0 (a, b) (ea, eb)]; dsimp only [ProbDist.uniform, ProbDist.prod]; norm_num [Fintype.card_prod, Fintype.card_bool]; ring
              trans (∑ a : Bool, ∑ b : Bool,
                ((1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u) *
                ((1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) b).pmf eb))
              · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hinner a b
              · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
            · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj h).2)
            · intro h; exact absurd (Finset.mem_univ _) h
          trans ((∑ a : Bool, (1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u) *
              (∑ b : Bool, (1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) b).pmf eb))
          · refine (Finset.sum_congr rfl fun t _ => ?_).trans hLHS
            by_cases h : ((t.2.2 0 : Option Bool × Option Bool), t.1) = ((ea, eb), u)
            · exact (if_pos h).trans (if_pos h).symm
            · exact (if_neg h).trans (if_neg h).symm
          · symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single (ea, u)]
            · rw [Finset.sum_eq_single eb]
              · simp only [↓reduceIte]; refine congrArg₂ (· * ·) ?_ ?_
                · rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
                  · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
                    refine Finset.sum_congr rfl fun a _ => ?_
                    have hterm : ∀ b : Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
                        (if ((ys 0).1, u) = (ea, u) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) *
                          (d_W (a, b)).pmf ys * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u else 0) =
                        (1 / 4 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u := fun b => by
                      have hrew : ∑ ys : ∀ j : Fin 3, d_Y j,
                          (if ((ys 0).1, u) = (ea, u) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u else 0) =
                          ((ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u) *
                            ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 0).1 = ea then (d_W (a, b)).pmf ys else 0) := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
                        by_cases h2 : (ys 0).1 = ea
                        · rw [if_pos (show ((ys 0).1, u) = (ea, u) by rw [h2]), if_pos h2]; ring
                        · rw [if_neg (show ((ys 0).1, u) ≠ (ea, u) from fun h => h2 (Prod.mk.inj h).1), if_neg h2, mul_zero]
                      rw [hrew, d_W_sum_01 (a, b) ea]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]; ring
                    trans (∑ b : Bool, (1 / 4 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u)
                    · refine Finset.sum_congr rfl fun b _ => ?_
                      dsimp only; refine (Finset.sum_congr rfl fun ys _ => ?_).trans (hterm b)
                      by_cases h : ((ys 0).1, u) = (ea, u)
                      · rw [if_pos h, if_pos h]
                      · rw [if_neg h, if_neg h]
                    · rw [Fintype.sum_bool]; ring
                  · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj h).2)
                  · intro h; exact absurd (Finset.mem_univ _) h
                · dsimp only [ProbDist.snd]; refine Finset.sum_congr rfl fun b _ => by simp [ProbDist.uniform]
              · intro eb' _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro p _ hne; exact Finset.sum_eq_zero fun eb' _ => by
                rw [if_neg]; intro heq; exact hne (Prod.ext (Prod.mk.inj (Prod.mk.inj heq).1).1 (Prod.mk.inj heq).2)
            · intro h; exact absurd (Finset.mem_univ _) h
        have hce_cast : condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, t.1))) =
            condEntropy ((coupleAux d_P Q_A).map (fun t => ((t.2.2 0 : Option Bool × Option Bool), t.1))) := by
          have h := condEntropy_map_prodCongr ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, t.1)))
            (Equiv.cast (show d_Y 0 = (Option Bool × Option Bool) from rfl)) (Equiv.refl Bool)
          rw [InfoTheory.Bridge.map_comp_eq] at h; exact h.symm
        have hce_split : condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, t.1))) =
            condEntropy J_A + shannonEntropy P_B := by
          rw [hce_cast, hprod_Y0]; unfold condEntropy
          have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective (J_A.prod P_B)
            (f := fun p => ((p.1.1, p.2), p.1.2))
            (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj h).2) (Prod.mk.inj (Prod.mk.inj h).1).2)
          have hsd : ((J_A.prod P_B).map (fun p => ((p.1.1, p.2), p.1.2))).snd = J_A.snd := by
            rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
            have : ((Prod.snd : (Option Bool × Option Bool) × Bool → Bool) ∘ fun p : (Option Bool × Bool) × Option Bool => ((p.1.1, p.2), p.1.2)) =
                Prod.snd ∘ Prod.fst := rfl
            rw [this, ← InfoTheory.Bridge.map_comp_eq, ← fst_eq_map, probDist_prod_fst_local, snd_eq_map]
          rw [hs1, InfoTheory.Bridge.shannonEntropy_prod, hsd]; ring
        have hfst_split : sourceHY d_P 0 = shannonEntropy J_A.fst + shannonEntropy P_B := by
          have hm : d_P.map (fun t => (t.2 0 : Option Bool × Option Bool)) = J_A.fst.prod P_B := by
            have h1 : d_P.map (fun t => (t.2 0 : Option Bool × Option Bool)) =
                ((coupleAux d_P Q_A).map (fun t => ((t.2.2 0 : Option Bool × Option Bool), t.1))).fst := by
              rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
              have hc := congrArg (ProbDist.map (fun xy : (Bool × Bool) × (∀ j : Fin 3, d_Y j) => (xy.2 0 : Option Bool × Option Bool))) (coupleAux_marg d_P Q_A)
              rw [InfoTheory.Bridge.map_comp_eq] at hc; exact hc.symm
            have hid : P_B = P_B.map id := by
              apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.map]; rw [Finset.sum_eq_single x]
              · simp
              · intro y _ hne; simp [hne]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [h1, hprod_Y0, fst_eq_map, InfoTheory.Bridge.map_comp_eq, fst_eq_map]
            calc (J_A.prod P_B).map (Prod.fst ∘ fun p => ((p.1.1, p.2), p.1.2))
                = (J_A.map Prod.fst).prod (P_B.map id) := (probDist_map_prod J_A P_B Prod.fst id).symm
              _ = (J_A.map Prod.fst).prod P_B := by rw [← hid]
          unfold sourceHY
          have hs := shannonEntropy_congr_type (show d_Y 0 = (Option Bool × Option Bool) from rfl)
            (d_P.map (fun t => t.2 0)) (d_P.map (fun t => (t.2 0 : Option Bool × Option Bool)))
            (fun y => by dsimp only [ProbDist.map]; rfl)
          rw [hs, hm, InfoTheory.Bridge.shannonEntropy_prod]
        have hI_JA : shannonEntropy J_A.fst - condEntropy J_A = d_q * Jfunc zStar := by
          rw [← mutualInfo_eq_shannon_sub_cond', mutualInfo_comm']
          have hsw2 : J_A.map Prod.swap = (coupleAux d_P Q_A).map (fun t => (t.1, (t.2.2 0).1)) := by
            dsimp only [J_A]; rw [InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hsw2]
          have havg : d_avgA Q_A = bscChannel zStar hzStar.1.le hzStar.2.le := by
            funext a; apply ProbDist.ext_pmf; funext u; dsimp only [d_avgA, Q_A]; ring
          have h1 := binary_erasure_mutualInfo (q := d_q) (by norm_num) (by norm_num) (bscChannel zStar hzStar.1.le hzStar.2.le)
          have hm1 : (coupleAux d_P Q_A).map (fun t => (t.1, (t.2.2 0).1)) = ((coupleAux d_P Q_A).map (fun t => (t.1, t.2.1.1, (t.2.2 0).1))).map (fun t => (t.1, t.2.2)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; rfl
          have hm2 : (coupleAux d_P Q_A).map (fun t => (t.1, t.2.1.1)) = ((coupleAux d_P Q_A).map (fun t => (t.1, t.2.1.1, (t.2.2 0).1))).map (fun t => (t.1, t.2.1)) := by
            rw [InfoTheory.Bridge.map_comp_eq]; rfl
          rw [hm1, d_coupleAux_Y01, havg, h1, ← havg, ← d_coupleAux_Y01, ← hm2, hIA_eq.1]
        linarith
      have hI_le_c : mutualInfo (C1.joint.map (fun t => (C1.stageVal s t, t.2.2 0))) ≤ c1 s := by
        fin_cases s
        · change mutualInfo (C1.joint.map (fun t => (C1.stageVal 0 t, t.2.2 0))) ≤ 0
          have : Unique (C1.stageType 0) := by unfold NestedChain.stageType; simp; infer_instance
          rw [mutualInfo_eq_shannon_sub_cond']
          have h0 : shannonEntropy (C1.joint.map (fun t => (C1.stageVal 0 t, t.2.2 0))).fst = 0 := by
            apply le_antisymm _ (InfoTheory.Bridge.shannonEntropy_nonneg _)
            calc _ ≤ log2 (Fintype.card (C1.stageType 0) : ℝ) := shannonEntropy_le_log2_card _
              _ = 0 := by rw [Fintype.card_unique]; simp [log2]
          linarith [condEntropy_nonneg (C1.joint.map (fun t => (C1.stageVal 0 t, t.2.2 0)))]
        · change mutualInfo (C1.joint.map (fun t => (C1.stageVal 1 t, t.2.2 0))) ≤ c1 1
          have hc11 : c1 1 = d_q * Jfunc zStar := by simp [c1]
          have hI0_1 : mutualInfo (C1.joint.map (fun t => (C1.stageVal 1 t, t.2.2 0))) =
              sourceHY d_P 0 - condEntropy (C1.joint.map (fun t => (t.2.2 0, C1.stageVal 1 t))) := hI0
          rw [hc11, hI0_1]
          let eB : C1.stageType 1 ≃ Bool := Equiv.cast (by dsimp only [C1]; unfold NestedChain.stageType nestedChainOfChannel; simp)
          have h1 : condEntropy (C1.joint.map (fun t => (t.2.2 0, C1.stageVal 1 t))) =
              condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, t.1))) := by
            have h := condEntropy_map_prodCongr (C1.joint.map (fun t => (t.2.2 0, C1.stageVal 1 t))) (Equiv.refl _) eB
            rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
            exact congrArg condEntropy ((InfoTheory.Bridge.map_comp_eq _ _ _).trans rfl)
          rw [h1]; linarith [hmi1_aux]
        · change mutualInfo (C1.joint.map (fun t => (C1.stageVal 2 t, t.2.2 0))) ≤ c1 2
          have hc12 : c1 2 = d_q * Jfunc zStar + condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))) := by simp [c1]
          rw [hc12]
          have h1 : condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, t.1))) ≤
              sourceHYGivenX d_P 0 + condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))) := by
            have ha : condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, t.1))) ≤
                condEntropy ((coupleAux d_P Q_A).map (fun t => ((t.2.2 0, t.2.1), t.1))) := by
              unfold condEntropy
              have hsnd : ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, t.1))).snd =
                  ((coupleAux d_P Q_A).map (fun t => ((t.2.2 0, t.2.1), t.1))).snd := by
                rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
              have hnn := condEntropy_nonneg ((coupleAux d_P Q_A).map (fun t => (t.2.1, (t.2.2 0, t.1))))
              unfold condEntropy at hnn
              have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective
                ((coupleAux d_P Q_A).map (fun t => ((t.2.2 0, t.2.1), t.1)))
                (f := fun p => (p.1.2, (p.1.1, p.2)))
                (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.mk.inj h).1) (Prod.mk.inj (Prod.mk.inj h).2).2)
              rw [InfoTheory.Bridge.map_comp_eq] at hs1
              change shannonEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.1, (t.2.2 0, t.1)))) = _ at hs1
              have hs2 : ((coupleAux d_P Q_A).map (fun t => (t.2.1, (t.2.2 0, t.1)))).snd =
                  (coupleAux d_P Q_A).map (fun t => (t.2.2 0, t.1)) := by
                rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
              rw [hsnd, ← hs1]; rw [hs2] at hnn; linarith
            have hb : condEntropy ((coupleAux d_P Q_A).map (fun t => ((t.2.2 0, t.2.1), t.1))) =
                condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))) +
                condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, (t.2.1, t.1)))) := by
              unfold condEntropy
              have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective
                ((coupleAux d_P Q_A).map (fun t => ((t.2.2 0, t.2.1), t.1)))
                (f := fun p => (p.1.1, (p.1.2, p.2)))
                (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) (Prod.mk.inj (Prod.mk.inj h).2).2)
              rw [InfoTheory.Bridge.map_comp_eq] at hs1
              change shannonEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, (t.2.1, t.1)))) = _ at hs1
              have hs2 : ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, (t.2.1, t.1)))).snd = (coupleAux d_P Q_A).map (fun t => (t.2.1, t.1)) := by
                rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]; rfl
              have hs3 : ((coupleAux d_P Q_A).map (fun t => ((t.2.2 0, t.2.1), t.1))).snd = ((coupleAux d_P Q_A).map (fun t => (t.2.1, t.1))).snd := by
                rw [snd_eq_map, snd_eq_map, InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq]; rfl
              rw [← hs1, hs2, hs3]; ring
            have hc : condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, (t.2.1, t.1)))) ≤ sourceHYGivenX d_P 0 := by
              have := condEntropy_le_condEntropy_map_snd_local ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, (t.2.1, t.1)))) Prod.fst
              rw [InfoTheory.Bridge.map_comp_eq] at this
              change condEntropy _ ≤ condEntropy ((coupleAux d_P Q_A).map (fun t => (t.2.2 0, t.2.1))) at this
              have hm : (coupleAux d_P Q_A).map (fun t => (t.2.2 0, t.2.1)) = d_P.map (fun t => (t.2 0, t.1)) := by
                have hc := congrArg (ProbDist.map (fun xy : (Bool × Bool) × (∀ j : Fin 3, d_Y j) => (xy.2 0, xy.1))) (coupleAux_marg d_P Q_A)
                rw [InfoTheory.Bridge.map_comp_eq] at hc; exact hc
              rw [hm] at this; exact this
            linarith
          have hH2 : condEntropy (C1.joint.map (fun t => (t.2.2 0, C1.stageVal 2 t))) = sourceHYGivenX d_P 0 := by
            let eX : C1.stageType 2 ≃ Bool × Bool := Equiv.cast (by unfold NestedChain.stageType; simp)
            have h := condEntropy_map_prodCongr (C1.joint.map (fun t => (t.2.2 0, C1.stageVal 2 t))) (Equiv.refl _) eX
            rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
            have hm : C1.joint.map ((fun p => ((Equiv.refl (d_Y 0)) p.1, eX p.2)) ∘ fun t => (t.2.2 0, C1.stageVal 2 t)) = d_P.map (fun t => (t.2 0, t.1)) := by
              have hc := congrArg (ProbDist.map (fun xy : (Bool × Bool) × (∀ j : Fin 3, d_Y j) => (xy.2 0, xy.1))) C1.margXY
              rw [InfoTheory.Bridge.map_comp_eq] at hc; exact hc
            rw [hm]; rfl
          have hI0_2 : mutualInfo (C1.joint.map (fun t => (C1.stageVal 2 t, t.2.2 0))) =
              sourceHY d_P 0 - condEntropy (C1.joint.map (fun t => (t.2.2 0, C1.stageVal 2 t))) := hI0
          rw [hI0_2, hH2]; linarith [hmi1_aux]
      linarith
    have hY1_le : C1.tuple c1 2 ≤ 1 := by
      have ht2 : C1.tuple c1 2 = Finset.univ.inf' Finset.univ_nonempty
          (fun s : Fin 3 => condEntropy (C1.joint.map (fun t => (t.2.2 1, C1.stageVal s t))) + c1 s) := rfl
      rw [← d_HY1_eq, ht2]
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ (0 : Fin 3))) (le_of_eq ?_)
      let eU : C1.stageType 0 ≃ Unit := Equiv.cast (by unfold NestedChain.stageType; simp)
      have h := condEntropy_map_prodCongr (C1.joint.map (fun t => (t.2.2 1, C1.stageVal 0 t))) (Equiv.refl _) eU
      rw [InfoTheory.Bridge.map_comp_eq, condEntropy_unit, fst_eq_map, InfoTheory.Bridge.map_comp_eq] at h
      have hm : C1.joint.map (fun t => t.2.2 1) = d_P.map (fun t => t.2 1) := by
        have hc := congrArg (ProbDist.map (fun xy : (Bool × Bool) × (∀ j : Fin 3, d_Y j) => xy.2 1)) C1.margXY
        rw [InfoTheory.Bridge.map_comp_eq] at hc; exact hc
      rw [← h]
      change shannonEntropy (C1.joint.map (fun t => t.2.2 1)) + c1 0 = sourceHY d_P 1
      rw [hm]; simp [c1, sourceHY]
    have hY2_le : C1.tuple c1 3 ≤ 1 - d := by
      have ht3 : C1.tuple c1 3 = Finset.univ.inf' Finset.univ_nonempty
          (fun s : Fin 3 => condEntropy (C1.joint.map (fun t => (t.2.2 2, C1.stageVal s t))) + c1 s) := rfl
      rw [ht3]
      refine le_trans (Finset.inf'_le _ (Finset.mem_univ (1 : Fin 3))) (le_of_eq ?_)
      let eB : C1.stageType 1 ≃ Bool := Equiv.cast (by dsimp only [C1]; unfold NestedChain.stageType nestedChainOfChannel; simp)
      have h := condEntropy_map_prodCongr (C1.joint.map (fun t => (t.2.2 2, C1.stageVal 1 t))) (Equiv.refl _) eB
      rw [InfoTheory.Bridge.map_comp_eq] at h; rw [← h]
      have hm : C1.joint.map ((fun ab => ((Equiv.refl (d_Y 2)) ab.1, eB ab.2)) ∘ fun t => (t.2.2 2, C1.stageVal 1 t)) =
          (coupleAux d_P Q_A).map (fun t => (t.2.2 2, t.1)) := by
        refine (InfoTheory.Bridge.map_comp_eq _ _ _).trans ?_; rfl
      rw [hm]
      have hI := hIA_eq.2
      rw [mutualInfo_comm', mutualInfo_eq_shannon_sub_cond'] at hI
      have hsw : ((coupleAux d_P Q_A).map (fun t => (t.1, t.2.2 2))).map Prod.swap = (coupleAux d_P Q_A).map (fun t => (t.2.2 2, t.1)) := by
        rw [InfoTheory.Bridge.map_comp_eq]; rfl
      have hfst : ((coupleAux d_P Q_A).map (fun t => (t.2.2 2, t.1))).fst = d_P.map (fun t => t.2 2) := by
        rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
        have hc := congrArg (ProbDist.map (fun xy : (Bool × Bool) × (∀ j : Fin 3, d_Y j) => xy.2 2)) (coupleAux_marg d_P Q_A)
        rw [InfoTheory.Bridge.map_comp_eq] at hc; exact hc
      rw [hsw, hfst] at hI; change sourceHY d_P 2 - _ = _ at hI; rw [d_HY2_eq] at hI
      simp [c1, d]; linarith
    unfold dot d_w; rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
    dsimp only [d_c]; linarith
  have hmem1 : C1.tuple c1 ∈ Rm d_P 1 := ⟨C1, c1, hfeas1, rfl⟩
  exact ⟨C1.tuple c1, hmem1, le_antisymm (d_Rm_le hmax_d _ (Set.mem_iUnion.mpr ⟨1, hmem1⟩)) hC1_ge⟩

private lemma d_RparStoch_att {zStar : ℝ} (hzStar : zStar ∈ Set.Ioo (0 : ℝ) 1)
    (hmax_d : ∀ z ∈ Set.Icc (0 : ℝ) 1, z ≠ zStar → Jfunc ((1 / 2) * z) - d_q * Jfunc z < Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar) :
    ∃ v ∈ RparStoch d_P, dot d_w v = d_c + 2 * (Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar) := by
  classical
  let d := Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar
  let Q_A : Channel (Bool × Bool) Bool := fun ab => bscChannel zStar hzStar.1.le hzStar.2.le ab.1
  have hIA_eq := d_QA_mi hzStar
  let Q_AB : Channel (Bool × Bool) (Fin 2 → Bool) := fun ab =>
    ((bscChannel zStar hzStar.1.le hzStar.2.le ab.1).prod (bscChannel zStar hzStar.1.le hzStar.2.le ab.2)).map
      (fun uv l => if l = 0 then uv.1 else uv.2)
  let R_AB : Fin 2 → ℝ := fun _ => 1 - d_q * Jfunc zStar
  have hR_nn : ∀ l : Fin 2, 0 ≤ R_AB l := fun _ => by
    dsimp only [R_AB]
    have hJ_le1 : Jfunc zStar ≤ 1 := by
      have hJ1 : Jfunc 1 = 1 := by unfold Jfunc binaryEntropy negPLogP log2; norm_num
      rw [← hJ1]; exact d_Jfunc_monotone ⟨hzStar.1.le, hzStar.2.le⟩ ⟨zero_le_one, le_rfl⟩ hzStar.2.le
    dsimp only [d_q]; nlinarith
  let vPar := parallelTuple d_P Q_AB R_AB
  have hvPar_mem : vPar ∈ RparStoch d_P := ⟨2, by norm_num, fun _ => Bool, inferInstance, Q_AB, R_AB, hR_nn, rfl⟩
  let J_AB := coupleAux d_P Q_AB
  let J1_er : ProbDist (Bool × Option Bool) :=
    { pmf := fun p => ∑ a : Bool, (1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf p.2 *
        (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf p.1
      nonneg := fun _ => Finset.sum_nonneg fun a _ =>
        mul_nonneg (mul_nonneg (by norm_num) ((erasureChannel _ _ _ _).nonneg _)) ((bscChannel _ _ _ _).nonneg _)
      sum_one := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ u : Bool, ∑ eb : Option Bool, ∑ a : Bool, (1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf eb *
            (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u =
            ∑ a : Bool, (1 / 2 : ℝ) * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u := fun u => by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum, (erasureChannel _ _ _ _).sum_one, mul_one]
        simp_rw [h1]; rw [Finset.sum_comm]
        have h2 : ∀ a : Bool, ∑ u : Bool, (1 / 2 : ℝ) * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u = 1 / 2 := fun a => by
          rw [← Finset.mul_sum, (bscChannel _ _ _ _).sum_one, mul_one]
        simp_rw [h2, Fintype.sum_bool]; norm_num }
  have hH_J1_er : condEntropy J1_er = 1 - d_q * Jfunc zStar := by
    have hfst : J1_er.fst = ProbDist.uniform (α := Bool) := by
      apply ProbDist.ext_pmf; funext u; dsimp only [ProbDist.fst, ProbDist.map, J1_er]
      rw [Finset.sum_comm]
      have hsum : ∀ a : Bool, ∑ eb : Option Bool, (1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf eb *
          (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u =
          (1 / 2 : ℝ) * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u := fun a => by
        rw [← Finset.sum_mul, ← Finset.mul_sum, (erasureChannel _ _ _ _).sum_one, mul_one]
      simp_rw [hsum, Fintype.sum_bool, bscChannel, ProbDist.uniform]; cases u <;> simp [bscProbChannel] <;> ring
    have hmi : mutualInfo J1_er = d_q * Jfunc zStar := by
      have h1 := binary_erasure_mutualInfo (q := d_q) (by norm_num) (by norm_num) (bscChannel zStar hzStar.1.le hzStar.2.le)
      let J3 : ProbDist (Bool × Bool × Option Bool) :=
        { pmf := fun t => (jointOfChannel (ProbDist.uniform (α := Bool)) (erasureChannel d_q (by norm_num) (by norm_num))).pmf (t.2.1, t.2.2) *
            (bscChannel zStar hzStar.1.le hzStar.2.le t.2.1).pmf t.1
          nonneg := fun t => mul_nonneg ((jointOfChannel _ _).nonneg _) ((bscChannel _ _ _ _).nonneg _)
          sum_one := by
            rw [Fintype.sum_prod_type, Finset.sum_comm]
            simp_rw [← Finset.mul_sum, (bscChannel _ _ _ _).sum_one, mul_one]; exact (jointOfChannel _ _).sum_one }
      have hm1 : J1_er = J3.map (fun t => (t.1, t.2.2)) := by
        apply ProbDist.ext_pmf; funext ⟨u, ea⟩; dsimp only [ProbDist.map, J1_er, J3, jointOfChannel]
        symm; rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
        · rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_eq_single ea]
          · simp [ProbDist.uniform]
          · intro ea' _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have havg : d_avgA Q_A = bscChannel zStar hzStar.1.le hzStar.2.le := by
        funext a; apply ProbDist.ext_pmf; funext u; dsimp only [d_avgA, Q_A]; ring
      have hJ3_eq : J3 = (coupleAux d_P Q_A).map (fun t => (t.1, t.2.1.1, (t.2.2 0).1)) := by
        rw [d_coupleAux_Y01, havg]
      have hm2 : mutualInfo (J3.map (fun t => (t.1, t.2.1))) = Jfunc zStar := by
        rw [hJ3_eq, InfoTheory.Bridge.map_comp_eq]; exact hIA_eq.1
      rw [hm1]; exact h1.trans (by rw [hm2])
    rw [mutualInfo_eq_shannon_sub_cond', hfst, d_H_bool] at hmi
    linarith
  have hV_Y0_prod : J_AB.map (fun t => (t.1, (t.2.2 0 : Option Bool × Option Bool))) =
      (J1_er.prod J1_er).map (fun p => ((fun l : Fin 2 => if l = 0 then p.1.1 else p.2.1), (p.1.2, p.2.2))) := by
    apply ProbDist.ext_pmf; funext ⟨v, ⟨ea, eb⟩⟩
    dsimp only [ProbDist.map, ProbDist.prod, J_AB, coupleAux, d_P, jointOfChannel, Q_AB, J1_er]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single v]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hLHS : ∑ a : Bool, ∑ b : Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
          (if (v, (ys 0 : Option Bool × Option Bool)) = (v, (ea, eb)) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) *
            (d_W (a, b)).pmf ys *
            (((bscChannel zStar hzStar.1.le hzStar.2.le a).prod (bscChannel zStar hzStar.1.le hzStar.2.le b)).map
              (fun uv (l : Fin 2) => if l = 0 then uv.1 else uv.2)).pmf v else 0) =
          (∑ a : Bool, (1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf (v 0)) *
          (∑ b : Bool, (1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) b).pmf eb * (bscChannel zStar hzStar.1.le hzStar.2.le b).pmf (v 1)) := by
        have hinner : ∀ a b : Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
            (if (v, (ys 0 : Option Bool × Option Bool)) = (v, (ea, eb)) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) *
              (d_W (a, b)).pmf ys *
              (((bscChannel zStar hzStar.1.le hzStar.2.le a).prod (bscChannel zStar hzStar.1.le hzStar.2.le b)).map
                (fun uv (l : Fin 2) => if l = 0 then uv.1 else uv.2)).pmf v else 0) =
            ((1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf (v 0)) *
            ((1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) b).pmf eb * (bscChannel zStar hzStar.1.le hzStar.2.le b).pmf (v 1)) := fun a b => by
          have hpmf := congrArg (fun d => d.pmf (ea, eb)) (d_W_map_0 (a, b))
          dsimp only [ProbDist.map] at hpmf
          have hq : (((bscChannel zStar hzStar.1.le hzStar.2.le a).prod (bscChannel zStar hzStar.1.le hzStar.2.le b)).map
              (fun uv (l : Fin 2) => if l = 0 then uv.1 else uv.2)).pmf v =
              (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf (v 0) * (bscChannel zStar hzStar.1.le hzStar.2.le b).pmf (v 1) := by
            dsimp only [ProbDist.map, ProbDist.prod]
            rw [Finset.sum_eq_single (v 0, v 1)]
            · rw [if_pos]; funext l; fin_cases l <;> rfl
            · intro uv _ hne; rw [if_neg]; intro heq
              exact hne (Prod.ext (by simpa using congrFun heq 0) (by simpa using congrFun heq 1))
            · intro h; exact absurd (Finset.mem_univ _) h
          have hrew : ∑ ys : ∀ j : Fin 3, d_Y j,
              (if (v, (ys 0 : Option Bool × Option Bool)) = (v, (ea, eb)) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys *
                (((bscChannel zStar hzStar.1.le hzStar.2.le a).prod (bscChannel zStar hzStar.1.le hzStar.2.le b)).map
                  (fun uv (l : Fin 2) => if l = 0 then uv.1 else uv.2)).pmf v else 0) =
              ((ProbDist.uniform (α := Bool × Bool)).pmf (a, b) *
                (((bscChannel zStar hzStar.1.le hzStar.2.le a).prod (bscChannel zStar hzStar.1.le hzStar.2.le b)).map
                  (fun uv (l : Fin 2) => if l = 0 then uv.1 else uv.2)).pmf v) *
                ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 0 : Option Bool × Option Bool) = (ea, eb) then (d_W (a, b)).pmf ys else 0) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
            by_cases h2 : (ys 0 : Option Bool × Option Bool) = (ea, eb)
            · rw [if_pos (show (v, (ys 0 : Option Bool × Option Bool)) = (v, (ea, eb)) by rw [h2]; rfl), if_pos h2]; ring
            · rw [if_neg (show (v, (ys 0 : Option Bool × Option Bool)) ≠ (v, (ea, eb)) from fun h => h2 (Prod.mk.inj h).2), if_neg h2, mul_zero]
          rw [hrew, d_W_sum_0 (a, b) (ea, eb), hq]; dsimp only [ProbDist.uniform, ProbDist.prod]; norm_num [Fintype.card_prod, Fintype.card_bool]; ring
        trans (∑ a : Bool, ∑ b : Bool,
          ((1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf (v 0)) *
          ((1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) b).pmf eb * (bscChannel zStar hzStar.1.le hzStar.2.le b).pmf (v 1)))
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hinner a b
        · simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      trans ((∑ a : Bool, (1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) a).pmf ea * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf (v 0)) *
          (∑ b : Bool, (1 / 2 : ℝ) * (erasureChannel d_q (by norm_num) (by norm_num) b).pmf eb * (bscChannel zStar hzStar.1.le hzStar.2.le b).pmf (v 1)))
      · exact hLHS
      · symm; rw [Finset.sum_eq_single ((v 0, ea), (v 1, eb))]
        · rw [if_pos]; refine Prod.ext ?_ rfl; funext l; fin_cases l <;> rfl
        · intro p _ hne; rw [if_neg]; intro heq
          have hv0 : p.1.1 = v 0 := by simpa using congrFun (Prod.mk.inj heq).1 0
          have hv1 : p.2.1 = v 1 := by simpa using congrFun (Prod.mk.inj heq).1 1
          have hea : p.1.2 = ea := (Prod.mk.inj (Prod.mk.inj heq).2).1
          have heb : p.2.2 = eb := (Prod.mk.inj (Prod.mk.inj heq).2).2
          exact hne (Prod.ext (Prod.ext hv0 hea) (Prod.ext hv1 heb))
        · intro h; exact absurd (Finset.mem_univ _) h
    · intro v' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj h).1)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hphi0_ge : 2 * (1 - d_q * Jfunc zStar) ≤ parallelPhi (J_AB.map (fun t => (t.1, t.2.2 0))) R_AB := by
    unfold parallelPhi; rw [Finset.le_inf'_iff]; intro S _
    have hH_S : (S.card : ℝ) * (1 - d_q * Jfunc zStar) ≤
        condEntropy ((J_AB.map (fun t => (t.1, t.2.2 0))).map (fun t => ((fun l : S => t.1 l.1), t.2))) := by
      have hcast := condEntropy_congr_snd_type (show d_Y 0 = (Option Bool × Option Bool) from rfl)
        ((J_AB.map (fun t => (t.1, t.2.2 0))).map (fun t => ((fun l : S => t.1 l.1), t.2)))
        ((J_AB.map (fun t => (t.1, (t.2.2 0 : Option Bool × Option Bool)))).map (fun t => ((fun l : S => t.1 l.1), t.2)))
        (fun _ _ => by dsimp only [ProbDist.map]; rfl)
      rw [hcast, hV_Y0_prod, InfoTheory.Bridge.map_comp_eq]
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · have hS : S = Finset.univ := by ext l; fin_cases l <;> simp [h0, h1]
        subst hS
        let eV : (∀ l : (Finset.univ : Finset (Fin 2)), Bool) ≃ Bool × Bool :=
          { toFun := fun f => (f ⟨0, Finset.mem_univ 0⟩, f ⟨1, Finset.mem_univ 1⟩)
            invFun := fun p l => if l.1 = 0 then p.1 else p.2
            left_inv := fun f => by funext ⟨l, hl⟩; fin_cases l <;> rfl
            right_inv := fun ⟨_, _⟩ => rfl }
        have hc := condEntropy_map_prodCongr
          ((J1_er.prod J1_er).map ((fun t => ((fun l : (Finset.univ : Finset (Fin 2)) => t.1 l.1), t.2)) ∘
            fun p => ((fun l : Fin 2 => if l = 0 then p.1.1 else p.2.1), (p.1.2, p.2.2)))) eV (Equiv.refl _)
        rw [InfoTheory.Bridge.map_comp_eq] at hc; rw [← hc]
        have hm : (J1_er.prod J1_er).map ((fun p => (eV p.1, p.2)) ∘ (fun t => ((fun l : (Finset.univ : Finset (Fin 2)) => t.1 l.1), t.2)) ∘
            fun p => ((fun l : Fin 2 => if l = 0 then p.1.1 else p.2.1), (p.1.2, p.2.2))) =
            (J1_er.prod J1_er).map (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) := rfl
        refine le_trans ?_ (le_of_eq (congrArg condEntropy hm).symm); unfold condEntropy
        have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective (J1_er.prod J1_er)
          (f := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
          (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).1 (Prod.mk.inj (Prod.mk.inj h).2).1)
            (Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj (Prod.mk.inj h).2).2))
        have hs2 : ((J1_er.prod J1_er).map (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))).snd = J1_er.snd.prod J1_er.snd := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq, snd_eq_map]; exact (probDist_map_prod J1_er J1_er Prod.snd Prod.snd).symm
        rw [hs1, hs2, InfoTheory.Bridge.shannonEntropy_prod, InfoTheory.Bridge.shannonEntropy_prod]
        have hcard : ((Finset.univ : Finset (Fin 2)).card : ℝ) = 2 := by simp
        rw [hcard]; unfold condEntropy at hH_J1_er; linarith
      · have hS : S = {0} := by ext l; fin_cases l <;> simp [h0, h1]
        subst hS
        let eV : (∀ l : ({0} : Finset (Fin 2)), Bool) ≃ Bool :=
          { toFun := fun f => f ⟨0, Finset.mem_singleton_self 0⟩
            invFun := fun b _ => b
            left_inv := fun f => by funext ⟨l, hl⟩; simp at hl; subst hl; rfl
            right_inv := fun _ => rfl }
        have hc := condEntropy_map_prodCongr
          ((J1_er.prod J1_er).map ((fun t => ((fun l : ({0} : Finset (Fin 2)) => t.1 l.1), t.2)) ∘
            fun p => ((fun l : Fin 2 => if l = 0 then p.1.1 else p.2.1), (p.1.2, p.2.2)))) eV (Equiv.refl _)
        rw [InfoTheory.Bridge.map_comp_eq] at hc; rw [← hc]
        have hm : (J1_er.prod J1_er).map ((fun p => (eV p.1, p.2)) ∘ (fun t => ((fun l : ({0} : Finset (Fin 2)) => t.1 l.1), t.2)) ∘
            fun p => ((fun l : Fin 2 => if l = 0 then p.1.1 else p.2.1), (p.1.2, p.2.2))) =
            (J1_er.prod J1_er.snd).map (fun p => (p.1.1, (p.1.2, p.2))) := by
          have hid : J1_er = J1_er.map id := by
            apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.map]; rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h1 : J1_er.prod J1_er.snd = (J1_er.prod J1_er).map (fun p => (p.1, p.2.2)) := by
            calc J1_er.prod J1_er.snd = (J1_er.map id).prod (J1_er.map Prod.snd) := by rw [← hid, ← snd_eq_map]
              _ = (J1_er.prod J1_er).map (fun p => (id p.1, Prod.snd p.2)) := probDist_map_prod J1_er J1_er id Prod.snd
          rw [h1, InfoTheory.Bridge.map_comp_eq]; rfl
        refine le_trans ?_ (le_of_eq (congrArg condEntropy hm).symm); unfold condEntropy
        have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective (J1_er.prod J1_er.snd)
          (f := fun p => (p.1.1, (p.1.2, p.2)))
          (fun a b h => Prod.ext (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).1) (Prod.mk.inj (Prod.mk.inj h).2).2)
        have hs2 : ((J1_er.prod J1_er.snd).map (fun p => (p.1.1, (p.1.2, p.2)))).snd = J1_er.snd.prod J1_er.snd := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
          have hid : J1_er.snd = J1_er.snd.map id := by
            apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.map]; rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          calc (J1_er.prod J1_er.snd).map (Prod.snd ∘ fun p => (p.1.1, (p.1.2, p.2)))
              = (J1_er.map Prod.snd).prod (J1_er.snd.map id) := (probDist_map_prod J1_er J1_er.snd Prod.snd id).symm
            _ = J1_er.snd.prod J1_er.snd := by rw [← snd_eq_map, ← hid]
        rw [hs1, hs2, InfoTheory.Bridge.shannonEntropy_prod, InfoTheory.Bridge.shannonEntropy_prod]
        simp only [Finset.card_singleton, Nat.cast_one, one_mul]; unfold condEntropy at hH_J1_er; linarith
      · have hS : S = {1} := by ext l; fin_cases l <;> simp [h0, h1]
        subst hS
        let eV : (∀ l : ({1} : Finset (Fin 2)), Bool) ≃ Bool :=
          { toFun := fun f => f ⟨1, Finset.mem_singleton_self 1⟩
            invFun := fun b _ => b
            left_inv := fun f => by funext ⟨l, hl⟩; simp at hl; subst hl; rfl
            right_inv := fun _ => rfl }
        have hc := condEntropy_map_prodCongr
          ((J1_er.prod J1_er).map ((fun t => ((fun l : ({1} : Finset (Fin 2)) => t.1 l.1), t.2)) ∘
            fun p => ((fun l : Fin 2 => if l = 0 then p.1.1 else p.2.1), (p.1.2, p.2.2)))) eV (Equiv.refl _)
        rw [InfoTheory.Bridge.map_comp_eq] at hc; rw [← hc]
        have hm : (J1_er.prod J1_er).map ((fun p => (eV p.1, p.2)) ∘ (fun t => ((fun l : ({1} : Finset (Fin 2)) => t.1 l.1), t.2)) ∘
            fun p => ((fun l : Fin 2 => if l = 0 then p.1.1 else p.2.1), (p.1.2, p.2.2))) =
            (J1_er.snd.prod J1_er).map (fun p => (p.2.1, (p.1, p.2.2))) := by
          have hid : J1_er = J1_er.map id := by
            apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.map]; rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          have h1 : J1_er.snd.prod J1_er = (J1_er.prod J1_er).map (fun p => (p.1.2, p.2)) := by
            calc J1_er.snd.prod J1_er = (J1_er.map Prod.snd).prod (J1_er.map id) := by rw [← hid, ← snd_eq_map]
              _ = (J1_er.prod J1_er).map (fun p => (Prod.snd p.1, id p.2)) := probDist_map_prod J1_er J1_er Prod.snd id
          rw [h1, InfoTheory.Bridge.map_comp_eq]; rfl
        refine le_trans ?_ (le_of_eq (congrArg condEntropy hm).symm); unfold condEntropy
        have hs1 := InfoTheory.Bridge.shannonEntropy_map_injective (J1_er.snd.prod J1_er)
          (f := fun p => (p.2.1, (p.1, p.2.2)))
          (fun a b h => Prod.ext (Prod.mk.inj (Prod.mk.inj h).2).1 (Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2))
        have hs2 : ((J1_er.snd.prod J1_er).map (fun p => (p.2.1, (p.1, p.2.2)))).snd = J1_er.snd.prod J1_er.snd := by
          rw [snd_eq_map, InfoTheory.Bridge.map_comp_eq]
          have hid : J1_er.snd = J1_er.snd.map id := by
            apply ProbDist.ext_pmf; funext x; dsimp only [ProbDist.map]; rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          calc (J1_er.snd.prod J1_er).map (Prod.snd ∘ fun p => (p.2.1, (p.1, p.2.2)))
              = (J1_er.snd.map id).prod (J1_er.map Prod.snd) := (probDist_map_prod J1_er.snd J1_er id Prod.snd).symm
            _ = J1_er.snd.prod J1_er.snd := by rw [← snd_eq_map, ← hid]
        rw [hs1, hs2, InfoTheory.Bridge.shannonEntropy_prod, InfoTheory.Bridge.shannonEntropy_prod]
        simp only [Finset.card_singleton, Nat.cast_one, one_mul]; unfold condEntropy at hH_J1_er; linarith
      · have hS : S = ∅ := by ext l; fin_cases l <;> simp [h0, h1]
        subst hS; simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
        exact condEntropy_nonneg _
    have hsumR : ∑ l ∈ Sᶜ, R_AB l = (2 - (S.card : ℝ)) * (1 - d_q * Jfunc zStar) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hc : (Sᶜ.card : ℝ) = 2 - (S.card : ℝ) := by
        have := Finset.card_compl S; simp at this; rw [this, Nat.cast_sub (le_trans (Finset.card_le_univ S) (by simp))]; norm_num
      rw [hc]
    linarith
  have hce_QA : condEntropy ((coupleAux d_P Q_A).map (fun t => (t.1, (t.2.2 2 : Bool)))) = 1 - Jfunc ((1 / 2) * zStar) := by
    have hI := hIA_eq.2
    have hcast := mutualInfo_congr_snd_type (show d_Y 2 = Bool from rfl)
      ((coupleAux d_P Q_A).map (fun t => (t.1, t.2.2 2))) ((coupleAux d_P Q_A).map (fun t => (t.1, (t.2.2 2 : Bool))))
      (fun u y => by dsimp only [ProbDist.map]; rfl)
    rw [hcast, mutualInfo_eq_shannon_sub_cond'] at hI
    have hfst : ((coupleAux d_P Q_A).map (fun t => (t.1, (t.2.2 2 : Bool)))).fst = ProbDist.uniform (α := Bool) := by
      rw [fst_eq_map, InfoTheory.Bridge.map_comp_eq]
      apply ProbDist.ext_pmf; funext u; dsimp only [ProbDist.map, coupleAux, d_P, jointOfChannel, Q_A]
      rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        trans (∑ a : Bool, ∑ b : Bool, (1 / 4 : ℝ) * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u)
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          refine (Finset.sum_congr rfl fun ys _ => if_pos rfl).trans ?_
          dsimp only; rw [← Finset.sum_mul, ← Finset.mul_sum, ProbDist.sum_one]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]
        · rw [Fintype.sum_bool, Fintype.sum_bool]; cases u <;> simp [bscChannel, bscProbChannel, ProbDist.uniform] <;> ring
      · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hfst, d_H_bool] at hI; linarith
  have hQA_pmf : ∀ u y : Bool, ((coupleAux d_P Q_A).map (fun t => (t.1, (t.2.2 2 : Bool)))).pmf (u, y) =
      ∑ a : Bool, (1 / 2 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) a).pmf y * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u := by
    intro u y; dsimp only [ProbDist.map, coupleAux, d_P, jointOfChannel, Q_A]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single u]
    · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hterm : ∀ b : Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
          (if (u, (ys 2 : Bool)) = (u, y) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u else 0) =
          (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) a).pmf y * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u := fun b => by
        have hp1 := congrArg (fun d => d.pmf y) (d_W_map_2 (a, b))
        dsimp only [ProbDist.map] at hp1
        have hrew : ∑ ys : ∀ j : Fin 3, d_Y j,
            (if (u, (ys 2 : Bool)) = (u, y) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u else 0) =
            ((ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u) *
              ∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 2 : Bool) = y then (d_W (a, b)).pmf ys else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ys _ => ?_
          by_cases h2 : (ys 2 : Bool) = y
          · rw [if_pos (show (u, (ys 2 : Bool)) = (u, y) by rw [h2]; rfl), if_pos h2]; ring
          · rw [if_neg (show (u, (ys 2 : Bool)) ≠ (u, y) from fun h => h2 (Prod.mk.inj h).2), if_neg h2, mul_zero]
        rw [hrew, d_W_sum_2 (a, b) y]; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool]; ring
      trans (∑ b : Bool, (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) a).pmf y * (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u)
      · exact Finset.sum_congr rfl fun b _ => hterm b
      · rw [Fintype.sum_bool]; ring
    · intro u' _ hne; exact Finset.sum_eq_zero fun _ _ => if_neg (fun h => hne (Prod.mk.inj h).1)
    · intro h; exact absurd (Finset.mem_univ _) h
  have hphi1_le : parallelPhi (J_AB.map (fun t => (t.1, t.2.2 1))) R_AB ≤
      (1 - Jfunc ((1 / 2) * zStar)) + (1 - d_q * Jfunc zStar) := by
    unfold parallelPhi
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ ({1} : Finset (Fin 2)))) (le_of_eq ?_)
    have hR : ∑ l ∈ ({1} : Finset (Fin 2))ᶜ, R_AB l = 1 - d_q * Jfunc zStar := by
      have hcomp : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
      rw [hcomp, Finset.sum_singleton]
    rw [hR]; refine congrArg (· + (1 - d_q * Jfunc zStar)) ?_
    let eV : (∀ l : ({1} : Finset (Fin 2)), Bool) ≃ Bool :=
      { toFun := fun f => f ⟨1, Finset.mem_singleton_self 1⟩
        invFun := fun b _ => b
        left_inv := fun f => by funext ⟨l, hl⟩; simp at hl; subst hl; rfl
        right_inv := fun _ => rfl }
    let e1 : d_Y 1 ≃ Bool := Equiv.cast rfl
    have hc := condEntropy_map_prodCongr
      ((J_AB.map (fun t => (t.1, t.2.2 1))).map (fun t => ((fun l : ({1} : Finset (Fin 2)) => t.1 l.1), t.2)))
      eV e1
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hc; rw [← hc]
    have heq_dist : J_AB.map (fun t => (t.1 1, (t.2.2 1 : Bool))) = (coupleAux d_P Q_A).map (fun t => (t.1, (t.2.2 2 : Bool))) := by
      apply ProbDist.ext_pmf; funext ⟨u, y⟩
      rw [hQA_pmf u y]
      dsimp only [ProbDist.map, J_AB, coupleAux, d_P, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      trans ∑ b : Bool, ∑ a : Bool, (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) b).pmf y *
          (bscChannel zStar hzStar.1.le hzStar.2.le b).pmf u
      · refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun a _ => ?_
        have h2 : (Q_AB (a, b)).map (fun v => v 1) = bscChannel zStar hzStar.1.le hzStar.2.le b := by
          dsimp only [Q_AB]; rw [InfoTheory.Bridge.map_comp_eq]
          have : ((fun v : Fin 2 → Bool => v 1) ∘ fun uv : Bool × Bool => fun l : Fin 2 => if l = 0 then uv.1 else uv.2) = Prod.snd := rfl
          rw [this, ← snd_eq_map, probDist_prod_snd_local]
        have hp2 := congrArg (fun d => d.pmf u) h2
        dsimp only [ProbDist.map] at hp2
        have hp2' : (∑ v : Fin 2 → Bool, if v 1 = u then (Q_AB (a, b)).pmf v else 0) = (bscChannel zStar hzStar.1.le hzStar.2.le b).pmf u :=
          (Finset.sum_congr rfl fun v _ => by by_cases h : v 1 = u <;> [exact (if_pos h).trans (if_pos h).symm; exact (if_neg h).trans (if_neg h).symm]).trans hp2
        have hrew : ∑ v : Fin 2 → Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
            (if (v 1, (ys 1 : Bool)) = (u, y) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys *
              (Q_AB (a, b)).pmf v else 0) =
            (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) *
              (∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 1 : Bool) = y then (d_W (a, b)).pmf ys else 0)) *
              (∑ v : Fin 2 → Bool, (if v 1 = u then (Q_AB (a, b)).pmf v else 0)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun ys _ => ?_
          by_cases hv : v 1 = u <;> by_cases hy : (ys 1 : Bool) = y
          · rw [if_pos (show (v 1, (ys 1 : Bool)) = (u, y) by rw [hv, hy]; rfl), if_pos hv, if_pos hy]
          · rw [if_neg (show (v 1, (ys 1 : Bool)) ≠ (u, y) from fun h => hy (Prod.mk.inj h).2), if_neg hy]; ring
          · rw [if_neg (show (v 1, (ys 1 : Bool)) ≠ (u, y) from fun h => hv (Prod.mk.inj h).1), if_neg hv]; ring
          · rw [if_neg (show (v 1, (ys 1 : Bool)) ≠ (u, y) from fun h => hv (Prod.mk.inj h).1), if_neg hv]; ring
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ys _ => ?_).trans
          (by rw [hrew, d_W_sum_1 (a, b) y, hp2']; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool])
        by_cases h : (v 1, (ys 1 : Bool)) = (u, y)
        · exact (if_pos h).trans (if_pos h).symm
        · exact (if_neg h).trans (if_neg h).symm
      · refine Finset.sum_congr rfl fun b _ => ?_; rw [Fintype.sum_bool]; ring
    have hcomp : ((fun p : (∀ _ : ({1} : Finset (Fin 2)), Bool) × d_Y 1 => (eV p.1, e1 p.2)) ∘
        (fun t : (Fin 2 → Bool) × d_Y 1 => ((fun l : ({1} : Finset (Fin 2)) => t.1 l.1), t.2))) ∘
        (fun t : (Fin 2 → Bool) × (Bool × Bool) × (∀ j : Fin 3, d_Y j) => (t.1, t.2.2 1)) =
        (fun t => (t.1 1, (t.2.2 1 : Bool))) := funext fun t => Prod.ext rfl rfl
    rw [hcomp, heq_dist, hce_QA]
  have hphi2_le : parallelPhi (J_AB.map (fun t => (t.1, t.2.2 2))) R_AB ≤
      (1 - Jfunc ((1 / 2) * zStar)) + (1 - d_q * Jfunc zStar) := by
    unfold parallelPhi
    refine le_trans (Finset.inf'_le _ (Finset.mem_univ ({0} : Finset (Fin 2)))) (le_of_eq ?_)
    have hR : ∑ l ∈ ({0} : Finset (Fin 2))ᶜ, R_AB l = 1 - d_q * Jfunc zStar := by
      have hcomp : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
      rw [hcomp, Finset.sum_singleton]
    rw [hR]; refine congrArg (· + (1 - d_q * Jfunc zStar)) ?_
    let eV : (∀ l : ({0} : Finset (Fin 2)), Bool) ≃ Bool :=
      { toFun := fun f => f ⟨0, Finset.mem_singleton_self 0⟩
        invFun := fun b _ => b
        left_inv := fun f => by funext ⟨l, hl⟩; simp at hl; subst hl; rfl
        right_inv := fun _ => rfl }
    let e2 : d_Y 2 ≃ Bool := Equiv.cast rfl
    have hc := condEntropy_map_prodCongr
      ((J_AB.map (fun t => (t.1, t.2.2 2))).map (fun t => ((fun l : ({0} : Finset (Fin 2)) => t.1 l.1), t.2)))
      eV e2
    rw [InfoTheory.Bridge.map_comp_eq, InfoTheory.Bridge.map_comp_eq] at hc; rw [← hc]
    have heq_dist : J_AB.map (fun t => (t.1 0, (t.2.2 2 : Bool))) = (coupleAux d_P Q_A).map (fun t => (t.1, (t.2.2 2 : Bool))) := by
      apply ProbDist.ext_pmf; funext ⟨u, y⟩
      rw [hQA_pmf u y]
      dsimp only [ProbDist.map, J_AB, coupleAux, d_P, jointOfChannel]
      rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [Fintype.sum_prod_type]
      trans ∑ a : Bool, ∑ b : Bool, (1 / 4 : ℝ) * (bscChannel (1 / 2) (by norm_num) (by norm_num) a).pmf y *
          (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u
      · refine Finset.sum_congr rfl fun a _ => ?_
        refine Finset.sum_congr rfl fun b _ => ?_
        have h2 : (Q_AB (a, b)).map (fun v => v 0) = bscChannel zStar hzStar.1.le hzStar.2.le a := by
          dsimp only [Q_AB]; rw [InfoTheory.Bridge.map_comp_eq]
          have : ((fun v : Fin 2 → Bool => v 0) ∘ fun uv : Bool × Bool => fun l : Fin 2 => if l = 0 then uv.1 else uv.2) = Prod.fst := rfl
          rw [this, ← fst_eq_map, probDist_prod_fst_local]
        have hp2 := congrArg (fun d => d.pmf u) h2
        dsimp only [ProbDist.map] at hp2
        have hp2' : (∑ v : Fin 2 → Bool, if v 0 = u then (Q_AB (a, b)).pmf v else 0) = (bscChannel zStar hzStar.1.le hzStar.2.le a).pmf u :=
          (Finset.sum_congr rfl fun v _ => by by_cases h : v 0 = u <;> [exact (if_pos h).trans (if_pos h).symm; exact (if_neg h).trans (if_neg h).symm]).trans hp2
        have hrew : ∑ v : Fin 2 → Bool, ∑ ys : ∀ j : Fin 3, d_Y j,
            (if (v 0, (ys 2 : Bool)) = (u, y) then (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) * (d_W (a, b)).pmf ys *
              (Q_AB (a, b)).pmf v else 0) =
            (ProbDist.uniform (α := Bool × Bool)).pmf (a, b) *
              (∑ ys : ∀ j : Fin 3, d_Y j, (if (ys 2 : Bool) = y then (d_W (a, b)).pmf ys else 0)) *
              (∑ v : Fin 2 → Bool, (if v 0 = u then (Q_AB (a, b)).pmf v else 0)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun ys _ => ?_
          by_cases hv : v 0 = u <;> by_cases hy : (ys 2 : Bool) = y
          · rw [if_pos (show (v 0, (ys 2 : Bool)) = (u, y) by rw [hv, hy]; rfl), if_pos hv, if_pos hy]
          · rw [if_neg (show (v 0, (ys 2 : Bool)) ≠ (u, y) from fun h => hy (Prod.mk.inj h).2), if_neg hy]; ring
          · rw [if_neg (show (v 0, (ys 2 : Bool)) ≠ (u, y) from fun h => hv (Prod.mk.inj h).1), if_neg hv]; ring
          · rw [if_neg (show (v 0, (ys 2 : Bool)) ≠ (u, y) from fun h => hv (Prod.mk.inj h).1), if_neg hv]; ring
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun ys _ => ?_).trans
          (by rw [hrew, d_W_sum_2 (a, b) y, hp2']; dsimp only [ProbDist.uniform]; norm_num [Fintype.card_prod, Fintype.card_bool])
        by_cases h : (v 0, (ys 2 : Bool)) = (u, y)
        · exact (if_pos h).trans (if_pos h).symm
        · exact (if_neg h).trans (if_neg h).symm
      · refine Finset.sum_congr rfl fun a _ => ?_; rw [Fintype.sum_bool]; ring
    have hcomp : ((fun p : (∀ _ : ({0} : Finset (Fin 2)), Bool) × d_Y 2 => (eV p.1, e2 p.2)) ∘
        (fun t : (Fin 2 → Bool) × d_Y 2 => ((fun l : ({0} : Finset (Fin 2)) => t.1 l.1), t.2))) ∘
        (fun t : (Fin 2 → Bool) × (Bool × Bool) × (∀ j : Fin 3, d_Y j) => (t.1, t.2.2 2)) =
        (fun t => (t.1 0, (t.2.2 2 : Bool))) := funext fun t => Prod.ext rfl rfl
    rw [hcomp, heq_dist, hce_QA]
  have hdot_ge : d_c + 2 * d ≤ dot d_w vPar := by
    unfold dot d_w vPar parallelTuple; rw [Fin.sum_univ_four]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, zero_add]
    change d_c + 2 * d ≤
      2 * (sourceHY d_P 0 - parallelPhiConst (J_AB.map fun t => t.1) R_AB + parallelPhi (J_AB.map fun t => (t.1, t.2.2 0)) R_AB) +
      (-1) * (sourceHY d_P 1 - parallelPhiConst (J_AB.map fun t => t.1) R_AB + parallelPhi (J_AB.map fun t => (t.1, t.2.2 1)) R_AB) +
      (-1) * (sourceHY d_P 2 - parallelPhiConst (J_AB.map fun t => t.1) R_AB + parallelPhi (J_AB.map fun t => (t.1, t.2.2 2)) R_AB)
    rw [d_HY1_eq, d_HY2_eq]
    calc d_c + 2 * d
        = 2 * (sourceHY d_P 0 - parallelPhiConst (J_AB.map fun t => t.1) R_AB + 2 * (1 - d_q * Jfunc zStar)) +
          (-1) * (1 - parallelPhiConst (J_AB.map fun t => t.1) R_AB + ((1 - Jfunc ((1 / 2) * zStar)) + (1 - d_q * Jfunc zStar))) +
          (-1) * (1 - parallelPhiConst (J_AB.map fun t => t.1) R_AB + ((1 - Jfunc ((1 / 2) * zStar)) + (1 - d_q * Jfunc zStar))) := by
          dsimp only [d_c, d]; ring
      _ ≤ _ := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hphi0_ge) (by norm_num)
          · exact mul_le_mul_of_nonpos_left (add_le_add le_rfl hphi1_le) (by norm_num)
          · exact mul_le_mul_of_nonpos_left (add_le_add le_rfl hphi2_le) (by norm_num)
  have hdot_le : dot d_w vPar ≤ d_c + 2 * d :=
    le_trans (dot_le_kSourceSupport d_P d_w (RparStoch_clconv_subset_kSourceRegion d_P (subset_closure (subset_convexHull ℝ _ hvPar_mem)))) (d_conv hmax_d)
  exact ⟨vPar, hvPar_mem, le_antisymm hdot_le hdot_ge⟩

private lemma parallelPhi_zero_constant {Z : Type} [Fintype Z]
    (D : ProbDist ((Fin 1 → Unit) × Z)) :
    parallelPhi (d := 1) (V := fun _ => Unit) D (fun _ => 0) = 0 := by
  classical
  unfold parallelPhi
  apply le_antisymm
  · let S : Finset (Fin 1) := ∅
    have h := Finset.inf'_le
      (fun T : Finset (Fin 1) => condEntropy (D.map (fun t => ((fun l : T => t.1 l.1), t.2))) +
        ∑ l ∈ Tᶜ, (0 : ℝ)) (Finset.mem_univ S)
    have hcard : Fintype.card (S → Unit) ≤ 1 := by simp [Fintype.card_pi]
    have hentropy := InfoTheory.Bridge.shannonEntropy_eq_zero_of_card_le_one
      (D.map (fun t => ((fun l : S => t.1 l.1), t.2))).fst hcard
    have hcond := condEntropy_le_shannonEntropy
      (D.map (fun t => ((fun l : S => t.1 l.1), t.2)))
    rw [hentropy] at hcond
    exact h.trans (by simpa using hcond)
  · rw [Finset.le_inf'_iff]
    intro S _
    simpa using condEntropy_nonneg (D.map (fun t => ((fun l : S => t.1 l.1), t.2)))

private lemma d_RparDet_const_attained : ∃ v ∈ RparDet d_P, dot d_w v = d_c := by
  classical
  let V : Fin 1 → Type := fun _ => Unit
  let Q : Channel (Bool × Bool) (∀ j : Fin 1, V j) := detChannel (fun _ _ => ())
  let Z := coupleAux d_P Q
  refine ⟨parallelTuple d_P Q (fun _ => 0), ?_, ?_⟩
  · exact ⟨1, le_rfl, V, fun _ => inferInstance, fun _ => inferInstance,
      fun _ _ => (), fun _ => 0, fun _ => le_rfl, rfl⟩
  have hConst : parallelPhiConst (Z.map fun t => t.1) (fun _ => 0) = 0 := by
    rw [← map_pair_fst Z (fun t => t.1) (fun _ => ())]
    exact (parallelPhi_unit_eq_const _ _).symm.trans (parallelPhi_zero_constant _)
  have hOut (j : Fin 3) :
      parallelPhi (Z.map fun t => (t.1, t.2.2 j)) (fun _ => 0) = 0 :=
    parallelPhi_zero_constant _
  unfold dot d_w
  rw [Fin.sum_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    zero_mul, zero_add]
  change 2 * (sourceHY d_P 0 - parallelPhiConst (Z.map fun t => t.1) (fun _ => 0) +
      parallelPhi (Z.map fun t => (t.1, t.2.2 0)) (fun _ => 0)) +
    (-1) * (sourceHY d_P 1 - parallelPhiConst (Z.map fun t => t.1) (fun _ => 0) +
      parallelPhi (Z.map fun t => (t.1, t.2.2 1)) (fun _ => 0)) +
    (-1) * (sourceHY d_P 2 - parallelPhiConst (Z.map fun t => t.1) (fun _ => 0) +
      parallelPhi (Z.map fun t => (t.1, t.2.2 2)) (fun _ => 0)) = d_c
  rw [hConst, hOut 0, hOut 1, hOut 2, d_HY1_eq, d_HY2_eq, d_c]
  ring

/-- **Theorem 3(d) (`thm:hierarchy`)**: Factor-of-two separation
    `clconv (RparDet(P) ∪ ⋃_m Rm(P)) ⊊ clconv RparStoch(P) ⊆ E(P)`. -/
theorem hierarchy_part_d :
    let q : ℝ := 249 / 1000
    let Y : Fin 3 → Type := Fin3Out (Option Bool × Option Bool) Bool Bool
    let W : Channel (Bool × Bool) (∀ j : Fin 3, Y j) := fun ab =>
      (((erasureChannel q (by norm_num) (by norm_num) ab.1).prod
        (erasureChannel q (by norm_num) (by norm_num) ab.2)).prod
        ((bscChannel (1 / 2) (by norm_num) (by norm_num) ab.2).prod
         (bscChannel (1 / 2) (by norm_num) (by norm_num) ab.1))).map
        (fin3OutEquiv (Option Bool × Option Bool) Bool Bool)
    let P : ProbDist ((Bool × Bool) × (∀ j : Fin 3, Y j)) := jointOfChannel (ProbDist.uniform (α := Bool × Bool)) W
    let w : Fin 4 → ℝ := ![0, 2, -1, -1]
    let c : ℝ := 2 * sourceHY P 0 - 2
    ∃ d : ℝ, IsGreatest ((fun z : ℝ => Jfunc (z / 2) - q * Jfunc z) '' Set.Icc 0 1) d ∧
      0 < d ∧ (115 / 10000000 : ℝ) ≤ 2 * d ∧
      -- (i) s_P(w) = c + 2 d, attained in RparStoch P
      kSourceSupport P w = c + 2 * d ∧
      (∃ v ∈ RparStoch P, dot w v = c + 2 * d) ∧
      -- (ii) sup_{conv ⋃_m R_m} w · v = c + d, attained in R₁(P)
      (∀ v ∈ convexHull ℝ (⋃ m : ℕ, Rm P m), dot w v ≤ c + d) ∧
      (∃ v ∈ Rm P 1, dot w v = c + d) ∧
      -- (iii) sup_{RparDet} w · v ≤ c (and c attained at F = const)
      (∀ v ∈ RparDet P, dot w v ≤ c) ∧
      (∃ v ∈ RparDet P, dot w v = c) ∧
      closure (convexHull ℝ (RparDet P ∪ ⋃ m : ℕ, Rm P m)) ⊂
        closure (convexHull ℝ (RparStoch P)) ∧
      closure (convexHull ℝ (RparStoch P)) ⊆ kSourceRegion P := by
  intro q Y W P w c
  obtain ⟨zStar, hzStar, hd_pos, _, hmax_d⟩ :=
    j_erasure_unique_max (r := 1 / 2) (q := d_q) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let d : ℝ := Jfunc ((1 / 2) * zStar) - d_q * Jfunc zStar
  have h2d_ge : (115 / 10000000 : ℝ) ≤ 2 * d := by
    have hle : Jfunc ((1 / 2) * (1 / 8 : ℝ)) - d_q * Jfunc (1 / 8) ≤ d := by
      by_cases heq : (1 / 8 : ℝ) = zStar
      · rw [heq]
      · exact (hmax_d (1 / 8) (by norm_num) heq).le
    have h1 := hierarchy_part_d_2d_lower
    have h16 : (1 / 2 : ℝ) * (1 / 8) = 1 / 16 := by norm_num
    rw [h16] at hle; linarith
  have hconv := d_conv hmax_d
  have hRm_le := d_Rm_le hmax_d
  have hRparDet_le := d_RparDet_le
  have hR1_att := d_R1_att hzStar hmax_d
  have hRparStoch_att := d_RparStoch_att hzStar hmax_d
  have hsup_eq : kSourceSupport d_P d_w = d_c + 2 * d := by
    obtain ⟨v, hv_st, hv_dot⟩ := hRparStoch_att
    have hv_reg : v ∈ kSourceRegion d_P :=
      RparStoch_clconv_subset_kSourceRegion d_P (subset_closure (subset_convexHull ℝ _ hv_st))
    exact le_antisymm hconv (hv_dot ▸ dot_le_kSourceSupport d_P d_w hv_reg)
  have hcvx : Convex ℝ { v : Fin 4 → ℝ | dot d_w v ≤ d_c + d } := by
    intro u₁ hu₁ u₂ hu₂ a b ha hb hab
    have hu₁' : dot d_w u₁ ≤ d_c + d := hu₁
    have hu₂' : dot d_w u₂ ≤ d_c + d := hu₂
    change dot d_w (a • u₁ + b • u₂) ≤ d_c + d
    have hlin : dot d_w (a • u₁ + b • u₂) = a * dot d_w u₁ + b * dot d_w u₂ := by
      unfold dot; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hlin]
    calc a * dot d_w u₁ + b * dot d_w u₂ ≤ a * (d_c + d) + b * (d_c + d) :=
          add_le_add (mul_le_mul_of_nonneg_left hu₁' ha) (mul_le_mul_of_nonneg_left hu₂' hb)
      _ = d_c + d := by rw [← add_mul, hab, one_mul]
  have hgreatest : IsGreatest ((fun z : ℝ => Jfunc (z / 2) - q * Jfunc z) '' Set.Icc 0 1) d := by
    constructor
    · exact ⟨zStar, ⟨hzStar.1.le, hzStar.2.le⟩, by simp [d, q, d_q, div_eq_mul_inv, mul_comm]⟩
    · rintro _ ⟨z, hz, rfl⟩
      by_cases heq : z = zStar
      · subst z
        simp [d, q, d_q, div_eq_mul_inv, mul_comm]
      · change Jfunc (z / 2) - d_q * Jfunc z ≤ d
        rw [show z / 2 = (1 / 2 : ℝ) * z by ring]
        exact (hmax_d z hz heq).le
  have hclosed : IsClosed {v : Fin 4 → ℝ | dot d_w v ≤ d_c + d} := by
    have hcont : Continuous (dot d_w) := by
      unfold dot
      exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    exact isClosed_le hcont continuous_const
  have hUnionBound : (RparDet d_P ∪ ⋃ m : ℕ, Rm d_P m) ⊆
      {v : Fin 4 → ℝ | dot d_w v ≤ d_c + d} := by
    intro v hv
    rcases hv with hv | hv
    · exact (hRparDet_le v hv).trans (le_add_of_nonneg_right hd_pos.le)
    · exact hRm_le v hv
  have hclosure := closure_minimal (convexHull_min hUnionBound hcvx) hclosed
  have hstrict : closure (convexHull ℝ (RparDet d_P ∪ ⋃ m : ℕ, Rm d_P m)) ⊂
      closure (convexHull ℝ (RparStoch d_P)) := by
    apply (Set.ssubset_iff_of_subset (chain_det_hull_subset_stoch d_P)).mpr
    obtain ⟨v, hv, hval⟩ := hRparStoch_att
    refine ⟨v, subset_closure (subset_convexHull ℝ _ hv), ?_⟩
    intro hv'
    have hle := hclosure hv'
    change dot d_w v ≤ d_c + d at hle
    change dot d_w v = d_c + 2 * d at hval
    change 0 < d at hd_pos
    linarith only [hle, hval, hd_pos]
  exact ⟨d, hgreatest, hd_pos, h2d_ge, hsup_eq, hRparStoch_att,
    fun v hv => convexHull_min (fun x hx => hRm_le x hx) hcvx hv, hR1_att,
    hRparDet_le, d_RparDet_const_attained, hstrict, RparStoch_clconv_subset_kSourceRegion d_P⟩

end InfoTheory.PaperProofs.FourSourceEntropyBinning
