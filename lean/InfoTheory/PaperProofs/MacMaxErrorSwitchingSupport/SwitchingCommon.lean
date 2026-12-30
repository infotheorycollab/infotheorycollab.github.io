import InfoTheory.PaperProofs.MacMaxErrorSwitchingSupport.Basic
import InfoTheory.Bridge.MethodOfTypes
import InfoTheory.Bridge.NetworkIT
import Mathlib.Topology.Compactness.Compact

/-!
# Shared Infrastructure for Switching DM-MACs

Provides reusable building blocks shared by Theorems 1 and 2 (`SolvableNoisy.lean` and
`DetCoset.lean`):

* `switchingRegion c`: `⋃_{Q ∈ P(S)} { (R₁, R₂) ≥ 0 | R₁ ≤ ∑_s Q(s) c(s), R₂ ≤ H(Q) }`.
* `isClosed_switchingRegion` & `convex_switchingRegion`: closedness and convexity of `switchingRegion c`.
* `macOperationalRegion_subset_switchingRegion`: general converse via `mac_capacity_theorem`
  whenever every product input `(P, Q)` satisfies `I(X; Y | S) ≤ ∑_s Q(s) c(s)` and
  `I(S; Y | X) ≤ H(Q)`.
* `switchingRegion_ray_formula`: directional ray formula
  `sup { t ≥ 0 | (t α, t β) ∈ switchingRegion c } = sSup { min (a(Q)/α) (H(Q)/β) | Q }`.
* `controller_markov_expurgation`: given any finite ensemble `Ω` of encoders and a message-independent
  error bound `β : Ω → (Fin n → S) → ℝ` with average `≤ ε_n` uniformly over `s^n ∈ T`, if
  `ε_n ≤ ε / 2` then there exists a deterministic `ω ∈ Ω` and `A ⊆ T` with `|A| ≥ |T| / 2`
  (and `A.Nonempty` when `T.Nonempty`) such that `β ω s^n ≤ ε` for all `s^n ∈ A`.
* `exists_typeClass_half_ge`: for any `Q : ProbDist S` and `0 ≤ R₂ < H(Q)` (or `R₂ = 0`),
  for all sufficiently large `n` there is an empirical type `Q_n ∈ typesSet S hn` with
  `|Q_n(s) - Q(s)| < δ` and `max 1 ⌊2^(n R₂)⌋ ≤ (typeClass hn Q_n).card / 2` (or `1 ≤ card`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge InfoTheory.Problems.MacDeterministicMaximalErrorCapacity

namespace InfoTheory.PaperProofs.MacMaxErrorSwitching

/-! ### 1. The switching region `R_sw(c)` -/

section SwitchingRegion

variable {S : Type*} [Fintype S]

/-- Expected data rate `a(Q) = ∑_s Q(s) c(s)`. -/
def expectedRate (c : S → ℝ) (Q : ProbDist S) : ℝ :=
  ∑ s : S, Q.pmf s * c s

/-- The switching capacity region
    `R_sw(c) = ⋃_{Q ∈ P(S)} { (R₁, R₂) ∈ ℝ_≥0² | R₁ ≤ a(Q), R₂ ≤ H(Q) }`. -/
def switchingRegion (c : S → ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧
    ∃ Q : ProbDist S, p.1 ≤ expectedRate c Q ∧ p.2 ≤ shannonEntropy Q }

/-- `switchingRegion c` is convex (by linearity of `expectedRate` and concavity of `shannonEntropy`). -/
theorem convex_switchingRegion (c : S → ℝ) : Convex ℝ (switchingRegion c) := by
  rintro x ⟨hx1, hx2, Qx, hxR1, hxR2⟩ y ⟨hy1, hy2, Qy, hyR1, hyR2⟩ a b ha hb hab
  have ha1 : a ≤ 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  refine ⟨add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1),
    add_nonneg (mul_nonneg ha hx2) (mul_nonneg hb hy2),
    probMix a ha ha1 Qx Qy, ?_, ?_⟩
  · show a * x.1 + b * y.1 ≤ expectedRate c (probMix a ha ha1 Qx Qy)
    have hlin : expectedRate c (probMix a ha ha1 Qx Qy) =
        a * expectedRate c Qx + b * expectedRate c Qy := by
      unfold expectedRate probMix
      rw [hb_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by ring
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hxR1 ha) (mul_le_mul_of_nonneg_left hyR1 hb)
  · show a * x.2 + b * y.2 ≤ shannonEntropy (probMix a ha ha1 Qx Qy)
    have hconc := shannonEntropy_concave a ha ha1 Qx Qy
    rw [hb_eq]
    have h1 := mul_le_mul_of_nonneg_left hxR2 ha
    have h2 := mul_le_mul_of_nonneg_left hyR2 (show 0 ≤ 1 - a by linarith)
    linarith

/-- Helper: finite sums of continuous functions into `ℝ` are continuous. -/
private lemma continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hfa : Continuous (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : Continuous (fun x => ∑ i ∈ s, f i x) :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact (hfa.add hfs).congr fun x => (Finset.sum_insert ha).symm

/-- Continuity of `q ↦ ∑_s negPLogP (q s)` on `S → ℝ`. -/
private lemma continuous_entropyVec :
    Continuous (fun q : S → ℝ => ∑ s : S, negPLogP (q s)) := by
  refine continuous_finset_sum_real Finset.univ _ fun s _ => ?_
  have h1 : (fun q : S → ℝ => negPLogP (q s)) =
      fun q : S → ℝ => -((max (q s) 0 * Real.log (max (q s) 0)) / Real.log 2) := by
    funext q
    unfold negPLogP
    by_cases h0 : q s ≤ 0
    · simp [h0, max_eq_right h0]
    · have hpos : 0 ≤ q s := le_of_not_ge h0
      simp [h0, max_eq_left hpos, log2, mul_div_assoc, neg_div]
  rw [h1]
  exact (((Real.continuous_mul_log.comp ((continuous_apply s).max continuous_const)).div_const
    (Real.log 2)).neg)

/-- `switchingRegion c` is closed (by compactness of the probability simplex `Δ(S)`). -/
theorem isClosed_switchingRegion (c : S → ℝ) : IsClosed (switchingRegion c) := by
  -- Express `ProbDist S` via the compact simplex `Δ = { q : S → ℝ | (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1 }`.
  let Δ : Set (S → ℝ) := { q : S → ℝ | (∀ s, 0 ≤ q s) ∧ ∑ s, q s = 1 }
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : S => Set.Icc (0 : ℝ) 1) := by
      intro q ⟨hnn, hsum⟩ s _
      refine ⟨hnn s, ?_⟩
      rw [← hsum]
      exact Finset.single_le_sum (fun s' _ => hnn s') (Finset.mem_univ s)
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed { q : S → ℝ | ∀ s, 0 ≤ q s } := by
        have heq : { q : S → ℝ | ∀ s, 0 ≤ q s } = ⋂ s : S, (fun q : S → ℝ => q s) ⁻¹' Set.Ici (0 : ℝ) := by
          ext q; simp
        rw [heq]
        exact isClosed_iInter fun s : S => isClosed_Ici.preimage (continuous_apply s)
      have h2 : IsClosed { q : S → ℝ | ∑ s, q s = 1 } :=
        isClosed_eq (continuous_finset_sum_real Finset.univ _ fun s _ => continuous_apply s) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu htend
  have hp1 : 0 ≤ p.1 :=
    ge_of_tendsto' (continuous_fst.continuousAt.tendsto.comp htend) fun n => (hu n).1
  have hp2 : 0 ≤ p.2 :=
    ge_of_tendsto' (continuous_snd.continuousAt.tendsto.comp htend) fun n => (hu n).2.1
  choose Q hQ1 hQ2 using fun n => (hu n).2.2
  have hQ_mem : ∀ n, (Q n).pmf ∈ Δ := fun n => ⟨(Q n).nonneg, (Q n).sum_one⟩
  obtain ⟨q, hq_mem, φ, hφ_mono, hq_tend⟩ := hΔ_compact.tendsto_subseq hQ_mem
  let Q₀ : ProbDist S := ⟨q, hq_mem.1, hq_mem.2⟩
  refine ⟨hp1, hp2, Q₀, ?_, ?_⟩
  · have ha_cont : Continuous (fun r : S → ℝ => ∑ s : S, r s * c s) :=
      continuous_finset_sum_real Finset.univ _ fun s _ => (continuous_apply s).mul continuous_const
    have h1 := (continuous_fst.continuousAt.tendsto.comp htend).comp hφ_mono.tendsto_atTop
    have h2 := ha_cont.continuousAt.tendsto.comp hq_tend
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hQ1 (φ n)
  · have h1 := (continuous_snd.continuousAt.tendsto.comp htend).comp hφ_mono.tendsto_atTop
    have h2 : Filter.Tendsto (fun n => shannonEntropy (Q (φ n))) Filter.atTop (nhds (shannonEntropy Q₀)) :=
      continuous_entropyVec.continuousAt.tendsto.comp hq_tend
    exact le_of_tendsto_of_tendsto' h1 h2 fun n => hQ2 (φ n)

/-- **General switching converse:** if every product input `(P, Q)` on `X₁ × S` satisfies
    `I(X₁; Y | S) ≤ ∑_s Q(s) c(s)` and `I(S; Y | X₁) ≤ H(Q)`, then
    `macOperationalRegion W ⊆ switchingRegion c` (and hence `closure (macMaxErrorRegion W) ⊆ switchingRegion c`). -/
theorem macOperationalRegion_subset_switchingRegion
    {X₁ Y : Type*} [Fintype X₁] [Fintype Y]
    (W : DMC (X₁ × S) Y) (c : S → ℝ)
    (hI₁ : ∀ (P : ProbDist X₁) (Q : ProbDist S),
      condMutualInfo ((W.joint (P.prod Q)).map (fun t => (t.1.1, t.2, t.1.2))) ≤ expectedRate c Q)
    (hI₂ : ∀ (P : ProbDist X₁) (Q : ProbDist S),
      condMutualInfo ((W.joint (P.prod Q)).map (fun t => (t.1.2, t.2, t.1.1))) ≤ shannonEntropy Q) :
    macOperationalRegion W ⊆ switchingRegion c := by
  rw [mac_capacity_theorem W]
  unfold macSingleLetterRegion
  refine closure_minimal ?_ (isClosed_switchingRegion c)
  refine convexHull_min ?_ (convex_switchingRegion c)
  rintro p hp
  simp only [Set.mem_iUnion] at hp
  obtain ⟨P, Q, hp1, hp2, hpI1, hpI2, _⟩ := hp
  exact ⟨hp1, hp2, Q, hpI1.trans (hI₁ P Q), hpI2.trans (hI₂ P Q)⟩

/-- Extensionality for `ProbDist` via pointwise equality of `pmf`. -/
lemma probDist_ext {α : Type*} [Fintype α] {P Q : ProbDist α}
    (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; simp only [ProbDist.mk.injEq]; exact funext h

/-- Helper: for any DM-MAC `W : DMC (X₁ × S) Y`, `I(S; Y | X₁) ≤ H(S)` for all product inputs `(P, Q)`. -/
lemma condMutualInfo_snd_le_shannonEntropy
    {X₁ Y : Type*} [Fintype X₁] [Fintype Y]
    (W : DMC (X₁ × S) Y) (P : ProbDist X₁) (Q : ProbDist S) :
    condMutualInfo ((W.joint (P.prod Q)).map (fun t => (t.1.2, t.2, t.1.1))) ≤ shannonEntropy Q := by
  classical
  set J := W.joint (P.prod Q)
  have h1 : condMutualInfo (J.map (fun t => (t.1.2, t.2, t.1.1))) ≤
      condEntropy ((J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.1, t.2.2))) := by
    set T := J.map (fun t => (t.1.2, t.2, t.1.1))
    have hnn := condEntropy_nonneg (T.map (fun t => (t.1, (t.2.1, t.2.2))))
    have heq_snd : (T.map (fun t => (t.1, (t.2.1, t.2.2)))).snd = T.map (fun t => (t.2.1, t.2.2)) := by
      apply probDist_ext; intro ⟨y, x⟩
      simp only [ProbDist.snd, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : (t.2.1, t.2.2) = (y, x)
      · rw [Finset.sum_eq_single t.1]
        · simp [h]
        · intro s _ hs
          simp only [ite_eq_right_iff]
          intro hEq; exact absurd (congrArg Prod.fst hEq).symm hs
        · simp
      · rw [Finset.sum_eq_zero]
        · simp [h]
        · intro s _
          simp only [ite_eq_right_iff]
          intro hEq; exact absurd (congrArg Prod.snd hEq) h
    have heq_id : T.map (fun t => (t.1, (t.2.1, t.2.2))) = T := by
      apply probDist_ext; intro ⟨a, b, c⟩; simp [ProbDist.map]
    have heq_z : (T.map (fun t => (t.1, t.2.2))).snd = T.map (fun t => t.2.2) := by
      apply probDist_ext; intro x
      simp only [ProbDist.snd, ProbDist.map]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases h : t.2.2 = x
      · rw [Finset.sum_eq_single t.1]
        · simp [h]
        · intro s _ hs
          simp only [ite_eq_right_iff]
          intro hEq; exact absurd (congrArg Prod.fst hEq).symm hs
        · simp
      · rw [Finset.sum_eq_zero]
        · simp [h]
        · intro s _
          simp only [ite_eq_right_iff]
          intro hEq; exact absurd (congrArg Prod.snd hEq) h
    unfold condMutualInfo condEntropy at hnn ⊢
    rw [heq_snd, heq_id] at hnn
    rw [heq_z]
    linarith
  have hXZ : (J.map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.1, t.2.2)) = Q.prod P := by
    rw [map_comp_eq]
    apply probDist_ext; intro ⟨s, x⟩
    simp only [ProbDist.map, ProbDist.prod, DMC.joint, J]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    calc ∑ a : X₁, ∑ b : S, ∑ y : Y,
          (if (b, a) = (s, x) then (P.pmf a * Q.pmf b) * W.trans (a, b) y else 0)
        = ∑ a : X₁, ∑ b : S,
          (if b = s ∧ a = x then (P.pmf a * Q.pmf b) * ∑ y, W.trans (a, b) y else 0) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          by_cases h : b = s ∧ a = x
          · simp [h, ← Finset.mul_sum]
          · simp [Prod.mk.injEq, h]
      _ = Q.pmf s * P.pmf x := by
          simp_rw [W.sum_one, mul_one]
          rw [Finset.sum_eq_single x (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]) (by simp)]
          rw [Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (by simp)]
          simp [mul_comm]
  rw [hXZ] at h1
  have h2 : condEntropy (Q.prod P) ≤ shannonEntropy Q := by
    have h := condEntropy_le_shannonEntropy (Q.prod P)
    have hfst : (Q.prod P).fst = Q := by
      apply probDist_ext; intro s; simp [ProbDist.fst, ProbDist.prod, ← Finset.mul_sum, P.sum_one]
    rwa [hfst] at h
  exact h1.trans h2

end SwitchingRegion

/-! ### 2. Controller-only Markov expurgation and type-class sizing -/

section Expurgation

/-- **Controller-only Markov expurgation:**
    Given a nonempty finite ensemble `Ω` of data encoders, a nonempty finite set `T` of
    controller sequences, and a nonnegative error bound `β : Ω → α → ℝ` whose average over `Ω`
    is at most `ε_n` for every `s ∈ T`: if `ε_n ≤ ε / 2` (with `ε > 0`), then there exists a
    deterministic `ω ∈ Ω` such that `A := T.filter (fun s => β ω s ≤ ε)` has cardinality
    `2 * A.card ≥ T.card` (and in particular `A.Nonempty`). -/
theorem controller_markov_expurgation {Ω α : Type*} [Fintype Ω] [Nonempty Ω]
    (T : Finset α) (β : Ω → α → ℝ) (hβ_nn : ∀ ω s, 0 ≤ β ω s)
    {ε ε_n : ℝ} (hε : 0 < ε) (hε_le : ε_n ≤ ε / 2)
    (havg : ∀ s ∈ T, (∑ ω : Ω, β ω s) ≤ (Fintype.card Ω : ℝ) * ε_n) :
    ∃ ω : Ω,
      let A := T.filter (fun s => β ω s ≤ ε)
      T.card ≤ 2 * A.card := by
  classical
  -- Count bad pairs `(ω, s)` with `β ω s > ε`:
  -- `ε * ∑_ω |{ s ∈ T | β ω s > ε }| ≤ ∑_ω ∑_{s ∈ T} β ω s = ∑_{s ∈ T} ∑_ω β ω s ≤ |T| * |Ω| * ε_n`.
  let bad (ω : Ω) : Finset α := T.filter (fun s => ε < β ω s)
  have hsum_bad : ε * (∑ ω : Ω, ((bad ω).card : ℝ)) ≤
      (T.card : ℝ) * (Fintype.card Ω : ℝ) * ε_n := by
    calc ε * (∑ ω : Ω, ((bad ω).card : ℝ))
        = ∑ ω : Ω, ∑ s ∈ bad ω, ε := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω _ => by simp [mul_comm]
      _ ≤ ∑ ω : Ω, ∑ s ∈ bad ω, β ω s :=
          Finset.sum_le_sum fun ω _ => Finset.sum_le_sum fun s hs =>
            (Finset.mem_filter.mp hs).2.le
      _ ≤ ∑ ω : Ω, ∑ s ∈ T, β ω s :=
          Finset.sum_le_sum fun ω _ => Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ T) (fun s _ _ => hβ_nn ω s)
      _ = ∑ s ∈ T, ∑ ω : Ω, β ω s := Finset.sum_comm
      _ ≤ ∑ _s ∈ T, (Fintype.card Ω : ℝ) * ε_n := Finset.sum_le_sum fun s hs => havg s hs
      _ = (T.card : ℝ) * (Fintype.card Ω : ℝ) * ε_n := by simp [mul_assoc]
  -- Hence `∑_ω |bad ω| ≤ |Ω| * (|T| / 2)`, so some `ω` has `2 * |bad ω| ≤ |T|`.
  have hsum_le : (∑ ω : Ω, ((bad ω).card : ℝ)) ≤ (Fintype.card Ω : ℝ) * ((T.card : ℝ) / 2) := by
    have h1 : ε * (∑ ω : Ω, ((bad ω).card : ℝ)) ≤ ε * ((Fintype.card Ω : ℝ) * ((T.card : ℝ) / 2)) := by
      have hnn : 0 ≤ (T.card : ℝ) * (Fintype.card Ω : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hε_le hnn
      linarith
    exact le_of_mul_le_mul_left h1 hε
  have hex : ∃ ω : Ω, ((bad ω).card : ℝ) ≤ (T.card : ℝ) / 2 := by
    by_contra hall; push Not at hall
    have hgt : (Fintype.card Ω : ℝ) * ((T.card : ℝ) / 2) < ∑ ω : Ω, ((bad ω).card : ℝ) := by
      calc (Fintype.card Ω : ℝ) * ((T.card : ℝ) / 2)
          = ∑ _ω : Ω, ((T.card : ℝ) / 2) := by simp
        _ < ∑ ω : Ω, ((bad ω).card : ℝ) :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ => hall ω
    linarith
  obtain ⟨ω, hω⟩ := hex
  refine ⟨ω, ?_⟩
  dsimp only
  have hpart : (T.filter (fun s => β ω s ≤ ε)).card + (bad ω).card = T.card := by
    have := Finset.card_filter_add_card_filter_not (s := T) (p := fun s => β ω s ≤ ε)
    simpa only [bad, not_le] using this
  have hpart_r : ((T.filter (fun s => β ω s ≤ ε)).card : ℝ) + ((bad ω).card : ℝ) = (T.card : ℝ) := by
    exact_mod_cast hpart
  have h2 : (T.card : ℝ) ≤ 2 * ((T.filter (fun s => β ω s ≤ ε)).card : ℝ) := by linarith
  exact_mod_cast h2

/-- Type-class sizing lemma: given `Q : ProbDist S`, `δ > 0`, and `0 ≤ R₂` with
    `R₂ = 0 ∨ R₂ < H(Q)`, for all sufficiently large `n` (with `0 < n`) there exists an
    empirical type `Q_n ∈ typesSet S hn` such that `∀ s, |Q_n(s) - Q(s)| < δ`,
    `(typeClass hn Q_n).Nonempty`, and
    `max 1 ⌊2^(n R₂)⌋ ≤ (typeClass hn Q_n).card / 2` (when `R₂ > 0`) or
    `1 ≤ ((typeClass hn Q_n).card + 1) / 2` (always, i.e., `2 * M₂ ≤ |T|` when `R₂ > 0`
    and `1 ≤ A.card` whenever `|T| ≤ 2 * A.card`). -/
lemma eventually_typeClass_approx_and_size {S : Type*} [Fintype S]
    (Q : ProbDist S) {δ R₂ : ℝ} (hδ : 0 < δ) (hR₂0 : 0 ≤ R₂)
    (hR₂ : R₂ = 0 ∨ R₂ < shannonEntropy Q) :
    ∃ N : ℕ, ∀ (n : ℕ) (hn : 0 < n), N ≤ n →
      ∃ Qn ∈ typesSet S hn,
        (∀ s : S, |Qn.pmf s - Q.pmf s| < δ) ∧
        (typeClass hn Qn).Nonempty ∧
        (R₂ = 0 ∨ 2 * Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) ≤ (typeClass hn Qn).card) := by
  classical
  rcases hR₂ with rfl | hR₂_lt
  · obtain ⟨N, hN⟩ := exists_empiricalType_approx Q hδ
    refine ⟨max N 1, fun n hn hNn => ?_⟩
    obtain ⟨Qn, hQn_mem, _, hQn_approx⟩ := hN n hn (le_trans (le_max_left _ _) hNn)
    have hne : (typeClass hn Qn).Nonempty := by
      simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and] at hQn_mem
      obtain ⟨x, rfl⟩ := hQn_mem
      exact ⟨x, by simp [typeClass]⟩
    exact ⟨Qn, hQn_mem, hQn_approx, hne, Or.inl rfl⟩
  · -- By continuity of `shannonEntropy`, choose `δ' ∈ (0, δ]` so `|Qn - Q| < δ' → H(Qn) > (R₂ + H(Q)) / 2`.
    set gap := (shannonEntropy Q - R₂) / 2
    have hgap_pos : 0 < gap := half_pos (sub_pos.mpr hR₂_lt)
    have hcont := continuous_entropyVec (S := S)
    rw [Metric.continuous_iff] at hcont
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont Q.pmf gap hgap_pos
    set δ' := min δ δ₁
    have hδ'_pos : 0 < δ' := lt_min hδ hδ₁_pos
    obtain ⟨N₁, hN₁⟩ := exists_empiricalType_approx Q hδ'_pos
    -- For large `n`, `2 * (n + 1)^|S| ≤ 2^(n * gap)`, so `2 * 2^(n R₂) ≤ (n + 1)^(-|S|) * 2^(n H(Qn)) ≤ |T(Qn)|`.
    have hexp_dom : ∃ N₂ : ℕ, ∀ n ≥ N₂,
        2 * ((n : ℝ) + 1) ^ (Fintype.card S) ≤ (2 : ℝ) ^ ((n : ℝ) * gap) := by
      -- Since `(2^gap)^n / (n + 1)^|S| → ∞`, eventually `2 * (n + 1)^|S| ≤ (2^gap)^n`.
      have hgt1 : 1 < (2 : ℝ) ^ gap := Real.one_lt_rpow one_lt_two hgap_pos
      have htend : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ (Fintype.card S) / ((2 : ℝ) ^ gap) ^ n)
          Filter.atTop (nhds 0) := by
        have hbase := tendsto_pow_const_div_const_pow_of_one_lt (Fintype.card S) hgt1
        -- Shift by `1`: `((n + 1)^d / r^n) = r * ((n + 1)^d / r^(n + 1))`
        have hshift : (fun n : ℕ => ((n : ℝ) + 1) ^ (Fintype.card S) / ((2 : ℝ) ^ gap) ^ n) =
            fun n : ℕ => (2 : ℝ) ^ gap * ((((n + 1 : ℕ) : ℝ) ^ (Fintype.card S)) / ((2 : ℝ) ^ gap) ^ (n + 1)) := by
          funext n; push_cast; rw [pow_succ]; field_simp [show (2 : ℝ) ^ gap ≠ 0 by positivity]
        rw [hshift]
        simpa using (hbase.comp (Filter.tendsto_add_atTop_nat 1)).const_mul ((2 : ℝ) ^ gap)
      have hev := htend.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))
      rw [Filter.eventually_atTop] at hev
      obtain ⟨N₂, hN₂⟩ := hev
      refine ⟨N₂, fun n hn => ?_⟩
      have hlt := hN₂ n hn
      have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ gap) ^ n := by positivity
      have h1 := (div_lt_iff₀ hpow_pos).mp hlt
      have h2 : ((2 : ℝ) ^ gap) ^ n = (2 : ℝ) ^ ((n : ℝ) * gap) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
      linarith
    obtain ⟨N₂, hN₂⟩ := hexp_dom
    refine ⟨max (max N₁ N₂) 1, fun n hn hNn => ?_⟩
    obtain ⟨Qn, hQn_mem, _, hQn_approx⟩ := hN₁ n hn (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hNn)
    have hne : (typeClass hn Qn).Nonempty := by
      simp only [typesSet, Finset.mem_image, Finset.mem_univ, true_and] at hQn_mem
      obtain ⟨x, rfl⟩ := hQn_mem
      exact ⟨x, by simp [typeClass]⟩
    have hQn_δ : ∀ s : S, |Qn.pmf s - Q.pmf s| < δ :=
      fun s => lt_of_lt_of_le (hQn_approx s) (min_le_left _ _)
    have hdist : dist Qn.pmf Q.pmf < δ₁ := by
      rw [dist_pi_lt_iff hδ₁_pos]
      intro s
      rw [Real.dist_eq]
      exact lt_of_lt_of_le (hQn_approx s) (min_le_right _ _)
    have hH_close := hδ₁ Qn.pmf hdist
    rw [Real.dist_eq] at hH_close
    have hH_gt : R₂ + gap < shannonEntropy Qn := by
      have hlt := (abs_lt.mp hH_close).1
      change -gap < shannonEntropy Qn - shannonEntropy Q at hlt
      dsimp only [gap] at hlt ⊢
      linarith
    have hcard_ge := typeClass_card_ge hn hQn_mem
    have hdom := hN₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hNn)
    have hM₂_le : (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) :=
        Real.one_le_rpow (by norm_num) (mul_nonneg (Nat.cast_nonneg n) hR₂0)
      have hfl : (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) :=
        Nat.floor_le (by positivity)
      by_cases h1le : 1 ≤ Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))
      · simp [h1le, hfl]
      · have hlt1 : Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂)) ≤ 1 := by omega
        simp [hlt1, h1]
    have h2M_le : 2 * (Nat.max 1 (Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R₂))) : ℝ) ≤
        ((typeClass hn Qn).card : ℝ) := by
      have hpoly_pos : (0 : ℝ) < ((n : ℝ) + 1) ^ (Fintype.card S) := by positivity
      have h1 : 2 * (2 : ℝ) ^ ((n : ℝ) * R₂) ≤
          (((n : ℝ) + 1) ^ (Fintype.card S))⁻¹ * (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Qn) := by
        rw [inv_mul_eq_div, le_div_iff₀ hpoly_pos]
        calc 2 * (2 : ℝ) ^ ((n : ℝ) * R₂) * ((n : ℝ) + 1) ^ (Fintype.card S)
            = (2 : ℝ) ^ ((n : ℝ) * R₂) * (2 * ((n : ℝ) + 1) ^ (Fintype.card S)) := by ring
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * R₂) * (2 : ℝ) ^ ((n : ℝ) * gap) :=
              mul_le_mul_of_nonneg_left hdom (by positivity)
          _ = (2 : ℝ) ^ ((n : ℝ) * (R₂ + gap)) := by
              rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
          _ ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy Qn) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (mul_le_mul_of_nonneg_left hH_gt.le (Nat.cast_nonneg n))
      linarith
    exact ⟨Qn, hQn_mem, hQn_δ, hne, Or.inr (by exact_mod_cast h2M_le)⟩

end Expurgation

end InfoTheory.PaperProofs.MacMaxErrorSwitching
