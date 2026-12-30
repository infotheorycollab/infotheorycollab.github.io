import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Cited External Literature Inputs

Per §1.6 of the manuscript standards, external published theorems cited directly in
`paper/sperner-capacity-directed-graphs/main.tex` are packaged cleanly as explicit
hypothesis structures (never global `axiom` declarations), each accompanied by a
non-vacuity or base-case verification lemma.

Published sources packaged here:
1. **Arratia–Goldstein–Gordon (1989, Thm. 1):** Chen–Stein Poisson approximation in total
   variation distance for sums of locally dependent indicators.
2. **Harris–Srinivasan (2017):** Asymmetric permutation Lovász local lemma for canonical
   permutation events under closed-neighborhood mass `≤ 1/4`.
3. **Boucheron–Lugosi–Massart (2009, Def. 3 & Thm. 1; 2013, Sec. 6.11):** Variance and
   exponential tail inequalities for weakly `(a, b)`-self-bounding functions on independent
   random variables (used at `a = 4/e ≥ 1/3` and `a = 0`).
4. **Mohar (2010, Thm. 2.3) & Harutyunyan–Mohar (2011, Thm. 2.1):** Directed Brooks theorem
   for oriented graphs (`χ→(G) ≤ Δ_max(G)` when `Δ_max(G) ≥ 2`).
5. **Alon–Balla–Gishboliner–Mond–Mousset (2020, Lemmas 2.2, 2.4, 2.5) via
   Rónyai–Babai–Ganapathy (2001):** Regularity principal-submatrix extraction and
   zero-pattern counting bound `C(n', k')² (n')^{20 k' s' / n'}`.
6. **Strassen (1988, Thm. 2.3, Cor. 2.6) & Wigderson–Zuiddam (2026, Thm. 3.42):**
   Asymptotic spectrum duality for commutative semirings with a Strassen preorder.
7. **Marton (1986, 1996):** Sequential `W₁` transportation inequality on `{0, 1}^N` under
   the uniform product measure with exact binary KL inverse `δ_KL = ψ⁻¹`.
-/

noncomputable section

open scoped BigOperators Classical

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

open InfoTheory InfoTheory.Problems.SpernerCapacityDirectedGraphs

/-! ### 1. Chen–Stein Poisson Approximation (Arratia–Goldstein–Gordon 1989, Thm. 1) -/

/-- Total variation distance between a `ℕ`-valued random variable on `TournamentBits n`
    and `Poisson(μ)`. -/
def tvDistPoisson (n : ℕ) (Z : TournamentBits n → ℕ) (μ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑' k : ℕ,
    |randomTournamentProb n (fun ori => Z ori = k) - Real.exp (-μ) * μ ^ k / (Nat.factorial k : ℝ)|

/-- **Cited (Arratia–Goldstein–Gordon 1989, Thm. 1):** Chen–Stein bound `d_TV(Z, Pois(μ)) ≤ b₁ + b₂`
    for a sum `Z = ∑_{α ∈ I} 1_{A_α}` of indicators with dependency neighborhoods `B_α`
    such that `A_α` is independent of the entire family `{A_β : β ∉ B_α}` (i.e., of every
    event `E` determined by `{A_β : β ∉ B_α}`). -/
structure ChenSteinInput where
  tv_le_b1_add_b2 :
    ∀ {n : ℕ} {ι : Type} [Fintype ι] (A : ι → TournamentBits n → Prop)
      (B : ι → Finset ι) (b1 b2 : ℝ),
      (∀ α, α ∈ B α) →
      (∀ α (E : TournamentBits n → Prop),
        (∀ ori₁ ori₂, (∀ β ∉ B α, (A β ori₁ ↔ A β ori₂)) → (E ori₁ ↔ E ori₂)) →
        randomTournamentProb n (fun ori => A α ori ∧ E ori) =
        randomTournamentProb n (A α) * randomTournamentProb n E) →
      (∑ α : ι, ∑ β ∈ B α, randomTournamentProb n (A α) * randomTournamentProb n (A β) ≤ b1) →
      (∑ α : ι, ∑ β ∈ (B α).erase α, randomTournamentProb n (fun ori => A α ori ∧ A β ori) ≤ b2) →
      let Z : TournamentBits n → ℕ := fun ori => (Finset.univ.filter (fun α => A α ori)).card
      let μ : ℝ := ∑ α : ι, randomTournamentProb n (A α)
      tvDistPoisson n Z μ ≤ b1 + b2

/-- Non-vacuity: `tvDistPoisson` is nonnegative and `b1 + b2 ≥ 0` on empty index sets. -/
theorem tvDistPoisson_nonneg (n : ℕ) (Z : TournamentBits n → ℕ) (μ : ℝ) :
    0 ≤ tvDistPoisson n Z μ := by
  unfold tvDistPoisson
  apply mul_nonneg (by norm_num)
  exact tsum_nonneg (fun _ => abs_nonneg _)

/-- Nontrivial non-vacuity witness for `ChenSteinInput`: at `n = 2`, a single fair-coin
    indicator `A 0 ori := ori (0, 1) = true` with `B 0 = {0}`, `b₁ = 1/4`, `b₂ = 0` satisfies
    every hypothesis of `ChenSteinInput` and has `d_TV(Z, Pois(1/2)) = (1 - e^{-1/2})/2 ≤ 1/4`. -/
theorem chenStein_nontrivial_witness :
    let e0 : { p : Fin 2 × Fin 2 // p.1 < p.2 } := ⟨(0, 1), by decide⟩
    let A : Fin 1 → TournamentBits 2 → Prop := fun _ ori => ori e0 = true
    let B : Fin 1 → Finset (Fin 1) := fun _ => Finset.univ
    let Z : TournamentBits 2 → ℕ := fun ori => (Finset.univ.filter (fun α => A α ori)).card
    let μ : ℝ := ∑ α : Fin 1, randomTournamentProb 2 (A α)
    (∀ α, α ∈ B α) ∧
    (∀ α (E : TournamentBits 2 → Prop),
      (∀ ori₁ ori₂, (∀ β ∉ B α, (A β ori₁ ↔ A β ori₂)) → (E ori₁ ↔ E ori₂)) →
      randomTournamentProb 2 (fun ori => A α ori ∧ E ori) =
      randomTournamentProb 2 (A α) * randomTournamentProb 2 E) ∧
    (∑ α : Fin 1, ∑ β ∈ B α, randomTournamentProb 2 (A α) * randomTournamentProb 2 (A β) ≤ (1 : ℝ) / 4) ∧
    (∑ α : Fin 1, ∑ β ∈ (B α).erase α, randomTournamentProb 2 (fun ori => A α ori ∧ A β ori) ≤ 0) ∧
    tvDistPoisson 2 Z μ ≤ (1 : ℝ) / 4 + 0 := by
  intro e0 A B Z μ
  have he_uniq : ∀ e : { p : Fin 2 × Fin 2 // p.1 < p.2 }, e = e0 := by
    rintro ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b
    · exact absurd hab (by decide)
    · rfl
    · exact absurd hab (by decide)
    · exact absurd hab (by decide)
  have hcard_bits : Fintype.card (TournamentBits 2) = 2 := by
    have h1 : Fintype.card { p : Fin 2 × Fin 2 // p.1 < p.2 } = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨e0, he_uniq⟩
    simp [TournamentBits, h1]
  have hprobA : randomTournamentProb 2 (A 0) = (1 : ℝ) / 2 := by
    unfold randomTournamentProb
    have hf : (Finset.univ.filter (A 0)).card = 1 := by
      rw [Finset.card_eq_one]
      refine ⟨fun _ => true, ?_⟩
      ext ori
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, A]
      constructor
      · intro h; funext e; rw [he_uniq e]; exact h
      · intro h; rw [h]
    have hres : ((Finset.univ.filter (A 0)).card : ℝ) /
        (Fintype.card (TournamentBits 2) : ℝ) = (1 : ℝ) / 2 := by
      rw [hf, hcard_bits]; norm_num
    convert hres
  have hμ : μ = (1 : ℝ) / 2 := by
    simp [μ, hprobA]
  refine ⟨fun _ => Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
  · intro α E hE
    have hconst : ∀ ori₁ ori₂, E ori₁ ↔ E ori₂ := fun ori₁ ori₂ =>
      hE ori₁ ori₂ (fun β hβ => absurd (Finset.mem_univ β) hβ)
    by_cases hE0 : E (fun _ => true)
    · have hEall : ∀ ori, E ori := fun ori => (hconst (fun _ => true) ori).mp hE0
      have hprobE : randomTournamentProb 2 E = 1 := by
        unfold randomTournamentProb
        rw [Finset.filter_true_of_mem (fun ori _ => hEall ori), Finset.card_univ, div_self (by positivity)]
      rw [hprobE, mul_one]
      congr 1; funext ori; exact propext ⟨fun h => h.1, fun h => ⟨h, hEall ori⟩⟩
    · have hEnone : ∀ ori, ¬ E ori := fun ori h => hE0 ((hconst ori (fun _ => true)).mp h)
      have hprobE : randomTournamentProb 2 E = 0 := by
        unfold randomTournamentProb
        rw [Finset.filter_false_of_mem (fun ori _ => hEnone ori), Finset.card_empty]; simp
      have hprobAE : randomTournamentProb 2 (fun ori => A α ori ∧ E ori) = 0 := by
        unfold randomTournamentProb
        have h0 : (Finset.univ.filter (fun ori => A α ori ∧ E ori)).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ori _ h; exact hEnone ori h.2
        have hres : ((Finset.univ.filter (fun ori => A α ori ∧ E ori)).card : ℝ) /
            (Fintype.card (TournamentBits 2) : ℝ) = 0 := by
          rw [h0]; simp
        convert hres
      rw [hprobE, mul_zero, hprobAE]
  · simp [B, hprobA]; norm_num
  · simp [B]
  · rw [hμ, add_zero]
    unfold tvDistPoisson
    have hZ0 : randomTournamentProb 2 (fun ori => Z ori = 0) = (1 : ℝ) / 2 := by
      unfold randomTournamentProb
      have hf : (Finset.univ.filter (fun ori => Z ori = 0)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ => false, ?_⟩
        ext ori
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Z, A]
        constructor
        · intro h
          have hfalse : ori e0 ≠ true := by
            intro ht
            have : (0 : Fin 1) ∈ Finset.univ.filter (fun _ : Fin 1 => ori e0 = true) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
            have hpos := Finset.card_pos.mpr ⟨0, this⟩
            omega
          funext e; rw [he_uniq e]; cases hb : ori e0 <;> simp_all
        · intro h; rw [h]; decide
      have hres : ((Finset.univ.filter (fun ori => Z ori = 0)).card : ℝ) /
          (Fintype.card (TournamentBits 2) : ℝ) = (1 : ℝ) / 2 := by
        rw [hf, hcard_bits]; norm_num
      convert hres
    have hZ1 : randomTournamentProb 2 (fun ori => Z ori = 1) = (1 : ℝ) / 2 := by
      unfold randomTournamentProb
      have hf : (Finset.univ.filter (fun ori => Z ori = 1)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ => true, ?_⟩
        ext ori
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Z, A]
        constructor
        · intro h
          have hpos : 0 < (Finset.univ.filter (fun _ : Fin 1 => ori e0 = true)).card := by omega
          obtain ⟨_, hmem⟩ := Finset.card_pos.mp hpos
          have ht : ori e0 = true := (Finset.mem_filter.mp hmem).2
          funext e; rw [he_uniq e]; exact ht
        · intro h; rw [h]; decide
      have hres : ((Finset.univ.filter (fun ori => Z ori = 1)).card : ℝ) /
          (Fintype.card (TournamentBits 2) : ℝ) = (1 : ℝ) / 2 := by
        rw [hf, hcard_bits]; norm_num
      convert hres
    have hZge2 : ∀ k : ℕ, randomTournamentProb 2 (fun ori => Z ori = k + 2) = 0 := by
      intro k
      unfold randomTournamentProb
      have hcard0 : (Finset.univ.filter (fun ori : TournamentBits 2 => Z ori = k + 2)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro ori _ h
        have hle : Z ori ≤ 1 := by
          have := Finset.card_filter_le (Finset.univ : Finset (Fin 1)) (fun α => A α ori)
          simpa [Z] using this
        omega
      have hres : ((Finset.univ.filter (fun ori : TournamentBits 2 => Z ori = k + 2)).card : ℝ) /
          (Fintype.card (TournamentBits 2) : ℝ) = 0 := by
        rw [hcard0]; simp
      convert hres
    have hsum_exp : HasSum (fun k : ℕ => ((1 : ℝ) / 2) ^ k / (Nat.factorial k : ℝ))
        (Real.exp ((1 : ℝ) / 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp ((1 : ℝ) / 2)
    have hsum_pois : HasSum (fun k : ℕ => Real.exp (-(1 / 2 : ℝ)) * ((1 : ℝ) / 2) ^ k / (Nat.factorial k : ℝ)) 1 := by
      have h := hsum_exp.mul_left (Real.exp (-(1 / 2 : ℝ)))
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
      simpa [mul_div_assoc] using h
    have hsumm_pois : Summable (fun k : ℕ => Real.exp (-(1 / 2 : ℝ)) * ((1 : ℝ) / 2) ^ k / (Nat.factorial k : ℝ)) :=
      hsum_pois.summable
    have hsumm_f : Summable (fun k : ℕ =>
        |randomTournamentProb 2 (fun ori => Z ori = k) -
          Real.exp (-(1 / 2 : ℝ)) * ((1 : ℝ) / 2) ^ k / (Nat.factorial k : ℝ)|) := by
      rw [← summable_nat_add_iff 2]
      refine (hsumm_pois.comp_injective (add_left_injective 2)).congr (fun k => ?_)
      change Real.exp (-(1 / 2 : ℝ)) * ((1 : ℝ) / 2) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) = _
      rw [hZge2 k, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    have hsumm_f1 : Summable (fun k : ℕ =>
        |randomTournamentProb 2 (fun ori => Z ori = k + 1) -
          Real.exp (-(1 / 2 : ℝ)) * ((1 : ℝ) / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)|) :=
      hsumm_f.comp_injective (add_left_injective 1)
    rw [hsumm_f.tsum_eq_zero_add, hsumm_f1.tsum_eq_zero_add]
    have htail : ∑' k : ℕ, |randomTournamentProb 2 (fun ori => Z ori = k + 1 + 1) -
        Real.exp (-(1 / 2 : ℝ)) * ((1 : ℝ) / 2) ^ (k + 1 + 1) / (Nat.factorial (k + 1 + 1) : ℝ)| =
        1 - (3 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)) := by
      have h1 : ∀ k : ℕ, |randomTournamentProb 2 (fun ori => Z ori = k + 1 + 1) -
          Real.exp (-(1 / 2 : ℝ)) * ((1 : ℝ) / 2) ^ (k + 1 + 1) / (Nat.factorial (k + 1 + 1) : ℝ)| =
          Real.exp (-(1 / 2 : ℝ)) * ((1 : ℝ) / 2) ^ (k + 2) / (Nat.factorial (k + 2) : ℝ) := by
        intro k
        have h' : k + 1 + 1 = k + 2 := by omega
        rw [h', hZge2 k, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
      simp_rw [h1]
      have h2 := hsum_pois.tsum_eq
      have hsumm_pois1 : Summable (fun k : ℕ =>
          Real.exp (-(1 / 2 : ℝ)) * ((1 : ℝ) / 2) ^ (k + 1) / (Nat.factorial (k + 1) : ℝ)) :=
        hsumm_pois.comp_injective (add_left_injective 1)
      rw [hsumm_pois.tsum_eq_zero_add, hsumm_pois1.tsum_eq_zero_add] at h2
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, zero_add,
        pow_one, Nat.factorial_one] at h2
      have h3 : (fun k : ℕ => Real.exp (-(1 / 2 : ℝ)) * ((1 : ℝ) / 2) ^ (k + 1 + 1) /
          (Nat.factorial (k + 1 + 1) : ℝ)) =
          (fun k : ℕ => Real.exp (-(1 / 2 : ℝ)) * ((1 : ℝ) / 2) ^ (k + 2) /
          (Nat.factorial (k + 2) : ℝ)) := rfl
      rw [h3] at h2
      linarith
    rw [htail, hZ0, hZ1]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
      pow_one, Nat.factorial_one]
    have hexp_ge : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [← Real.exp_nat_mul]; norm_num
        linarith [Real.exp_one_lt_d9]
      have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [Real.exp_neg, ← one_div]
      exact (one_div_le_one_div (by norm_num) (Real.exp_pos _)).mpr hle2
    have hexp_le1 : Real.exp (-(1 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]
    linarith

/-! ### 2. Asymmetric Permutation LLL (Harris–Srinivasan 2017) -/

/-- Exact probability of an event on `k` independent uniform permutations of `Fin n`. -/
def permProb (n k : ℕ) (E : (Fin k → Equiv.Perm (Fin n)) → Prop) : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / (Fintype.card (Fin k → Equiv.Perm (Fin n)) : ℝ)

/-- Canonical permutation event prescribed by a finite set `P` of triples `(i, x, y)` requiring
    `π i x = y` for every `(i, x, y) ∈ P`. -/
def permCanonicalEvent {n k : ℕ} (P : Finset (Fin k × Fin n × Fin n))
    (π : Fin k → Equiv.Perm (Fin n)) : Prop :=
  ∀ t ∈ P, π t.1 t.2.1 = t.2.2

/-- Two canonical permutation events conflict in the Harris–Srinivasan negative-dependency graph
    iff they share a domain element or a range element in some permutation coordinate `i`. -/
def permEventConflict {n k : ℕ} (P₁ P₂ : Finset (Fin k × Fin n × Fin n)) : Prop :=
  ∃ t₁ ∈ P₁, ∃ t₂ ∈ P₂, t₁.1 = t₂.1 ∧ (t₁.2.1 = t₂.2.1 ∨ t₁.2.2 = t₂.2.2)

/-- Closed neighborhood of canonical event `a` in the Harris–Srinivasan dependency graph. -/
def permClosedNhd {n k : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → Finset (Fin k × Fin n × Fin n)) (a : ι) : Finset ι :=
  Finset.univ.filter (fun b => b = a ∨ permEventConflict (P a) (P b))

/-- Closed-neighborhood mass `∑_{b ∈ N[a]} 2 Pr(B_b)` (corresponding to weights `x_b = 2 Pr(B_b)`). -/
def permClosedNhdMass {n k : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → Finset (Fin k × Fin n × Fin n)) (a : ι) : ℝ :=
  ∑ b ∈ permClosedNhd P a, 2 * permProb n k (permCanonicalEvent (P b))

/-- **Cited (Harris–Srinivasan 2017):** Asymmetric permutation Lovász local lemma.
    If a finite family of canonical permutation events `P a` on `k` independent uniform
    permutations of `Fin n` has closed-neighborhood mass `∑_{b ∈ N[a]} 2 Pr(B_b) ≤ 1/2`
    (equivalently `∑_{b ∈ N[a]} Pr(B_b) ≤ 1/4`, satisfying the LLL condition with weights
    `x_b = 2 Pr(B_b)`), then there exists a `k`-tuple of permutations avoiding every `P a`. -/
structure HarrisSrinivasanLLLInput where
  exists_avoiding :
    ∀ {n k : ℕ} {ι : Type*} [Fintype ι]
      (P : ι → Finset (Fin k × Fin n × Fin n)),
      (∀ a, permClosedNhdMass P a ≤ (1 : ℝ) / 2) →
      ∃ π : Fin k → Equiv.Perm (Fin n), ∀ a, ¬ permCanonicalEvent (P a) π

/-- Non-vacuity: when `ι` is empty, any tuple of identity permutations avoids all bad events. -/
theorem harrisSrinivasan_empty (n k : ℕ) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ a : Empty, ¬ permCanonicalEvent (∅ : Finset _) π :=
  ⟨fun _ => Equiv.refl _, fun a => a.elim⟩

/-- Nontrivial non-vacuity witness for `HarrisSrinivasanLLLInput`: at `n = 4, k = 1`, the
    single canonical event `π 0 0 = 0` has exact closed-neighborhood mass `2 · (1/4) = 1/2 ≤ 1/2`
    and is avoided by `Equiv.swap 0 1`. -/
theorem harrisSrinivasan_nontrivial_witness :
    let P : Fin 1 → Finset (Fin 1 × Fin 4 × Fin 4) := fun _ => {(0, 0, 0)}
    (∀ a, permClosedNhdMass P a ≤ (1 : ℝ) / 2) ∧
    ∃ π : Fin 1 → Equiv.Perm (Fin 4), ∀ a, ¬ permCanonicalEvent (P a) π := by
  intro P
  constructor
  · intro a
    have ha : a = 0 := Subsingleton.elim a 0
    subst ha
    have hnhd : permClosedNhd P 0 = {0} := by
      ext b; simp [permClosedNhd, Subsingleton.elim b 0]
    rw [permClosedNhdMass, hnhd, Finset.sum_singleton]
    unfold permProb
    have hcard_tot : Fintype.card (Fin 1 → Equiv.Perm (Fin 4)) = 24 := by decide
    have hcard_ev : (Finset.univ.filter (permCanonicalEvent (P 0))).card = 6 := by
      have : ∀ π : Fin 1 → Equiv.Perm (Fin 4),
          permCanonicalEvent (P 0) π ↔ π 0 0 = 0 := by
        intro π; simp [permCanonicalEvent, P]
      simp_rw [this]
      decide
    rw [hcard_ev, hcard_tot]
    norm_num
  · refine ⟨fun _ => Equiv.swap 0 1, fun a h => ?_⟩
    have h0 := h (0, 0, 0) (by simp [P])
    simp at h0

/-! ### 3. Weakly `(a, b)`-Self-Bounding Inequalities (Boucheron–Lugosi–Massart 2009, 2013) -/

/-- A function `f : TournamentBits n → ℝ` is weakly `(a, b)`-self-bounding with respect to
    the vertex-exposure blocks `X_v` (`1 ≤ v ≤ n-1`) and vertex-deletion comparison functions
    `f_v` depending only on edges not incident to `v`. -/
def IsWeaklySelfBoundingVertex (n : ℕ) (a b : ℝ) (f : TournamentBits n → ℝ)
    (fv : Fin n → TournamentBits n → ℝ) : Prop :=
  (∀ v ori₁ ori₂,
    (∀ e : { p : Fin n × Fin n // p.1 < p.2 }, e.1.1 ≠ v → e.1.2 ≠ v → ori₁ e = ori₂ e) →
    fv v ori₁ = fv v ori₂) ∧
  (∀ v ori, 0 ≤ f ori - fv v ori ∧ f ori - fv v ori ≤ 1) ∧
  (∀ ori, ∑ v : Fin n, (f ori - fv v ori) ^ 2 ≤ a * f ori + b)

/-- **Cited (Boucheron–Lugosi–Massart 2009, Thm. 1; 2013, Sec. 6.11):**
    Variance and exponential tail inequalities for weakly `(a, b)`-self-bounding functions
    on independent vertex blocks of `T_n`. -/
structure BoucheronLugosiMassartInput where
  /-- Asymmetric Efron–Stein variance bound: `Var(f) ≤ a E[f] + b`. -/
  var_le :
    ∀ {n : ℕ} {a b : ℝ} {f : TournamentBits n → ℝ} {fv : Fin n → TournamentBits n → ℝ},
      0 ≤ a → 0 ≤ b → IsWeaklySelfBoundingVertex n a b f fv →
      randomTournamentVar n f ≤ a * randomTournamentExpect n f + b
  /-- Upper tail for `a ≥ 0, b = 0`: `P(f ≥ μ + u) ≤ exp(-u² / (2 a μ + a u))`. -/
  upper_tail_b0 :
    ∀ {n : ℕ} {a : ℝ} {f : TournamentBits n → ℝ} {fv : Fin n → TournamentBits n → ℝ},
      0 < a → (∀ ori, 0 ≤ f ori) → IsWeaklySelfBoundingVertex n a 0 f fv →
      ∀ u : ℝ, 0 < u →
        let μ := randomTournamentExpect n f
        randomTournamentProb n (fun ori => f ori ≥ μ + u) ≤
          Real.exp (-(u ^ 2 / (2 * a * μ + a * u)))
  /-- Sub-Gaussian lower tail for `a ≥ 1/3, b = 0`: `P(f ≤ μ - u) ≤ exp(-u² / (2 a μ))`. -/
  lower_tail_b0 :
    ∀ {n : ℕ} {a : ℝ} {f : TournamentBits n → ℝ} {fv : Fin n → TournamentBits n → ℝ},
      (1 : ℝ) / 3 ≤ a → (∀ ori, 0 ≤ f ori) → IsWeaklySelfBoundingVertex n a 0 f fv →
      ∀ u : ℝ, 0 < u →
        let μ := randomTournamentExpect n f
        0 < μ →
        randomTournamentProb n (fun ori => f ori ≤ μ - u) ≤
          Real.exp (-(u ^ 2 / (2 * a * μ)))
  /-- Bernstein / sub-Gaussian tails at `a = 0` with drop scale `M > 0` and variance proxy `V > 0`. -/
  two_sided_tail_a0 :
    ∀ {n : ℕ} {M V : ℝ} {f : TournamentBits n → ℝ} {fv : Fin n → TournamentBits n → ℝ},
      0 < M → 0 < V →
      IsWeaklySelfBoundingVertex n 0 (V / M ^ 2) (fun ori => f ori / M) (fun v ori => fv v ori / M) →
      ∀ z : ℝ, 0 < z →
        let μ := randomTournamentExpect n f
        randomTournamentProb n (fun ori => |f ori - μ| > z) ≤
          Real.exp (-(z ^ 2 / (2 * V))) + Real.exp (-(z ^ 2 / (2 * V + (2 / 3 : ℝ) * M * z)))

/-- Non-vacuity: every constant function is weakly `(a, b)`-self-bounding for all `a, b ≥ 0`. -/
theorem isWeaklySelfBoundingVertex_const (n : ℕ) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) :
    IsWeaklySelfBoundingVertex n a b (fun _ => c) (fun _ _ => c) := by
  refine ⟨fun _ _ _ _ => rfl, fun _ _ => by simp, fun _ => ?_⟩
  simp only [sub_self, sq, mul_zero, Finset.sum_const_zero]
  nlinarith

/-! ### 4. Directed Brooks Theorem (Mohar 2010, Thm. 2.3; Harutyunyan–Mohar 2011, Thm. 2.1) -/

/-- **Cited (Mohar 2010, Thm. 2.3; Harutyunyan–Mohar 2011, Thm. 2.1):**
    Every oriented graph `G` with `max(Δ⁺(G), Δ⁻(G)) ≤ w` (`w ≥ 2`) has dichromatic number
    `χ→(G) ≤ w` (since bidirected odd cycles and bidirected complete graphs cannot occur
    in an oriented graph). -/
structure DirectedBrooksInput where
  dichromatic_le :
    ∀ {V : Type} [Fintype V] (G : DiGraph V) (w : ℕ),
      IsOriented G → 2 ≤ w → maxOutDeg G ≤ w → maxInDeg G ≤ w →
      dichromaticNumber G ≤ w

/-- Non-vacuity: the edgeless oriented graph on `V` has `χ→ ≤ 2` (in fact `≤ 1`). -/
theorem dichromatic_edgeless_le (V : Type*) [Fintype V] :
    dichromaticNumber (DiGraph.mk (fun _ _ : V => False) (fun _ h => h)) ≤ 1 := by
  apply Nat.sInf_le
  refine ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ => ⟨fun _ => 0, fun _ _ h => h.elim⟩⟩

/-! ### 5. ABGMM Regularity & RBG Zero-Pattern Counting (Alon et al. 2020) -/

/-- Number of off-diagonal unordered pairs `{u, v} ⊆ U` carrying a nonzero in a zero pattern `P`. -/
def patternPairCount {n : ℕ} (U : Finset (Fin n)) (P : Fin n → Fin n → Bool) : ℕ :=
  (U.powersetCard 2).filter (fun e => ∃ u ∈ e, ∃ v ∈ e, u ≠ v ∧ (P u v = true ∨ P v u = true))
    |>.card

/-- **Cited (Alon–Balla–Gishboliner–Mond–Mousset 2020, Lemmas 2.2, 2.4, 2.5 via
    Rónyai–Babai–Ganapathy 2001):**
    Any `n × n` matrix `M` over a field `F` of rank `≤ k` with nonzero diagonal contains
    a principal submatrix on some `U ⊆ Fin n` of order `n' ≥ n / k` with rank `k'`,
    `s' ≥ (n')² / (4 k')` nonzero entries, and zero pattern belonging to a family of size
    at most `C(n', k')² (n')^{20 k' s' / n'}` (independent of the tournament). -/
structure ABGMMInput where
  regular_submatrix_patterns :
    ∀ (n : ℕ) (F : Type*) [Field F] (k : ℕ), 1 ≤ n → 1 ≤ k →
      ∃ (Fam : (U : Finset (Fin n)) → (k' : ℕ) → (s' : ℕ) → Finset (Fin n → Fin n → Bool)),
        (∀ U k' s',
          ((Fam U k' s').card : ℝ) ≤
            ((Nat.choose U.card k' : ℝ) ^ 2) *
              ((U.card : ℝ) ^ ((20 * (k' : ℝ) * (s' : ℝ)) / (U.card : ℝ)))) ∧
        (∀ U k' s' (P : Fin n → Fin n → Bool), P ∈ Fam U k' s' →
          (∀ u ∈ U, P u u = true) ∧
          ((U ×ˢ U).filter (fun p => P p.1 p.2 = true)).card = s') ∧
        (∀ M : Matrix (Fin n) (Fin n) F,
          (∀ v, M v v ≠ 0) → M.rank ≤ k →
          ∃ U : Finset (Fin n), ∃ k' s' : ℕ,
            1 ≤ k' ∧ k' ≤ U.card ∧
            (k' : ℝ) / (U.card : ℝ) ≤ (k : ℝ) / (n : ℝ) ∧
            ((U.card : ℝ) ^ 2) / (4 * (k' : ℝ)) ≤ (s' : ℝ) ∧
            ∃ P ∈ Fam U k' s', ∀ u ∈ U, ∀ v ∈ U, P u v = decide (M u v ≠ 0))

/-- Non-vacuity: the pattern count bound `C(n', k')² (n')^{...}` is always nonnegative. -/
theorem abgmm_bound_nonneg (n' k' s' : ℕ) :
    (0 : ℝ) ≤ ((Nat.choose n' k' : ℝ) ^ 2) *
      ((n' : ℝ) ^ ((20 * (k' : ℝ) * (s' : ℝ)) / (n' : ℝ))) := by
  positivity

/-- Nontrivial non-vacuity witness for `ABGMMInput`: at `n = 1, k = 1` over any field `F`,
    the exact conclusion of `ABGMMInput.regular_submatrix_patterns` holds unconditionally. -/
theorem abgmm_nontrivial_witness (F : Type*) [Field F] :
    ∃ (Fam : (U : Finset (Fin 1)) → (k' : ℕ) → (s' : ℕ) → Finset (Fin 1 → Fin 1 → Bool)),
      (∀ U k' s',
        ((Fam U k' s').card : ℝ) ≤
          ((Nat.choose U.card k' : ℝ) ^ 2) *
            ((U.card : ℝ) ^ ((20 * (k' : ℝ) * (s' : ℝ)) / (U.card : ℝ)))) ∧
      (∀ U k' s' (P : Fin 1 → Fin 1 → Bool), P ∈ Fam U k' s' →
        (∀ u ∈ U, P u u = true) ∧
        ((U ×ˢ U).filter (fun p => P p.1 p.2 = true)).card = s') ∧
      (∀ M : Matrix (Fin 1) (Fin 1) F,
        (∀ v, M v v ≠ 0) → M.rank ≤ 1 →
        ∃ U : Finset (Fin 1), ∃ k' s' : ℕ,
          1 ≤ k' ∧ k' ≤ U.card ∧
          (k' : ℝ) / (U.card : ℝ) ≤ (1 : ℝ) / (1 : ℝ) ∧
          ((U.card : ℝ) ^ 2) / (4 * (k' : ℝ)) ≤ (s' : ℝ) ∧
          ∃ P ∈ Fam U k' s', ∀ u ∈ U, ∀ v ∈ U, P u v = decide (M u v ≠ 0)) := by
  let Fam : (U : Finset (Fin 1)) → ℕ → ℕ → Finset (Fin 1 → Fin 1 → Bool) :=
    fun U k' s' => if U = Finset.univ ∧ k' = 1 ∧ s' = 1 then {fun _ _ => true} else ∅
  refine ⟨Fam, ?_, ?_, ?_⟩
  · intro U k' s'
    dsimp [Fam]
    split_ifs with h
    · rcases h with ⟨rfl, rfl, rfl⟩
      simp
    · simp; exact abgmm_bound_nonneg U.card k' s'
  · intro U k' s' P hP
    dsimp [Fam] at hP
    split_ifs at hP with h
    · rcases h with ⟨rfl, rfl, rfl⟩
      rw [Finset.mem_singleton] at hP
      subst hP
      exact ⟨fun _ _ => rfl, by decide⟩
    · exact absurd hP (Finset.notMem_empty _)
  · intro M hdiag _
    refine ⟨Finset.univ, 1, 1, le_rfl, by decide, by norm_num, by norm_num,
      fun _ _ => true, ?_, ?_⟩
    · simp [Fam]
    · intro u _ v _
      have hu : u = 0 := Subsingleton.elim u 0
      have hv : v = 0 := Subsingleton.elim v 0
      subst hu; subst hv
      simp [hdiag 0]

/-! ### 6. Strassen Asymptotic Spectrum Theorem (Strassen 1988; Wigderson–Zuiddam 2026) -/

/-- Abstract commutative semiring equipped with a Strassen preorder (Strassen 1988, §2;
    Wigderson–Zuiddam 2026, Def. 2.7). -/
structure StrassenSemiring (S : Type*) [CommSemiring S] where
  le : S → S → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  add_le_add : ∀ a b c d, le a b → le c d → le (a + c) (b + d)
  mul_le_mul : ∀ a b c d, le a b → le c d → le (a * c) (b * d)
  natCast_le_iff : ∀ m n : ℕ, le (m : S) (n : S) ↔ m ≤ n
  archimedean : ∀ a : S, ∃ n : ℕ, le a (n : S)
  nonzero_ge_one : ∀ a : S, a ≠ 0 → le 1 a

/-- Asymptotic preorder `a ≲ b` in a Strassen semiring: `a^k ≤ x_k · b^k` with `x_k^{1/k} → 1`. -/
def StrassenAsympLe {S : Type*} [CommSemiring S] (R : StrassenSemiring S) (a b : S) : Prop :=
  ∃ x : ℕ → ℕ,
    (∀ k : ℕ, 1 ≤ k → R.le (a ^ k) ((x k : S) * b ^ k)) ∧
    Filter.Tendsto (fun k : ℕ => (x k : ℝ) ^ ((1 : ℝ) / (k : ℝ))) Filter.atTop (nhds 1)

/-- Element of the asymptotic spectrum `X(S)`: a `≤`-monotone semiring homomorphism `S → ℝ≥0`. -/
structure SpectralPoint {S : Type*} [CommSemiring S] (R : StrassenSemiring S) where
  toFun : S → ℝ
  nonneg : ∀ a, 0 ≤ toFun a
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  map_add : ∀ a b, toFun (a + b) = toFun a + toFun b
  map_mul : ∀ a b, toFun (a * b) = toFun a * toFun b
  mono : ∀ a b, R.le a b → toFun a ≤ toFun b

/-- **Cited (Strassen 1988, Thm. 2.3 & Cor. 2.6; Wigderson–Zuiddam 2026, Thm. 3.42):**
    For any Strassen semiring `R`, its asymptotic spectrum `X(R)` is nonempty, the infimum
    `inf_{φ ∈ X(R)} φ(a)` is attained (compactness), and `a ≲ b ↔ ∀ φ ∈ X(R), φ(a) ≤ φ(b)`. -/
structure StrassenSpectrumInput where
  nonempty : ∀ {S : Type} [CommSemiring S] (R : StrassenSemiring S), Nonempty (SpectralPoint R)
  attains_min : ∀ {S : Type} [CommSemiring S] (R : StrassenSemiring S) (a : S),
    ∃ φ₀ : SpectralPoint R, ∀ φ : SpectralPoint R, φ₀.toFun a ≤ φ.toFun a
  duality : ∀ {S : Type} [CommSemiring S] (R : StrassenSemiring S) (a b : S),
    StrassenAsympLe R a b ↔ ∀ φ : SpectralPoint R, φ.toFun a ≤ φ.toFun b

/-- Non-vacuity: `ℕ` itself is a Strassen semiring with the identity spectral point. -/
def natStrassenSemiring : StrassenSemiring ℕ where
  le := (· ≤ ·)
  le_refl := le_refl
  le_trans := fun _ _ _ => le_trans
  add_le_add := fun _ _ _ _ => Nat.add_le_add
  mul_le_mul := fun _ _ _ _ => Nat.mul_le_mul
  natCast_le_iff := fun _ _ => Iff.rfl
  archimedean := fun a => ⟨a, le_rfl⟩
  nonzero_ge_one := fun a ha => Nat.pos_of_ne_zero ha

def natSpectralPoint : SpectralPoint natStrassenSemiring where
  toFun := fun n => (n : ℝ)
  nonneg := fun n => Nat.cast_nonneg n
  map_zero := by simp
  map_one := by simp
  map_add := fun a b => Nat.cast_add a b
  map_mul := fun a b => Nat.cast_mul a b
  mono := fun _ _ h => Nat.cast_le.mpr h

/-! ### 7. Marton's `W₁` Transportation Inequality on `{0, 1}^N` (Marton 1986, 1996) -/

/-- **Cited (Marton 1986, 1996):** Sequential `W₁` transportation inequality on the uniform
    hypercube `TournamentBits n` (dimension `N = C(n, 2)`): for any nonempty event `A` of
    probability `α = P(A) > 0`, there exist `T₁, T₂ ∈ A` whose Hamming distance to `T₂^rev`
    satisfies `ψ(d_H(T₁, T₂^rev) / (2 N)) ≤ ln(1/α) / N`. -/
structure MartonTransportationInput where
  exists_close_pair :
    ∀ {n : ℕ} (hn : 2 ≤ n) (A : Finset (TournamentBits n)),
      A.Nonempty →
      let N : ℝ := (Fintype.card { p : Fin n × Fin n // p.1 < p.2 } : ℝ)
      let α : ℝ := (A.card : ℝ) / (Fintype.card (TournamentBits n) : ℝ)
      ∃ T₁ ∈ A, ∃ T₂ ∈ A,
        (tournamentHammingDist T₁ (revBits T₂) : ℝ) ≤ 2 * N ∧
        psiKL ((tournamentHammingDist T₁ (revBits T₂) : ℝ) / (2 * N)) ≤
          Real.log (1 / α) / N

/-- Non-vacuity: when `A = Finset.univ`, `α = 1`, `ln(1/α) = 0`, and picking `T₂ = revBits T₁`
    gives `d_H(T₁, revBits T₂) = 0` and `ψ(0) = 0 ≤ 0`. -/
theorem marton_univ_witness {n : ℕ} (hn : 2 ≤ n) :
    let N : ℝ := (Fintype.card { p : Fin n × Fin n // p.1 < p.2 } : ℝ)
    let α : ℝ := ((Finset.univ : Finset (TournamentBits n)).card : ℝ) /
      (Fintype.card (TournamentBits n) : ℝ)
    ∃ T₁ ∈ (Finset.univ : Finset (TournamentBits n)),
      ∃ T₂ ∈ (Finset.univ : Finset (TournamentBits n)),
        (tournamentHammingDist T₁ (revBits T₂) : ℝ) ≤ 2 * N ∧
        psiKL ((tournamentHammingDist T₁ (revBits T₂) : ℝ) / (2 * N)) ≤
          Real.log (1 / α) / N := by
  intro N α
  refine ⟨fun _ => true, Finset.mem_univ _, fun _ => false, Finset.mem_univ _, ?_, ?_⟩
  · have h0 : tournamentHammingDist (fun _ : { p : Fin n × Fin n // p.1 < p.2 } => true)
        (revBits (fun _ => false)) = 0 := by
      simp [tournamentHammingDist, revBits]
    rw [h0]
    positivity
  · have h0 : tournamentHammingDist (fun _ : { p : Fin n × Fin n // p.1 < p.2 } => true)
        (revBits (fun _ => false)) = 0 := by
      simp [tournamentHammingDist, revBits]
    have hα : α = 1 := by
      dsimp [α]
      exact div_self (by positivity)
    rw [h0, hα]
    have hpsi0 : psiKL 0 = 0 := by
      unfold psiKL
      have hhalf : Real.log ((1 : ℝ) / 2) = -Real.log 2 := by
        rw [one_div, Real.log_inv]
      ring_nf
      rw [hhalf]
      ring
    simp [hpsi0]

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
