import InfoTheory.PaperProofs.PartiallyAsynchronousMacSupport.Defs

/-!
# Cited Published Literature Inputs

Per Manuscript Standards §1.6, genuinely external published theorems cited in `main.tex`
are packaged here as explicit hypothesis structures (never global Lean `axiom` declarations):

1. `FarkasKoi2014Input`: Farkas & Kói (2014, *Kybernetika* 50(6):1003–1031; arXiv:1204.2447v3,
   Thm. 3 / Defs. 6, 8, 9) — finite-window totally asynchronous DM-MAC coding theorem with
   uninformed fixed-radius decoding, cited in Theorem 3(1).
2. `McDiarmid1989Input`: McDiarmid (1989, *LMS Lecture Note Ser.* 141:148–188) — bounded-differences
   concentration inequality on finite product probability spaces (also subsuming Hoeffding's
   inequality for sums of bounded independent random variables), cited in Theorem 1 (Appendix A)
   and Theorem 3(1).
-/

open scoped BigOperators
open InfoTheory

namespace InfoTheory.PaperProofs.PartiallyAsynchronousMac

/-! ### 1. Farkas–Kói (2014) Finite-Window Totally Asynchronous Coding Theorem -/

/-- Short-block window symbol at position `t ∈ Fin ((2 * L + 1) * m)` when a stream of
    `2 * L + 2` consecutive length-`m` codewords `msgs : Fin (2 * L + 2) → Fin M` is shifted
    by residue `r < m`: block `b` starts at `r + b * m` (with `b = 0` covering `[0, r)`
    and `b = L + 1` being the current block). -/
def fkWindowSym {X : Type*} {L m M : ℕ} (hm : 0 < m)
    (enc : Fin M → Fin m → X) (msgs : Fin (2 * L + 2) → Fin M)
    (r : Fin m) (t : Fin ((2 * L + 1) * m)) : X :=
  let shifted := t.val + (m - r.val)
  let blk := shifted / m
  let pos := shifted % m
  enc (msgs ⟨blk, by
    have hlt : shifted < (2 * L + 2) * m := by
      have ht := t.isLt
      have hr := r.isLt
      have : (2 * L + 2) * m = (2 * L + 1) * m + m := by ring
      omega
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)⟩)
    ⟨pos, Nat.mod_lt _ hm⟩

/-- Average decoding error of a fixed-radius `(2 L + 1) m`-window decoder for the center block
    (`blk = L + 1`, or `L` if `r = 0`) at short delay residues `(r₁, r₂) ∈ (Fin m)²`. -/
noncomputable def fkWindowAvgError {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) {L m M₁ M₂ : ℕ} (hm : 0 < m)
    (enc₁ : Fin M₁ → Fin m → X₁) (enc₂ : Fin M₂ → Fin m → X₂)
    (dec : (Fin ((2 * L + 1) * m) → Y) → Fin M₁ × Fin M₂)
    (r₁ r₂ : Fin m) : ℝ :=
  if M₁ = 0 ∨ M₂ = 0 then 0 else
    ((1 : ℝ) / (((M₁ * M₂ : ℕ) ^ (2 * L + 2) : ℕ) : ℝ)) *
      ∑ m₁s : Fin (2 * L + 2) → Fin M₁, ∑ m₂s : Fin (2 * L + 2) → Fin M₂,
        ∑ y : Fin ((2 * L + 1) * m) → Y,
          if dec y ≠ (m₁s ⟨L + 1, by omega⟩, m₂s ⟨L + 1, by omega⟩) then
            (W.power ((2 * L + 1) * m)).trans
              (fun t => (fkWindowSym hm enc₁ m₁s r₁ t, fkWindowSym hm enc₂ m₂s r₂ t)) y
          else 0

/-- **Cited input: Farkas & Kói (2014), finite-window totally asynchronous coding theorem.**
    For any finite DM-MAC `W`, any `(R₁, R₂) ∈ C_async(W)`, any error tolerance `ξ > 0`,
    any rate slack `δ_R > 0`, and any minimum blocklength `m₀ ≥ 1`, there exist a short
    blocklength `m ≥ m₀`, a fixed decoder radius `L ≥ 1`, message counts `M₁, M₂ ≥ 1`
    satisfying `(1/m) log₂ Mᵢ ≥ Rᵢ - δ_R` (with `Mᵢ = 1` when `Rᵢ = 0`), and a deterministic
    code `(enc₁, enc₂, dec)` whose uninformed `(2L+1)m`-window decoder achieves average error
    at most `ξ` simultaneously for all short delay residues `(r₁, r₂) ∈ (Fin m)²`. -/
structure FarkasKoi2014Input {X₁ X₂ Y : Type*} [Fintype X₁] [Fintype X₂] [Fintype Y]
    (W : MACChannel X₁ X₂ Y) : Prop where
  short_async_code :
    ∀ (R₁ R₂ : ℝ), (R₁, R₂) ∈ cAsync W →
    ∀ (ξ δ_R : ℝ), 0 < ξ → 0 < δ_R → ∀ (m₀ : ℕ) (hm₀ : 1 ≤ m₀),
      ∃ (m L M₁ M₂ : ℕ) (hm : m₀ ≤ m) (hL : 1 ≤ L) (hM₁ : 1 ≤ M₁) (hM₂ : 1 ≤ M₂)
        (enc₁ : Fin M₁ → Fin m → X₁) (enc₂ : Fin M₂ → Fin m → X₂)
        (dec : (Fin ((2 * L + 1) * m) → Y) → Fin M₁ × Fin M₂),
        (R₁ = 0 → M₁ = 1) ∧
        (R₂ = 0 → M₂ = 1) ∧
        (0 < R₁ → R₁ - δ_R ≤ log2 (M₁ : ℝ) / (m : ℝ)) ∧
        (0 < R₂ → R₂ - δ_R ≤ log2 (M₂ : ℝ) / (m : ℝ)) ∧
        ∀ (r₁ r₂ : Fin m),
          fkWindowAvgError W (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_trans hm₀ hm)) enc₁ enc₂ dec r₁ r₂ ≤ ξ

/-- Non-vacuity witness for `FarkasKoi2014Input` on the trivial `Unit` DM-MAC. -/
theorem farkasKoi2014Input_nonempty_unit :
    FarkasKoi2014Input
      ({ trans := fun _ _ => 1, nonneg := fun _ _ => zero_le_one, sum_one := fun _ => by simp } :
        MACChannel Unit Unit Unit) := by
  refine ⟨fun R₁ R₂ hR ξ δ_R hξ hδ m₀ hm₀ => ?_⟩
  let W0 : MACChannel Unit Unit Unit :=
    { trans := fun _ _ => 1, nonneg := fun _ _ => zero_le_one, sum_one := fun _ => by simp }
  -- On the Unit channel, every rate pair in cAsync is (0, 0).
  have hR0 : R₁ = 0 ∧ R₂ = 0 := by
    simp only [cAsync, Set.mem_iUnion] at hR
    obtain ⟨p, q, hp1, hp2, h1, h2, _⟩ := hR
    have hI1 : condMutualInfo ((W0.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))) = 0 := by
      dsimp only [condMutualInfo]
      have hz1 := InfoTheory.Bridge.shannonEntropy_eq_zero_of_card_le_one
        (((W0.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.1, t.2.2))) (by simp)
      have hz2 := InfoTheory.Bridge.shannonEntropy_eq_zero_of_card_le_one
        (((W0.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => (t.2.1, t.2.2))) (by simp)
      have hz3 := InfoTheory.Bridge.shannonEntropy_eq_zero_of_card_le_one
        ((W0.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))) (by simp)
      have hz4 := InfoTheory.Bridge.shannonEntropy_eq_zero_of_card_le_one
        (((W0.joint (p.prod q)).map (fun t => (t.1.1, t.2, t.1.2))).map (fun t => t.2.2)) (by simp)
      linarith
    have hI2 : condMutualInfo ((W0.joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))) = 0 := by
      dsimp only [condMutualInfo]
      have hz1 := InfoTheory.Bridge.shannonEntropy_eq_zero_of_card_le_one
        (((W0.joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.1, t.2.2))) (by simp)
      have hz2 := InfoTheory.Bridge.shannonEntropy_eq_zero_of_card_le_one
        (((W0.joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => (t.2.1, t.2.2))) (by simp)
      have hz3 := InfoTheory.Bridge.shannonEntropy_eq_zero_of_card_le_one
        ((W0.joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))) (by simp)
      have hz4 := InfoTheory.Bridge.shannonEntropy_eq_zero_of_card_le_one
        (((W0.joint (p.prod q)).map (fun t => (t.1.2, t.2, t.1.1))).map (fun t => t.2.2)) (by simp)
      linarith
    exact ⟨le_antisymm (hI1 ▸ h1) hp1, le_antisymm (hI2 ▸ h2) hp2⟩
  refine ⟨m₀, 1, 1, 1, le_rfl, le_rfl, le_rfl, le_rfl,
    fun _ _ => (), fun _ _ => (), fun _ => (0, 0),
    fun _ => rfl, fun _ => rfl, fun h => absurd hR0.1 h.ne', fun h => absurd hR0.2 h.ne',
    fun r₁ r₂ => ?_⟩
  unfold fkWindowAvgError
  simp [hξ.le]

/-! ### 2. McDiarmid (1989) Bounded-Differences Inequality on Finite Product Spaces -/

/-- Independent product probability distribution on a dependent finite tuple `∀ i : Fin N, α i`. -/
def piProdDist {N : ℕ} {α : Fin N → Type*} [∀ i, Fintype (α i)]
    (P : ∀ i : Fin N, ProbDist (α i)) : ProbDist (∀ i : Fin N, α i) where
  pmf := fun z => ∏ i : Fin N, (P i).pmf (z i)
  nonneg := fun z => Finset.prod_nonneg (fun i _ => (P i).nonneg (z i))
  sum_one := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one (fun i _ => (P i).sum_one)

/-- Expectation of a real-valued function under a finite probability distribution. -/
noncomputable def distExpect {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, P.pmf ω * f ω

/-- Probability of a decidable event under a finite probability distribution. -/
noncomputable def distProb {Ω : Type*} [Fintype Ω] (P : ProbDist Ω) (E : Ω → Prop)
    [DecidablePred E] : ℝ :=
  ∑ ω : Ω, if E ω then P.pmf ω else 0

/-- **Cited input: McDiarmid (1989), bounded-differences inequality** on finite product spaces.
    If `f : (∀ i : Fin N, α i) → ℝ` changes by at most `c i ≥ 0` when coordinate `i` is altered,
    and `S = ∑ i, (c i)^2 > 0`, then for any `t ≥ 0`,
    - `Pr[f(Z) - E[f(Z)] ≥ t] ≤ exp(-2 t² / S)`
    - `Pr[E[f(Z)] - f(Z) ≥ t] ≤ exp(-2 t² / S)`. -/
structure McDiarmid1989Input : Prop where
  upper_tail :
    ∀ {N : ℕ} {α : Fin N → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (P : ∀ i : Fin N, ProbDist (α i)) (f : (∀ i : Fin N, α i) → ℝ)
      (c : Fin N → ℝ) (_hc : ∀ i, 0 ≤ c i)
      (_hdiff : ∀ (i : Fin N) (z z' : ∀ j, α j), (∀ j ≠ i, z j = z' j) → |f z - f z'| ≤ c i)
      (t : ℝ) (_ht : 0 ≤ t) (_hS : 0 < ∑ i : Fin N, (c i) ^ 2),
      let μ := distExpect (piProdDist P) f
      @distProb _ _ (piProdDist P) (fun z => μ + t ≤ f z) (Classical.decPred _) ≤
        Real.exp (-2 * t ^ 2 / ∑ i : Fin N, (c i) ^ 2)
  lower_tail :
    ∀ {N : ℕ} {α : Fin N → Type} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
      (P : ∀ i : Fin N, ProbDist (α i)) (f : (∀ i : Fin N, α i) → ℝ)
      (c : Fin N → ℝ) (_hc : ∀ i, 0 ≤ c i)
      (_hdiff : ∀ (i : Fin N) (z z' : ∀ j, α j), (∀ j ≠ i, z j = z' j) → |f z - f z'| ≤ c i)
      (t : ℝ) (_ht : 0 ≤ t) (_hS : 0 < ∑ i : Fin N, (c i) ^ 2),
      let μ := distExpect (piProdDist P) f
      @distProb _ _ (piProdDist P) (fun z => f z ≤ μ - t) (Classical.decPred _) ≤
        Real.exp (-2 * t ^ 2 / ∑ i : Fin N, (c i) ^ 2)

end InfoTheory.PaperProofs.PartiallyAsynchronousMac
