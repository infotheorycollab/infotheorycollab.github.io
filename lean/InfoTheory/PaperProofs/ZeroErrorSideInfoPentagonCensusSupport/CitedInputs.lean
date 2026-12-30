import InfoTheory.Core.ZeroError
import InfoTheory.Known.ZeroError
import InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo

/-!
# Cited Literature Inputs for `zero-error-side-info-pentagon-census`

This module packages ONLY genuinely cited external published theorems that are explicitly
cited in `paper/zero-error-side-info-pentagon-census/main.tex` and `references.bib`:

1. `LovaszOrProduct` — L. Lovász, "On the Shannon capacity of a graph," *IEEE Trans. Inf.
   Theory*, vol. 25, no. 1, pp. 1–7, Jan. 1979, Theorem 7 (multiplicativity of `ϑ` under
   strong/co-normal products: `ϑ((G^{⊠ k})ᶜ) = ϑ(Gᶜ)^k`). Used only for the general-graph
   inequality `ϑ(Gᶜ) ≤ χ_∞(G)` in Lemma 1(c); all specific-graph lower bounds in Theorems 1–2
   are proved unconditionally from explicit PSD/orthonormal certificates without this input.

2. `MartonSimonyiInput` — K. Marton, "On the Shannon capacity of probabilistic graphs,"
   *J. Combin. Theory Ser. B*, vol. 57, no. 2, pp. 183–195, Mar. 1993; P. Vrana, "Probabilistic
   refinement of the asymptotic spectrum of graphs," *Combinatorica*, vol. 41, no. 6,
   pp. 873–904, Dec. 2021, Prop. 4.1 (existence, concavity, and continuity of fixed-composition
   probabilistic capacity `C(G, q)`); and G. Simonyi, "On Witsenhausen's zero-error rate for
   multiple sources," *Proc. IEEE Inf. Theory Workshop (ITW)*, Mar./Apr. 2003, pp. 120–123,
   Lemmas 1–3 (`R₀(G) = max_{q ∈ Δ(V)} (H(q) - C(G, q))`).

Both hypotheses are paired with proved non-vacuity witnesses (`lovaszOrProduct_unit`,
`martonSimonyiInput_unit`).
-/

open scoped BigOperators
open InfoTheory InfoTheory.Known

namespace InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus

/-- The exact type class `T_n(q) ⊆ V^n` of sequences whose empirical distribution equals `q`. -/
noncomputable def typeClass {V : Type*} [Fintype V] [DecidableEq V] (n : ℕ) (q : ProbDist V) :
    Finset (Fin n → V) := by
  classical
  exact Finset.univ.filter fun x =>
    ∀ v : V, ((Finset.univ.filter fun i : Fin n => x i = v).card : ℝ) = (n : ℝ) * q.pmf v

/-- Independence number restricted to an exact type class `T_n(q)` in `G^{⊠ n}`. -/
noncomputable def typeClassIndepNumber {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (n : ℕ) (q : ProbDist V) : ℕ :=
  sSup { m : ℕ | ∃ S : Finset (Fin n → V),
    S ⊆ typeClass n q ∧ IsIndepSet (strongPower G n) S ∧ S.card = m }

/-- **Cited Literature Input (Lovász 1979, Theorem 7):**
Multiplicativity of Lovász's theta function on complements of strong powers:
`ϑ((G^{⊠ k})ᶜ) = ϑ(Gᶜ)^k`. -/
def LovaszOrProduct (V : Type*) [Fintype V] : Prop :=
  ∀ (G : SimpleGraph V) (k : ℕ), lovaszTheta (strongPower G k)ᶜ = lovaszTheta Gᶜ ^ k

/-- Non-vacuity witness for `LovaszOrProduct`: holds unconditionally on `Unit`. -/
theorem lovaszOrProduct_unit : LovaszOrProduct Unit := by
  intro G k
  have h1 : ∀ (W : Type) [Fintype W] [Unique W] (H : SimpleGraph W), lovaszTheta H = 1 := by
    intro W _ _ H
    refine le_antisymm ?_ ?_
    · refine csInf_le (lovaszTheta_set_bddBelow H)
        ⟨1, fun _ _ => 1, fun _ => 1, ⟨fun _ => by simp, fun v w hvw _ =>
          absurd (Subsingleton.elim v w) hvw⟩, by simp, fun _ => by simp⟩
    · have := indepNumber_le_lovaszTheta H
      have h1' : (1 : ℝ) ≤ indepNumber H := by exact_mod_cast one_le_indepNumber H
      exact h1'.trans this
  letI : Unique (Fin k → Unit) := inferInstance
  rw [h1 (Fin k → Unit) (strongPower G k)ᶜ, h1 Unit Gᶜ, one_pow]

/-- **Cited Literature Input (Marton 1993; Simonyi 2003, Lemmas 1–3; Vrana 2021, Prop. 4.1):**
Fixed-composition (probabilistic) Shannon capacity `C(G, q)` for a finite graph `G` on `V`,
together with its published concavity, continuity, type-class characterization, and Simonyi's
variational identity `R₀(G) = max_{q ∈ Δ(V)} (H(q) - C(G, q))`. -/
structure MartonSimonyiInput (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] where
  /-- Fixed-composition probabilistic Shannon capacity `C(G, q)`. -/
  probCap : SimpleGraph V → ProbDist V → ℝ
  /-- Uniform finite-`n` type-class upper bound (via supermultiplicativity `I^k ⊆ T_{kn}(q)`):
  whenever `T_n(q)` is nonempty and `n ≥ 1`, `log₂ α(G^{⊠ n}[T_n(q)]) / n ≤ C(G, q)`. -/
  type_upper : ∀ (G : SimpleGraph V) (n : ℕ) (q : ProbDist V),
    0 < n → (typeClass n q).Nonempty →
      log2 (typeClassIndepNumber G n q : ℝ) / (n : ℝ) ≤ probCap G q
  /-- Asymptotic achievability on rational types: for any `q` with `(typeClass d q).Nonempty`
  (`d ≥ 1`) and any `ε > 0`, there is a multiple `k * d` (`k ≥ 1`) with
  `C(G, q) - ε ≤ log₂ α(G^{⊠ (k*d)}[T_{k*d}(q)]) / (k*d)`. -/
  type_lower : ∀ (G : SimpleGraph V) (d : ℕ) (q : ProbDist V),
    0 < d → (typeClass d q).Nonempty →
      ∀ ε > 0, ∃ k : ℕ, 0 < k ∧
        probCap G q - ε ≤ log2 (typeClassIndepNumber G (k * d) q : ℝ) / ((k * d : ℕ) : ℝ)
  /-- Concavity of `q ↦ C(G, q)` on the probability simplex `Δ(V)` (Marton 1993 / Vrana 2021). -/
  concave : ∀ (G : SimpleGraph V) (p q r : ProbDist V) (t : ℝ),
    0 ≤ t → t ≤ 1 →
    (∀ v, r.pmf v = (1 - t) * p.pmf v + t * q.pmf v) →
    (1 - t) * probCap G p + t * probCap G q ≤ probCap G r
  /-- Continuity of `q ↦ C(G, q)` on `Δ(V)` (Vrana 2021, Prop. 4.1). -/
  continuous : ∀ (G : SimpleGraph V) (q : ProbDist V) (ε : ℝ), 0 < ε →
    ∃ δ > 0, ∀ q' : ProbDist V, (∀ v, |q'.pmf v - q.pmf v| < δ) →
      |probCap G q' - probCap G q| < ε
  /-- Simonyi's type-class characterization (Simonyi 2003, Lemmas 1–3):
  `R₀(G) = max_{q ∈ Δ(V)} (H(q) - C(G, q))`, with attainment. -/
  simonyi_upper : ∀ (G : SimpleGraph V) (q : ProbDist V),
    shannonEntropy q - probCap G q ≤ witsenhausenRate G
  simonyi_attained : ∀ (G : SimpleGraph V),
    ∃ p : ProbDist V, shannonEntropy p - probCap G p = witsenhausenRate G

/-- Non-vacuity witness for `MartonSimonyiInput`: holds unconditionally on `Unit` with `C ≡ 0`. -/
noncomputable def martonSimonyiInput_unit : MartonSimonyiInput Unit where
  probCap _ _ := 0
  type_upper G n q hn _ := by
    have hcard : typeClassIndepNumber G n q ≤ 1 := by
      unfold typeClassIndepNumber
      refine csSup_le ⟨0, ∅, Finset.empty_subset _, fun _ h => by simp at h, rfl⟩ ?_
      rintro m ⟨S, -, -, rfl⟩
      exact (Finset.card_le_univ S).trans_eq (by simp)
    have hle : (typeClassIndepNumber G n q : ℝ) ≤ 1 := by exact_mod_cast hcard
    have hlog : log2 (typeClassIndepNumber G n q : ℝ) ≤ 0 := by
      unfold log2
      rcases Nat.eq_zero_or_pos (typeClassIndepNumber G n q) with h0 | hpos
      · simp [h0]
      · exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by positivity) hle)
          (Real.log_pos one_lt_two).le
    exact div_nonpos_of_nonpos_of_nonneg hlog (Nat.cast_nonneg n)
  type_lower G d q hd hne ε hε := by
    refine ⟨1, one_pos, ?_⟩
    obtain ⟨x, hx⟩ := hne
    have h1 : 1 ≤ typeClassIndepNumber G (1 * d) q := by
      rw [one_mul]
      refine le_csSup ⟨Fintype.card (Fin d → Unit), ?_⟩
        ⟨{x}, Finset.singleton_subset_iff.mpr hx, ?_, rfl⟩
      · rintro m ⟨S, -, -, rfl⟩; exact Finset.card_le_univ S
      · intro a ha b hb
        simp only [Finset.mem_singleton] at ha hb
        subst ha hb; exact (strongPower G d).irrefl
    have hlog : 0 ≤ log2 (typeClassIndepNumber G (1 * d) q : ℝ) := by
      unfold log2
      exact div_nonneg (Real.log_nonneg (by exact_mod_cast h1)) (Real.log_pos one_lt_two).le
    have hdiv : 0 ≤ log2 (typeClassIndepNumber G (1 * d) q : ℝ) / ((1 * d : ℕ) : ℝ) :=
      div_nonneg hlog (Nat.cast_nonneg _)
    linarith
  concave _ _ _ _ _ _ _ _ := by linarith
  continuous _ _ ε hε := ⟨1, one_pos, fun _ _ => by simpa using hε⟩
  simonyi_upper G q := by
    have hq : q.pmf () = 1 := by simpa using q.sum_one
    have hH : shannonEntropy q = 0 := by simp [shannonEntropy, hq, negPLogP, log2]
    have hR : witsenhausenRate G = 0 := by
      have hG : G = ⊥ := by
        ext a b
        have : a = b := Subsingleton.elim a b
        subst this
        simp [G.irrefl]
      rw [hG]
      exact InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo.witsenhausenRate_bot
    linarith
  simonyi_attained G := by
    refine ⟨⟨fun _ => 1, fun _ => zero_le_one, by simp⟩, ?_⟩
    have hH : shannonEntropy (⟨fun _ => 1, fun _ => zero_le_one, by simp⟩ : ProbDist Unit) = 0 := by
      simp [shannonEntropy, negPLogP, log2]
    have hR : witsenhausenRate G = 0 := by
      have hG : G = ⊥ := by
        ext a b
        have : a = b := Subsingleton.elim a b
        subst this
        simp [G.irrefl]
      rw [hG]
      exact InfoTheory.Known.Certificates.ZeroErrorSourceCodingSideInfo.witsenhausenRate_bot
    linarith

end InfoTheory.PaperProofs.ZeroErrorSideInfoPentagonCensus
