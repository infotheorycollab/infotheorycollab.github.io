import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.CodeHelpers
import InfoTheory.PaperProofs.SecureNetworkCodingWiretapSupport.SingleSinkFlow
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Proposition 1: Three-Sink `P_4` Source-Tap Separation (`C_s^w = C_s^p = 2/3 < U = 1`)

Formalizes Proposition 1 (`prop:p4`) and Appendix C (`app:p4-identity`) of
*Secure Network Coding for General Wiretap Collections*:
1. Explicit construction of the 3-sink `P_4` unit-capacity wiretap DAG `p4DAG`.
2. Exact 10-term Shannon-inequality identity `Σ₁₀` on any 5-variable polymatroid `h : Finset (Fin 5) → ℝ`.
3. Weak-secrecy converse `weakSecrecyCap p4DAG ≤ 2 / 3`.
4. Explicit blocklength-3 binary linear code achieving zero error and exact perfect secrecy
   `I(M; Y_Z) = 0` on all 3 taps, yielding `perfectSecrecyCap p4DAG ≥ 2 / 3`.
5. Combined separation `weakSecrecyCap p4DAG = 2 / 3` and `perfectSecrecyCap p4DAG = 2 / 3`.
-/

open scoped BigOperators
open Filter Topology

namespace InfoTheory.PaperProofs.SecureNetworkCodingWiretap

open InfoTheory InfoTheory.Bridge

/-! ### 1. The 3-Sink `P_4` Wiretap DAG -/

/-- The `P_4` wiretap DAG: source `0`, relays `1..4` (`p₁..p₄`), sinks `5, 6, 7` (`t₁₂, t₂₃, t₃₄`),
10 edges (`0..3` from `s` to `p₁..p₄`, `4..9` from relays to sinks), and wiretap collection
`{{0, 2}, {0, 3}, {1, 3}}`. -/
def p4DAG : WiretapDAG where
  numV := 8
  numE := 10
  tail := fun e => match e.1 with
    | 0 => ⟨0, by decide⟩ | 1 => ⟨0, by decide⟩ | 2 => ⟨0, by decide⟩ | 3 => ⟨0, by decide⟩
    | 4 => ⟨1, by decide⟩ | 5 => ⟨2, by decide⟩
    | 6 => ⟨2, by decide⟩ | 7 => ⟨3, by decide⟩
    | 8 => ⟨3, by decide⟩ | _ => ⟨4, by decide⟩
  head := fun e => match e.1 with
    | 0 => ⟨1, by decide⟩ | 1 => ⟨2, by decide⟩ | 2 => ⟨3, by decide⟩ | 3 => ⟨4, by decide⟩
    | 4 => ⟨5, by decide⟩ | 5 => ⟨5, by decide⟩
    | 6 => ⟨6, by decide⟩ | 7 => ⟨6, by decide⟩
    | 8 => ⟨7, by decide⟩ | _ => ⟨7, by decide⟩
  source := ⟨0, by decide⟩
  sinks := {⟨5, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
  wiretaps := {{⟨0, by decide⟩, ⟨2, by decide⟩}, {⟨0, by decide⟩, ⟨3, by decide⟩}, {⟨1, by decide⟩, ⟨3, by decide⟩}}
  topoOrd := fun v => match v.1 with
    | 0 => 0
    | 1 | 2 | 3 | 4 => 1
    | _ => 2
  acyclic := fun e => by fin_cases e <;> decide
  sinks_nonempty := ⟨⟨5, by decide⟩, by simp⟩
  source_not_sink := by decide
  wiretaps_nonempty := ⟨{⟨0, by decide⟩, ⟨2, by decide⟩}, by simp⟩

/-! ### 2. Exact 10-Term Shannon Identity `Σ₁₀` (Appendix C) -/

/-- Left-hand side of equation (15) in `main.tex` on `h : Finset (Fin 5) → ℝ`
where `0 = S`, `1 = X₁`, `2 = X₂`, `3 = X₃`, `4 = X₄`. -/
def p4IdentityLHS (h : Finset (Fin 5) → ℝ) : ℝ :=
  h {2} + h {3} - 3 * h {0}
  + (h {0, 1, 2} - h {1, 2}) + (h {0, 2, 3} - h {2, 3}) + (h {0, 3, 4} - h {3, 4})
  + (h {0} + h {1, 3} - h {0, 1, 3}) + (h {0} + h {1, 4} - h {0, 1, 4})
  + (h {0} + h {2, 4} - h {0, 2, 4})

/-- Right-hand side `Σ₁₀`: unweighted sum of 10 nonnegative Shannon information measures. -/
def p4Sigma10 (h : Finset (Fin 5) → ℝ) : ℝ :=
  (h {0, 1, 2, 3, 4} - h {0, 1, 3, 4}) +
  (h {0, 1, 2, 3, 4} - h {0, 1, 2, 4}) +
  (h {0, 3, 4} + h {1, 3, 4} - h {0, 1, 3, 4} - h {3, 4}) +
  (h {0, 2} + h {2, 4} - h {0, 2, 4} - h {2}) +
  (h {1} + h {2} - h {1, 2}) +
  (h {0, 1, 2} + h {0, 2, 3} - h {0, 1, 2, 3} - h {0, 2}) +
  (h {2} + h {3} - h {2, 3}) +
  (h {0, 1, 2, 4} + h {0, 1, 3, 4} - h {0, 1, 2, 3, 4} - h {0, 1, 4}) +
  (h {0, 1, 2, 3} + h {0, 1, 3, 4} - h {0, 1, 2, 3, 4} - h {0, 1, 3}) +
  (h {1, 3} + h {1, 4} - h {1, 3, 4} - h {1})

/-- Exact algebraic identity `p4IdentityLHS h = p4Sigma10 h` for ANY `h : Finset (Fin 5) → ℝ`. -/
theorem p4_shannon_identity (h : Finset (Fin 5) → ℝ) :
    p4IdentityLHS h = p4Sigma10 h := by
  unfold p4IdentityLHS p4Sigma10
  ring

/-- Nonnegativity `0 ≤ p4Sigma10 h` for every 5-variable polymatroid `h`. -/
theorem p4Sigma10_nonneg {h : Finset (Fin 5) → ℝ} (hp : IsPolymatroid 5 h) :
    0 ≤ p4Sigma10 h := by
  have h1 : h {0, 1, 3, 4} ≤ h {0, 1, 2, 3, 4} := hp.2.1 _ _ (by decide)
  have h2 : h {0, 1, 2, 4} ≤ h {0, 1, 2, 3, 4} := hp.2.1 _ _ (by decide)
  have h3 : h {0, 1, 3, 4} + h {3, 4} ≤ h {0, 3, 4} + h {1, 3, 4} := by
    have := hp.2.2 {0, 3, 4} {1, 3, 4}
    have hu : ({0, 3, 4} : Finset (Fin 5)) ∪ {1, 3, 4} = {0, 1, 3, 4} := by decide
    have hi : ({0, 3, 4} : Finset (Fin 5)) ∩ {1, 3, 4} = {3, 4} := by decide
    rwa [hu, hi] at this
  have h4 : h {0, 2, 4} + h {2} ≤ h {0, 2} + h {2, 4} := by
    have := hp.2.2 {0, 2} {2, 4}
    have hu : ({0, 2} : Finset (Fin 5)) ∪ {2, 4} = {0, 2, 4} := by decide
    have hi : ({0, 2} : Finset (Fin 5)) ∩ {2, 4} = {2} := by decide
    rwa [hu, hi] at this
  have h5 : h {1, 2} ≤ h {1} + h {2} := by
    have := hp.2.2 {1} {2}
    have hu : ({1} : Finset (Fin 5)) ∪ {2} = {1, 2} := by decide
    have hi : ({1} : Finset (Fin 5)) ∩ {2} = ∅ := by decide
    rw [hu, hi, hp.1, add_zero] at this; exact this
  have h6 : h {0, 1, 2, 3} + h {0, 2} ≤ h {0, 1, 2} + h {0, 2, 3} := by
    have := hp.2.2 {0, 1, 2} {0, 2, 3}
    have hu : ({0, 1, 2} : Finset (Fin 5)) ∪ {0, 2, 3} = {0, 1, 2, 3} := by decide
    have hi : ({0, 1, 2} : Finset (Fin 5)) ∩ {0, 2, 3} = {0, 2} := by decide
    rwa [hu, hi] at this
  have h7 : h {2, 3} ≤ h {2} + h {3} := by
    have := hp.2.2 {2} {3}
    have hu : ({2} : Finset (Fin 5)) ∪ {3} = {2, 3} := by decide
    have hi : ({2} : Finset (Fin 5)) ∩ {3} = ∅ := by decide
    rw [hu, hi, hp.1, add_zero] at this; exact this
  have h8 : h {0, 1, 2, 3, 4} + h {0, 1, 4} ≤ h {0, 1, 2, 4} + h {0, 1, 3, 4} := by
    have := hp.2.2 {0, 1, 2, 4} {0, 1, 3, 4}
    have hu : ({0, 1, 2, 4} : Finset (Fin 5)) ∪ {0, 1, 3, 4} = {0, 1, 2, 3, 4} := by decide
    have hi : ({0, 1, 2, 4} : Finset (Fin 5)) ∩ {0, 1, 3, 4} = {0, 1, 4} := by decide
    rwa [hu, hi] at this
  have h9 : h {0, 1, 2, 3, 4} + h {0, 1, 3} ≤ h {0, 1, 2, 3} + h {0, 1, 3, 4} := by
    have := hp.2.2 {0, 1, 2, 3} {0, 1, 3, 4}
    have hu : ({0, 1, 2, 3} : Finset (Fin 5)) ∪ {0, 1, 3, 4} = {0, 1, 2, 3, 4} := by decide
    have hi : ({0, 1, 2, 3} : Finset (Fin 5)) ∩ {0, 1, 3, 4} = {0, 1, 3} := by decide
    rwa [hu, hi] at this
  have h10 : h {1, 3, 4} + h {1} ≤ h {1, 3} + h {1, 4} := by
    have := hp.2.2 {1, 3} {1, 4}
    have hu : ({1, 3} : Finset (Fin 5)) ∪ {1, 4} = {1, 3, 4} := by decide
    have hi : ({1, 3} : Finset (Fin 5)) ∩ {1, 4} = {1} := by decide
    rwa [hu, hi] at this
  unfold p4Sigma10
  linarith

/-! ### 3. Weak-Secrecy Converse (`C_s^w(p4DAG) ≤ 2/3`) -/

private lemma p4_probDist_map_comp {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist α) (f : α → β) (g : β → γ) :
    (P.map f).map g = P.map (g ∘ f) := by
  classical
  ext z; simp only [ProbDist.map]
  trans (∑ b : β, ∑ a : α, if g b = z ∧ f a = b then P.pmf a else 0)
  · refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : g b = z
    · rw [if_pos hb]; refine Finset.sum_congr rfl fun a _ => by by_cases ha : f a = b <;> simp [ha, hb]
    · rw [if_neg hb]; symm; exact Finset.sum_eq_zero fun a _ => by simp [hb]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · by_cases h : g (f a) = z <;> simp [h]
  · intro b _ hb; rw [if_neg (fun h => hb h.2.symm)]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma p4_probDist_map_id {α : Type*} [Fintype α] (P : ProbDist α) :
    P.map id = P := by
  classical
  ext x; simp only [ProbDist.map, id_eq]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; rw [if_neg hy]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma p4_probDist_fst_eq_map {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) : P.fst = P.map Prod.fst := by
  classical
  ext a; simp only [ProbDist.fst, ProbDist.map]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; exact Finset.sum_eq_zero fun _ _ => if_neg ha'
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma p4_probDist_snd_eq_map {α β : Type*} [Fintype α] [Fintype β]
    (P : ProbDist (α × β)) : P.snd = P.map Prod.snd := by
  classical
  ext b; simp only [ProbDist.snd, ProbDist.map]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; exact Finset.sum_eq_zero fun _ _ => if_neg hb'
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Helper: entropy of a deterministic function `(X, f(Y))` equals `H(X, Y)` when `g(Y)` is a
function of `Y`, so `H(M | Y) ≤ H(M | g(Y))` (data processing for conditional entropy). -/
lemma condEntropy_le_of_map_snd {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : ProbDist (α × β)) (g : β → γ) :
    condEntropy P ≤ condEntropy (P.map (fun p => (p.1, g p.2))) := by
  classical
  let Q : ProbDist (α × β × γ) := P.map (fun p => (p.1, p.2, g p.2))
  have hcmi : 0 ≤ condMutualInfo Q := condMutualInfo_nonneg Q
  unfold condMutualInfo at hcmi
  dsimp only at hcmi
  have hQ_eq : shannonEntropy Q = shannonEntropy P := by
    have h1 : shannonEntropy Q ≤ shannonEntropy P := shannonEntropy_map_le _ P
    have h2 : shannonEntropy P ≤ shannonEntropy Q := by
      have hcomp : Q.map (fun t => (t.1, t.2.1)) = P := by
        simp only [Q, p4_probDist_map_comp]; exact p4_probDist_map_id P
      have hle := shannonEntropy_map_le (fun t : α × β × γ => (t.1, t.2.1)) Q
      rwa [hcomp] at hle
    linarith
  have hPyz : shannonEntropy (Q.map (fun t => (t.2.1, t.2.2))) = shannonEntropy P.snd := by
    have hcomp1 : Q.map (fun t => (t.2.1, t.2.2)) = P.snd.map (fun b => (b, g b)) := by
      simp only [Q, p4_probDist_map_comp, p4_probDist_snd_eq_map]; rfl
    rw [hcomp1]
    have hle1 := shannonEntropy_map_le (fun b => (b, g b)) P.snd
    have hle2 : shannonEntropy P.snd ≤ shannonEntropy (P.snd.map (fun b => (b, g b))) := by
      have hback : (P.snd.map (fun b => (b, g b))).map Prod.fst = P.snd := by
        rw [p4_probDist_map_comp]; exact p4_probDist_map_id P.snd
      have hle := shannonEntropy_map_le Prod.fst (P.snd.map (fun b => (b, g b)))
      rwa [hback] at hle
    linarith
  have hPxz : Q.map (fun t => (t.1, t.2.2)) = P.map (fun p => (p.1, g p.2)) := by
    simp only [Q, p4_probDist_map_comp]; rfl
  have hPz : Q.map (fun t => t.2.2) = (P.map (fun p => (p.1, g p.2))).snd := by
    simp only [Q, p4_probDist_map_comp, p4_probDist_snd_eq_map]; rfl
  rw [hQ_eq, hPyz, hPxz, hPz] at hcmi
  unfold condEntropy
  linarith

private abbrev p4Alpha (n K : ℕ) (i : Fin 5) : Type :=
  Fin.cases (motive := fun _ => Type) (Fin K) (fun _ => Fin n → Bool) i

private instance (n K : ℕ) (i : Fin 5) : Fintype (p4Alpha n K i) :=
  Fin.cases (motive := fun i => Fintype (p4Alpha n K i))
    (inferInstanceAs (Fintype (Fin K))) (fun _ => inferInstanceAs (Fintype (Fin n → Bool))) i

/-- Single-code inequality for `p4DAG`:
`3 * log₂ K - 2 * n ≤ 3 + (P_e(t₁₂) + P_e(t₂₃) + P_e(t₃₄)) * log₂ K + ∑_{Z ∈ Z} I(M; Y_Z)`. -/
theorem p4_single_code_bound {n K : ℕ} (c : WiretapCode p4DAG n K) :
    3 * log2 (K : ℝ) - 2 * (n : ℝ) ≤
      3 + (c.sinkErrorProb ⟨5, by decide⟩ (by decide) +
           c.sinkErrorProb ⟨6, by decide⟩ (by decide) +
           c.sinkErrorProb ⟨7, by decide⟩ (by decide)) * log2 (K : ℝ) +
      c.wiretapLeakage {⟨0, by decide⟩, ⟨2, by decide⟩} +
      c.wiretapLeakage {⟨0, by decide⟩, ⟨3, by decide⟩} +
      c.wiretapLeakage {⟨1, by decide⟩, ⟨3, by decide⟩} := by
  let toTuple : Fin K × Fin c.numRand → (∀ i : Fin 5, p4Alpha n K i) := fun p i =>
    Fin.cases (motive := fun i => p4Alpha n K i) p.1
      (fun j => c.evalEdge p.1 p.2 ⟨j.1, lt_trans j.2 (by decide)⟩) i
  let P5 : ProbDist (∀ i : Fin 5, p4Alpha n K i) := c.inputDist.map toTuple
  let h : Finset (Fin 5) → ℝ := subsetEntropy P5
  have hp : IsPolymatroid 5 h := subsetEntropy_isPolymatroid P5
  have hnn : 0 ≤ p4IdentityLHS h := by
    rw [p4_shannon_identity]; exact p4Sigma10_nonneg hp
  -- Helper: h S = shannonEntropy (c.inputDist.map (fun p (i : S) => toTuple p i.1))
  have hh_eq : ∀ S : Finset (Fin 5), h S =
      shannonEntropy (c.inputDist.map (fun p (i : S) => toTuple p i.1)) := by
    intro S
    unfold h subsetEntropy P5
    rw [p4_probDist_map_comp]; rfl
  -- 1. h {0} = log2 K
  have h0_eq : h {0} = log2 (K : ℝ) := by
    rw [hh_eq {0}]
    let e0 : ((i : ({0} : Finset (Fin 5))) → p4Alpha n K i.1) ≃ Fin K :=
      { toFun := fun f => f ⟨0, by simp⟩
        invFun := fun m ⟨i, hi⟩ => by
          have : i = 0 := Finset.mem_singleton.mp hi
          subst this; exact m
        left_inv := fun f => by
          funext ⟨i, hi⟩; have : i = 0 := Finset.mem_singleton.mp hi; subst this; rfl
        right_inv := fun _ => rfl }
    have hmap : (c.inputDist.map (fun p (i : ({0} : Finset (Fin 5))) => toTuple p i.1)).map e0 =
        (c.sinkJointDist ⟨5, by decide⟩).fst := by
      rw [p4_probDist_map_comp, WiretapCode.sinkJointDist, p4_probDist_fst_eq_map, p4_probDist_map_comp]
      rfl
    rw [← shannonEntropy_map_equiv e0, hmap, sinkJointDist_fst_entropy]
  -- 2. h {2} ≤ n and h {3} ≤ n
  have hedge_le : ∀ j : Fin 4, h {j.succ} ≤ (n : ℝ) := by
    intro j
    rw [hh_eq {j.succ}]
    haveI : Nonempty ((i : ({j.succ} : Finset (Fin 5))) → p4Alpha n K i.1) :=
      ⟨fun ⟨i, hi⟩ => (Finset.mem_singleton.mp hi).symm ▸ (fun _ => false : Fin n → Bool)⟩
    have hle := shannonEntropy_le_log2_card (c.inputDist.map (fun p (i : ({j.succ} : Finset (Fin 5))) => toTuple p i.1))
    have hcard : Fintype.card ((i : ({j.succ} : Finset (Fin 5))) → p4Alpha n K i.1) = 2 ^ n := by
      let ej : ((i : ({j.succ} : Finset (Fin 5))) → p4Alpha n K i.1) ≃ (Fin n → Bool) :=
        { toFun := fun f => f ⟨j.succ, by simp⟩
          invFun := fun x ⟨i, hi⟩ => by
            have : i = j.succ := Finset.mem_singleton.mp hi; subst this; exact x
          left_inv := fun f => by
            funext ⟨i, hi⟩; have : i = j.succ := Finset.mem_singleton.mp hi; subst this; rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr ej]; simp
    rw [hcard] at hle
    have hlog : log2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
      unfold log2; push_cast; rw [Real.log_pow]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp
    linarith
  have h2_le : h {2} ≤ (n : ℝ) := hedge_le 1
  have h3_le : h {3} ≤ (n : ℝ) := hedge_le 2
  -- Helper: for any two distinct jA, jB : Fin 4 (edges eA = jA, eB = jB),
  -- relate h {0, jA.succ, jB.succ} - h {jA.succ, jB.succ} to condEntropy of (M, (Y_{eA}, Y_{eB}))
  -- and h {0} + h {jA.succ, jB.succ} - h {0, jA.succ, jB.succ} to mutualInfo of (M, (Y_{eA}, Y_{eB}))
  have hpair_eq : ∀ (jA jB : Fin 4), jA ≠ jB →
      let eA : Fin p4DAG.numE := ⟨jA.1, lt_trans jA.2 (by decide)⟩
      let eB : Fin p4DAG.numE := ⟨jB.1, lt_trans jB.2 (by decide)⟩
      let Ppair : ProbDist (Fin K × ((Fin n → Bool) × (Fin n → Bool))) :=
        c.inputDist.map (fun p => (p.1, (c.evalEdge p.1 p.2 eA, c.evalEdge p.1 p.2 eB)))
      h {0, jA.succ, jB.succ} - h {jA.succ, jB.succ} = condEntropy Ppair ∧
      h {0} + h {jA.succ, jB.succ} - h {0, jA.succ, jB.succ} = mutualInfo Ppair := by
    intro jA jB hjAB eA eB Ppair
    have hiA0 : jA.succ ≠ 0 := Fin.succ_ne_zero jA
    have hiB0 : jB.succ ≠ 0 := Fin.succ_ne_zero jB
    have hiAB : jA.succ ≠ jB.succ := fun h => hjAB (Fin.succ_injective _ h)
    have htriple : h {0, jA.succ, jB.succ} = shannonEntropy Ppair := by
      rw [hh_eq {0, jA.succ, jB.succ}]
      let e3 : ((i : ({0, jA.succ, jB.succ} : Finset (Fin 5))) → p4Alpha n K i.1) ≃
          (Fin K × ((Fin n → Bool) × (Fin n → Bool))) :=
        { toFun := fun f => (f ⟨0, by simp⟩, (f ⟨jA.succ, by simp⟩, f ⟨jB.succ, by simp⟩))
          invFun := fun q ⟨i, hi⟩ =>
            if h0 : i = 0 then h0.symm ▸ q.1
            else if h1 : i = jA.succ then h1.symm ▸ q.2.1
            else if h2 : i = jB.succ then h2.symm ▸ q.2.2
            else absurd hi (by simp [h0, h1, h2])
          left_inv := fun f => by
            funext ⟨i, hi⟩
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · simp only [dif_pos rfl]; rfl
            · rcases Finset.mem_insert.mp hi' with rfl | hi''
              · simp only [dif_neg hiA0, dif_pos rfl]; rfl
              · have hiB : i = jB.succ := Finset.mem_singleton.mp hi''
                subst hiB; simp only [dif_neg hiB0, dif_neg hiAB.symm, dif_pos rfl]; rfl
          right_inv := fun ⟨m, (yA, yB)⟩ => by
            dsimp only
            simp [hiA0, hiB0, hiAB.symm] }
      have hmap : (c.inputDist.map (fun p (i : ({0, jA.succ, jB.succ} : Finset (Fin 5))) => toTuple p i.1)).map e3 = Ppair := by
        rw [p4_probDist_map_comp]; rfl
      rw [← shannonEntropy_map_equiv e3, hmap]
    have hduo : h {jA.succ, jB.succ} = shannonEntropy Ppair.snd := by
      rw [hh_eq {jA.succ, jB.succ}]
      let e2 : ((i : ({jA.succ, jB.succ} : Finset (Fin 5))) → p4Alpha n K i.1) ≃ ((Fin n → Bool) × (Fin n → Bool)) :=
        { toFun := fun f => (f ⟨jA.succ, by simp⟩, f ⟨jB.succ, by simp⟩)
          invFun := fun q ⟨i, hi⟩ =>
            if h1 : i = jA.succ then h1.symm ▸ q.1
            else if h2 : i = jB.succ then h2.symm ▸ q.2
            else absurd hi (by simp [h1, h2])
          left_inv := fun f => by
            funext ⟨i, hi⟩
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · simp only [dif_pos rfl]; rfl
            · have hiB : i = jB.succ := Finset.mem_singleton.mp hi'
              subst hiB; simp only [dif_neg hiAB.symm, dif_pos rfl]; rfl
          right_inv := fun ⟨yA, yB⟩ => by
            dsimp only
            simp [hiAB.symm] }
      have hmap : (c.inputDist.map (fun p (i : ({jA.succ, jB.succ} : Finset (Fin 5))) => toTuple p i.1)).map e2 = Ppair.snd := by
        rw [p4_probDist_map_comp, p4_probDist_snd_eq_map, p4_probDist_map_comp]; rfl
      rw [← shannonEntropy_map_equiv e2, hmap]
    have hfst : h {0} = shannonEntropy Ppair.fst := by
      rw [h0_eq, ← sinkJointDist_fst_entropy c ⟨5, by decide⟩]
      congr 1
      rw [WiretapCode.sinkJointDist, p4_probDist_fst_eq_map, p4_probDist_fst_eq_map,
        p4_probDist_map_comp, p4_probDist_map_comp]; rfl
    exact ⟨by unfold condEntropy; linarith, by unfold mutualInfo; linarith⟩
  -- 3. Bound the 3 sink conditional entropies via data processing + Fano
  have hsink_bound : ∀ (jA jB : Fin 4) (t : Fin p4DAG.numV) (ht : t ∈ p4DAG.sinks),
      jA ≠ jB →
      (∃ g : ((Fin n → Bool) × (Fin n → Bool)) → ({ e : Fin p4DAG.numE // e ∈ p4DAG.inEdges t } → (Fin n → Bool)),
        ∀ p : Fin K × Fin c.numRand, g (c.evalEdge p.1 p.2 ⟨jA.1, lt_trans jA.2 (by decide)⟩, c.evalEdge p.1 p.2 ⟨jB.1, lt_trans jB.2 (by decide)⟩) =
          fun e => c.evalEdge p.1 p.2 e.1) →
      h {0, jA.succ, jB.succ} - h {jA.succ, jB.succ} ≤ 1 + c.sinkErrorProb t ht * log2 (K : ℝ) := by
    intro jA jB t ht hjAB ⟨g, hg⟩
    have hpe := (hpair_eq jA jB hjAB).1
    rw [hpe]
    have hdp := condEntropy_le_of_map_snd
      (c.inputDist.map (fun p => (p.1, (c.evalEdge p.1 p.2 ⟨jA.1, lt_trans jA.2 (by decide)⟩, c.evalEdge p.1 p.2 ⟨jB.1, lt_trans jB.2 (by decide)⟩)))) g
    have hmap_eq : (c.inputDist.map (fun p => (p.1, (c.evalEdge p.1 p.2 ⟨jA.1, lt_trans jA.2 (by decide)⟩, c.evalEdge p.1 p.2 ⟨jB.1, lt_trans jB.2 (by decide)⟩)))).map
        (fun q => (q.1, g q.2)) = c.sinkJointDist t := by
      rw [p4_probDist_map_comp, WiretapCode.sinkJointDist]
      congr 1; funext p; simp only [Function.comp_apply, hg p]
    rw [hmap_eq] at hdp
    exact le_trans hdp (wiretapCode_fano c t ht)
  -- Helper to extract relay function on single-input relay nodes p₁..p₄
  have hrelay_det : ∀ (eIn eOut : Fin p4DAG.numE),
      p4DAG.tail eOut ≠ p4DAG.source →
      (∀ e' : Fin p4DAG.numE, p4DAG.head e' = p4DAG.tail eOut → e' = eIn) →
      ∃ f : (Fin n → Bool) → (Fin n → Bool),
        ∀ m r, c.evalEdge m r eOut = f (c.evalEdge m r eIn) := by
    intro eIn eOut hns huniq
    refine ⟨fun x => c.relay eOut hns (fun _ _ => x), fun m r => ?_⟩
    rw [WiretapCode.evalEdge_relay c m r eOut hns]
    congr 1; funext e' he'
    rw [huniq e' he']
  have hsink12 : h {0, 1, 2} - h {1, 2} ≤ 1 + c.sinkErrorProb ⟨5, by decide⟩ (by decide) * log2 (K : ℝ) := by
    obtain ⟨f4, hf4⟩ := hrelay_det ⟨0, by decide⟩ ⟨4, by decide⟩ (by decide) (fun e' he' => by fin_cases e' <;> simp [p4DAG] at he' ⊢)
    obtain ⟨f5, hf5⟩ := hrelay_det ⟨1, by decide⟩ ⟨5, by decide⟩ (by decide) (fun e' he' => by fin_cases e' <;> simp [p4DAG] at he' ⊢)
    refine hsink_bound 0 1 ⟨5, by decide⟩ (by decide) (by decide) ?_
    refine ⟨fun xy e => if e.1 = ⟨4, by decide⟩ then f4 xy.1 else f5 xy.2, fun p => ?_⟩
    funext ⟨e, he⟩
    have he' : e = ⟨4, by decide⟩ ∨ e = ⟨5, by decide⟩ := by
      simp only [WiretapDAG.inEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      fin_cases e <;> simp [p4DAG] at he ⊢
    rcases he' with rfl | rfl
    · simp [hf4]
    · simp [hf5]
  have hsink23 : h {0, 2, 3} - h {2, 3} ≤ 1 + c.sinkErrorProb ⟨6, by decide⟩ (by decide) * log2 (K : ℝ) := by
    obtain ⟨f6, hf6⟩ := hrelay_det ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide) (fun e' he' => by fin_cases e' <;> simp [p4DAG] at he' ⊢)
    obtain ⟨f7, hf7⟩ := hrelay_det ⟨2, by decide⟩ ⟨7, by decide⟩ (by decide) (fun e' he' => by fin_cases e' <;> simp [p4DAG] at he' ⊢)
    refine hsink_bound 1 2 ⟨6, by decide⟩ (by decide) (by decide) ?_
    refine ⟨fun xy e => if e.1 = ⟨6, by decide⟩ then f6 xy.1 else f7 xy.2, fun p => ?_⟩
    funext ⟨e, he⟩
    have he' : e = ⟨6, by decide⟩ ∨ e = ⟨7, by decide⟩ := by
      simp only [WiretapDAG.inEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      fin_cases e <;> simp [p4DAG] at he ⊢
    rcases he' with rfl | rfl
    · simp [hf6]
    · simp [hf7]
  have hsink34 : h {0, 3, 4} - h {3, 4} ≤ 1 + c.sinkErrorProb ⟨7, by decide⟩ (by decide) * log2 (K : ℝ) := by
    obtain ⟨f8, hf8⟩ := hrelay_det ⟨2, by decide⟩ ⟨8, by decide⟩ (by decide) (fun e' he' => by fin_cases e' <;> simp [p4DAG] at he' ⊢)
    obtain ⟨f9, hf9⟩ := hrelay_det ⟨3, by decide⟩ ⟨9, by decide⟩ (by decide) (fun e' he' => by fin_cases e' <;> simp [p4DAG] at he' ⊢)
    refine hsink_bound 2 3 ⟨7, by decide⟩ (by decide) (by decide) ?_
    refine ⟨fun xy e => if e.1 = ⟨8, by decide⟩ then f8 xy.1 else f9 xy.2, fun p => ?_⟩
    funext ⟨e, he⟩
    have he' : e = ⟨8, by decide⟩ ∨ e = ⟨9, by decide⟩ := by
      simp only [WiretapDAG.inEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
      fin_cases e <;> simp [p4DAG] at he ⊢
    rcases he' with rfl | rfl
    · simp [hf8]
    · simp [hf9]
  -- 4. Identify the 3 tap mutual informations with c.wiretapLeakage
  have htap_eq : ∀ (jA jB : Fin 4), jA ≠ jB →
      let eA : Fin p4DAG.numE := ⟨jA.1, lt_trans jA.2 (by decide)⟩
      let eB : Fin p4DAG.numE := ⟨jB.1, lt_trans jB.2 (by decide)⟩
      h {0} + h {jA.succ, jB.succ} - h {0, jA.succ, jB.succ} = c.wiretapLeakage {eA, eB} := by
    intro jA jB hjAB eA eB
    have heAB : eA ≠ eB := fun h => hjAB (Fin.ext (by simpa [eA, eB] using congr_arg Fin.val h))
    rw [(hpair_eq jA jB hjAB).2]
    unfold WiretapCode.wiretapLeakage WiretapCode.tapJointDist
    let eTap : ((Fin n → Bool) × (Fin n → Bool)) ≃
        ({ e : Fin p4DAG.numE // e ∈ ({eA, eB} : Finset (Fin p4DAG.numE)) } → (Fin n → Bool)) :=
      { toFun := fun xy e => if e.1 = eA then xy.1 else xy.2
        invFun := fun f => (f ⟨eA, by simp⟩, f ⟨eB, by simp⟩)
        left_inv := fun ⟨x, y⟩ => by simp [heAB.symm]
        right_inv := fun f => by
          funext ⟨e, he⟩
          rcases Finset.mem_insert.mp he with rfl | he'
          · simp
          · have : e = eB := Finset.mem_singleton.mp he'
            subst this; simp [heAB.symm] }
    have hmap : (c.inputDist.map (fun p => (p.1, (c.evalEdge p.1 p.2 eA, c.evalEdge p.1 p.2 eB)))).map
        (Equiv.prodCongr (Equiv.refl (Fin K)) eTap) =
        c.inputDist.map (fun p => (p.1, fun e : ({eA, eB} : Finset (Fin p4DAG.numE)) => c.evalEdge p.1 p.2 e.1)) := by
      rw [p4_probDist_map_comp]
      congr 1; funext p
      simp only [Function.comp_apply, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
      congr 1; funext ⟨e, he⟩
      rcases Finset.mem_insert.mp he with rfl | he'
      · simp [eTap]
      · have : e = eB := Finset.mem_singleton.mp he'
        subst this; simp [eTap, heAB.symm]
    unfold mutualInfo
    have h1 := shannonEntropy_map_equiv (Equiv.prodCongr (Equiv.refl (Fin K)) eTap)
      (c.inputDist.map (fun p => (p.1, (c.evalEdge p.1 p.2 eA, c.evalEdge p.1 p.2 eB))))
    rw [hmap] at h1
    have h2 : (c.inputDist.map (fun p => (p.1, fun e : ({eA, eB} : Finset (Fin p4DAG.numE)) =>
        c.evalEdge p.1 p.2 e.1))).snd =
        (c.inputDist.map (fun p => (p.1, (c.evalEdge p.1 p.2 eA, c.evalEdge p.1 p.2 eB)))).snd.map eTap := by
      rw [← hmap, p4_probDist_snd_eq_map, p4_probDist_snd_eq_map,
        p4_probDist_map_comp, p4_probDist_map_comp, p4_probDist_map_comp, p4_probDist_map_comp]
      rfl
    have h3 : (c.inputDist.map (fun p => (p.1, fun e : ({eA, eB} : Finset (Fin p4DAG.numE)) =>
        c.evalEdge p.1 p.2 e.1))).fst =
        (c.inputDist.map (fun p => (p.1, (c.evalEdge p.1 p.2 eA, c.evalEdge p.1 p.2 eB)))).fst := by
      rw [← hmap, p4_probDist_fst_eq_map, p4_probDist_fst_eq_map, p4_probDist_map_comp]; rfl
    rw [h3, h2, shannonEntropy_map_equiv, ← h1]
  have htap13 : h {0} + h {1, 3} - h {0, 1, 3} = c.wiretapLeakage {⟨0, by decide⟩, ⟨2, by decide⟩} :=
    htap_eq 0 2 (by decide)
  have htap14 : h {0} + h {1, 4} - h {0, 1, 4} = c.wiretapLeakage {⟨0, by decide⟩, ⟨3, by decide⟩} :=
    htap_eq 0 3 (by decide)
  have htap24 : h {0} + h {2, 4} - h {0, 2, 4} = c.wiretapLeakage {⟨1, by decide⟩, ⟨3, by decide⟩} :=
    htap_eq 1 3 (by decide)
  unfold p4IdentityLHS at hnn
  linarith

/-- Weak-secrecy converse: `weakSecrecyCap p4DAG ≤ 2 / 3`. -/
theorem p4_weakSecrecyCap_le : weakSecrecyCap p4DAG ≤ 2 / 3 := by
  refine csSup_le ⟨0, zero_weaklyAchievable p4DAG⟩ fun R hR => ?_
  obtain ⟨hR0, n, hn, c, herr, hleak⟩ := hR
  let t12 : Fin p4DAG.numV := ⟨5, by decide⟩
  let t23 : Fin p4DAG.numV := ⟨6, by decide⟩
  let t34 : Fin p4DAG.numV := ⟨7, by decide⟩
  have ht12 : t12 ∈ p4DAG.sinks := by decide
  have ht23 : t23 ∈ p4DAG.sinks := by decide
  have ht34 : t34 ∈ p4DAG.sinks := by decide
  let Z13 : Finset (Fin p4DAG.numE) := {⟨0, by decide⟩, ⟨2, by decide⟩}
  let Z14 : Finset (Fin p4DAG.numE) := {⟨0, by decide⟩, ⟨3, by decide⟩}
  let Z24 : Finset (Fin p4DAG.numE) := {⟨1, by decide⟩, ⟨3, by decide⟩}
  have hstep : ∀ j, 0 < n j →
      (3 - ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34)) * R ≤
      2 + (3 + ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34)) / (n j : ℝ) +
      (c j).wiretapLeakage Z13 / (n j : ℝ) + (c j).wiretapLeakage Z14 / (n j : ℝ) +
      (c j).wiretapLeakage Z24 / (n j : ℝ) := by
    intro j hnj
    have hnjR : (0 : ℝ) < (n j : ℝ) := Nat.cast_pos.mpr hnj
    have hbd := p4_single_code_bound (c j)
    have hlogK : log2 ((2 ^ Nat.ceil ((n j : ℝ) * R) : ℕ) : ℝ) = (Nat.ceil ((n j : ℝ) * R) : ℝ) := by
      unfold log2; push_cast; rw [Real.log_pow]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      field_simp
    rw [hlogK] at hbd
    have hceil_ge : (n j : ℝ) * R ≤ (Nat.ceil ((n j : ℝ) * R) : ℝ) := Nat.le_ceil _
    have hceil_lt : (Nat.ceil ((n j : ℝ) * R) : ℝ) ≤ (n j : ℝ) * R + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hnjR.le hR0)).le
    have hPe_nn : 0 ≤ (c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34 :=
      add_nonneg (add_nonneg ((c j).sinkErrorProb_nonneg t12 ht12) ((c j).sinkErrorProb_nonneg t23 ht23))
        ((c j).sinkErrorProb_nonneg t34 ht34)
    have hcomb : (3 - ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34)) *
        ((n j : ℝ) * R) ≤
        2 * (n j : ℝ) + 3 + ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34) +
        (c j).wiretapLeakage Z13 + (c j).wiretapLeakage Z14 + (c j).wiretapLeakage Z24 := by
      nlinarith
    have hdiv := (div_le_div_iff_of_pos_right hnjR).mpr hcomb
    have hEq1 : ((3 - ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34)) *
        ((n j : ℝ) * R)) / (n j : ℝ) =
        (3 - ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34)) * R := by
      field_simp
    have hEq2 : (2 * (n j : ℝ) + 3 + ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34) +
        (c j).wiretapLeakage Z13 + (c j).wiretapLeakage Z14 + (c j).wiretapLeakage Z24) / (n j : ℝ) =
        2 + (3 + ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34)) / (n j : ℝ) +
        (c j).wiretapLeakage Z13 / (n j : ℝ) + (c j).wiretapLeakage Z14 / (n j : ℝ) +
        (c j).wiretapLeakage Z24 / (n j : ℝ) := by
      field_simp; ring
    rw [hEq1, hEq2] at hdiv
    exact hdiv
  have hPe_lim : Tendsto (fun j => (c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 +
      (c j).sinkErrorProb t34 ht34) atTop (nhds 0) := by
    simpa using ((herr t12 ht12).add (herr t23 ht23)).add (herr t34 ht34)
  have hlhs_lim : Tendsto (fun j => (3 - ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 +
      (c j).sinkErrorProb t34 ht34)) * R) atTop (nhds (3 * R)) := by
    simpa using (tendsto_const_nhds.sub hPe_lim).mul_const R
  have hinv_lim : Tendsto (fun j => ((n j : ℝ))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hrhs_lim : Tendsto (fun j =>
      2 + (3 + ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34)) / (n j : ℝ) +
      (c j).wiretapLeakage Z13 / (n j : ℝ) + (c j).wiretapLeakage Z14 / (n j : ℝ) +
      (c j).wiretapLeakage Z24 / (n j : ℝ)) atTop (nhds 2) := by
    have h1 : Tendsto (fun j => (3 + ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 +
        (c j).sinkErrorProb t34 ht34)) / (n j : ℝ)) atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds.add hPe_lim).mul hinv_lim
    have h2 := hleak Z13 (by decide)
    have h3 := hleak Z14 (by decide)
    have h4 := hleak Z24 (by decide)
    simpa using ((((tendsto_const_nhds (x := (2 : ℝ))).add h1).add h2).add h3).add h4
  have hev : ∀ᶠ j in atTop,
      (3 - ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34)) * R ≤
      2 + (3 + ((c j).sinkErrorProb t12 ht12 + (c j).sinkErrorProb t23 ht23 + (c j).sinkErrorProb t34 ht34)) / (n j : ℝ) +
      (c j).wiretapLeakage Z13 / (n j : ℝ) + (c j).wiretapLeakage Z14 / (n j : ℝ) +
      (c j).wiretapLeakage Z24 / (n j : ℝ) := by
    filter_upwards [hn.eventually (Filter.eventually_gt_atTop 0)] with j hj
    exact hstep j hj
  have h3R : 3 * R ≤ 2 := le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hev
  linarith

/-! ### 4. Explicit Blocklength-3 Binary Linear Code (`C_s^p(p4DAG) ≥ 2/3`) -/

private def bit0 (m : Fin 4) : Bool := (m.1 % 2) == 1
private def bit1 (m : Fin 4) : Bool := (m.1 / 2) == 1
private def mkMsg (a b : Bool) : Fin 4 :=
  ⟨(if a then 1 else 0) + 2 * (if b then 1 else 0), by cases a <;> cases b <;> decide⟩

private def rbit (r : Fin 16) (k : Fin 4) : Bool := ((r.1 / 2 ^ k.1) % 2) == 1
private def mkRand (b0 b1 b2 b3 : Bool) : Fin 16 :=
  ⟨(if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
    8 * (if b3 then 1 else 0), by cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide⟩

private lemma mkMsg_bit (m : Fin 4) : mkMsg (bit0 m) (bit1 m) = m := by revert m; decide
private lemma bit0_zero : bit0 0 = false := rfl
private lemma bit1_zero : bit1 0 = false := rfl
private lemma rbit_mkRand0 (b0 b1 b2 b3 : Bool) : rbit (mkRand b0 b1 b2 b3) 0 = b0 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
private lemma rbit_mkRand1 (b0 b1 b2 b3 : Bool) : rbit (mkRand b0 b1 b2 b3) 1 = b1 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
private lemma rbit_mkRand2 (b0 b1 b2 b3 : Bool) : rbit (mkRand b0 b1 b2 b3) 2 = b2 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
private lemma rbit_mkRand3 (b0 b1 b2 b3 : Bool) : rbit (mkRand b0 b1 b2 b3) 3 = b3 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
private lemma mkRand_rbit (r : Fin 16) : mkRand (rbit r 0) (rbit r 1) (rbit r 2) (rbit r 3) = r := by
  revert r; decide

/-- Explicit blocklength-3, message-size-4 binary linear code for `p4DAG`:
`X₁ = (r, b⊕u', 0)`, `X₂ = (a⊕r, u, u')`, `X₃ = (r, a⊕r', b⊕u)`, `X₄ = (r', u, 0)`. -/
noncomputable def p4Code : WiretapCode p4DAG 3 4 where
  K_pos := by decide
  numRand := 16
  numRand_pos := by decide
  randDist := ProbDist.uniform
  sourceEnc := fun m r e _ idx =>
    let a := bit0 m; let b := bit1 m
    let r0 := rbit r 0; let r1 := rbit r 1; let u0 := rbit r 2; let u1 := rbit r 3
    match e.1, idx.1 with
    | 0, 0 => r0
    | 0, 1 => xor b u1
    | 0, _ => false
    | 1, 0 => xor a r0
    | 1, 1 => u0
    | 1, _ => u1
    | 2, 0 => r0
    | 2, 1 => xor a r1
    | 2, _ => xor b u0
    | _, 0 => r1
    | _, 1 => u0
    | _, _ => false
  relay := fun e he y =>
    match e with
    | ⟨4, _⟩ => y ⟨0, by decide⟩ rfl
    | ⟨5, _⟩ => y ⟨1, by decide⟩ rfl
    | ⟨6, _⟩ => y ⟨1, by decide⟩ rfl
    | ⟨7, _⟩ => y ⟨2, by decide⟩ rfl
    | ⟨8, _⟩ => y ⟨2, by decide⟩ rfl
    | ⟨9, _⟩ => y ⟨3, by decide⟩ rfl
    | ⟨0, _⟩ => absurd rfl he
    | ⟨1, _⟩ => absurd rfl he
    | ⟨2, _⟩ => absurd rfl he
    | ⟨3, _⟩ => absurd rfl he
  dec := fun t _ y =>
    match t with
    | ⟨5, _⟩ =>
      let x1 := y ⟨4, by decide⟩ rfl
      let x2 := y ⟨5, by decide⟩ rfl
      mkMsg (xor (x2 ⟨0, by decide⟩) (x1 ⟨0, by decide⟩))
            (xor (x1 ⟨1, by decide⟩) (x2 ⟨2, by decide⟩))
    | ⟨6, _⟩ =>
      let x2 := y ⟨6, by decide⟩ rfl
      let x3 := y ⟨7, by decide⟩ rfl
      mkMsg (xor (x2 ⟨0, by decide⟩) (x3 ⟨0, by decide⟩))
            (xor (x3 ⟨2, by decide⟩) (x2 ⟨1, by decide⟩))
    | ⟨7, _⟩ =>
      let x3 := y ⟨8, by decide⟩ rfl
      let x4 := y ⟨9, by decide⟩ rfl
      mkMsg (xor (x3 ⟨1, by decide⟩) (x4 ⟨0, by decide⟩))
            (xor (x3 ⟨2, by decide⟩) (x4 ⟨1, by decide⟩))
    | _ => ⟨0, by decide⟩

lemma p4Code_eval_source (m : Fin 4) (r : Fin p4Code.numRand) (e : Fin p4DAG.numE) (he : p4DAG.tail e = p4DAG.source) :
    p4Code.evalEdge m r e = p4Code.sourceEnc m r e he :=
  WiretapCode.evalEdge_source p4Code m r e he

lemma p4Code_error_zero (t : Fin p4DAG.numV) (ht : t ∈ p4DAG.sinks) :
    p4Code.sinkErrorProb t ht = 0 := by
  unfold WiretapCode.sinkErrorProb
  refine Finset.sum_eq_zero fun ⟨m, r⟩ _ => ?_
  have hdec : p4Code.decodeAt t ht m r = m := by
    have ht_cases : t = ⟨5, by decide⟩ ∨ t = ⟨6, by decide⟩ ∨ t = ⟨7, by decide⟩ := by
      fin_cases t <;> first | (exfalso; revert ht; decide) | simp
    rcases ht_cases with rfl | rfl | rfl
    · unfold WiretapCode.decodeAt
      have he4 : p4Code.evalEdge m r ⟨4, by decide⟩ = p4Code.sourceEnc m r ⟨0, by decide⟩ rfl := by
        rw [WiretapCode.evalEdge_relay p4Code m r ⟨4, by decide⟩ (by decide)]
        dsimp only [p4Code]
        exact WiretapCode.evalEdge_source p4Code m r ⟨0, by decide⟩ rfl
      have he5 : p4Code.evalEdge m r ⟨5, by decide⟩ = p4Code.sourceEnc m r ⟨1, by decide⟩ rfl := by
        rw [WiretapCode.evalEdge_relay p4Code m r ⟨5, by decide⟩ (by decide)]
        dsimp only [p4Code]
        exact WiretapCode.evalEdge_source p4Code m r ⟨1, by decide⟩ rfl
      change mkMsg (xor (p4Code.evalEdge m r ⟨5, by decide⟩ ⟨0, by decide⟩) (p4Code.evalEdge m r ⟨4, by decide⟩ ⟨0, by decide⟩))
          (xor (p4Code.evalEdge m r ⟨4, by decide⟩ ⟨1, by decide⟩) (p4Code.evalEdge m r ⟨5, by decide⟩ ⟨2, by decide⟩)) = m
      rw [he4, he5]
      dsimp only [p4Code]
      simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Bool.false_xor]
      exact mkMsg_bit m
    · unfold WiretapCode.decodeAt
      have he6 : p4Code.evalEdge m r ⟨6, by decide⟩ = p4Code.sourceEnc m r ⟨1, by decide⟩ rfl := by
        rw [WiretapCode.evalEdge_relay p4Code m r ⟨6, by decide⟩ (by decide)]
        dsimp only [p4Code]
        exact WiretapCode.evalEdge_source p4Code m r ⟨1, by decide⟩ rfl
      have he7 : p4Code.evalEdge m r ⟨7, by decide⟩ = p4Code.sourceEnc m r ⟨2, by decide⟩ rfl := by
        rw [WiretapCode.evalEdge_relay p4Code m r ⟨7, by decide⟩ (by decide)]
        dsimp only [p4Code]
        exact WiretapCode.evalEdge_source p4Code m r ⟨2, by decide⟩ rfl
      change mkMsg (xor (p4Code.evalEdge m r ⟨6, by decide⟩ ⟨0, by decide⟩) (p4Code.evalEdge m r ⟨7, by decide⟩ ⟨0, by decide⟩))
          (xor (p4Code.evalEdge m r ⟨7, by decide⟩ ⟨2, by decide⟩) (p4Code.evalEdge m r ⟨6, by decide⟩ ⟨1, by decide⟩)) = m
      rw [he6, he7]
      dsimp only [p4Code]
      simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Bool.false_xor]
      exact mkMsg_bit m
    · unfold WiretapCode.decodeAt
      have he8 : p4Code.evalEdge m r ⟨8, by decide⟩ = p4Code.sourceEnc m r ⟨2, by decide⟩ rfl := by
        rw [WiretapCode.evalEdge_relay p4Code m r ⟨8, by decide⟩ (by decide)]
        dsimp only [p4Code]
        exact WiretapCode.evalEdge_source p4Code m r ⟨2, by decide⟩ rfl
      have he9 : p4Code.evalEdge m r ⟨9, by decide⟩ = p4Code.sourceEnc m r ⟨3, by decide⟩ rfl := by
        rw [WiretapCode.evalEdge_relay p4Code m r ⟨9, by decide⟩ (by decide)]
        dsimp only [p4Code]
        exact WiretapCode.evalEdge_source p4Code m r ⟨3, by decide⟩ rfl
      change mkMsg (xor (p4Code.evalEdge m r ⟨8, by decide⟩ ⟨1, by decide⟩) (p4Code.evalEdge m r ⟨9, by decide⟩ ⟨0, by decide⟩))
          (xor (p4Code.evalEdge m r ⟨8, by decide⟩ ⟨2, by decide⟩) (p4Code.evalEdge m r ⟨9, by decide⟩ ⟨1, by decide⟩)) = m
      rw [he8, he9]
      dsimp only [p4Code]
      simp only [Bool.xor_assoc, Bool.xor_self, Bool.xor_false, Bool.false_xor]
      exact mkMsg_bit m
  simp [hdec]

/-- Key-shift bijection lemma: if for every message `m` there is a bijection `σ m : Fin p4Code.numRand ≃ Fin p4Code.numRand`
such that `evalEdge m (σ m r) e = evalEdge 0 r e` for all `e ∈ Z`, then `wiretapLeakage Z = 0`. -/
lemma p4Code_leakage_zero_of_shift (Z : Finset (Fin p4DAG.numE))
    (σ : Fin 4 → Fin p4Code.numRand ≃ Fin p4Code.numRand)
    (hσ : ∀ (m : Fin 4) (r : Fin p4Code.numRand) (e : Fin p4DAG.numE), e ∈ Z →
      p4Code.evalEdge m (σ m r) e = p4Code.evalEdge 0 r e) :
    p4Code.wiretapLeakage Z = 0 := by
  let q0 : ({ e : Fin p4DAG.numE // e ∈ Z } → (Fin 3 → Bool)) → ℝ :=
    fun y => ∑ r : Fin p4Code.numRand, if (fun e : Z => p4Code.evalEdge 0 r e.1) = y then (1 : ℝ) / 16 else 0
  have hpmf : ∀ (m : Fin 4) (y : { e : Fin p4DAG.numE // e ∈ Z } → (Fin 3 → Bool)),
      (p4Code.tapJointDist Z).pmf (m, y) = ((1 : ℝ) / 4) * q0 y := by
    intro m y
    simp only [WiretapCode.tapJointDist, ProbDist.map, WiretapCode.inputDist,
      ProbDist.prod, ProbDist.uniform]
    rw [Fintype.sum_prod_type, Finset.sum_eq_single m]
    · have hrand : ∀ r : Fin p4Code.numRand, p4Code.randDist.pmf r = (1 : ℝ) / 16 := fun r => by
        simp [p4Code, ProbDist.uniform]
      simp only [Fintype.card_fin, hrand]
      have hfactor : ∀ r : Fin p4Code.numRand,
          (if (m, fun e : Z => p4Code.evalEdge m r e.1) = (m, y) then (1 : ℝ) / 4 * ((1 : ℝ) / 16) else 0) =
          (1 : ℝ) / 4 * (if (m, fun e : Z => p4Code.evalEdge m r e.1) = (m, y) then (1 : ℝ) / 16 else 0) := by
        intro r; split_ifs <;> ring
      simp_rw [Nat.cast_ofNat, hfactor]
      rw [← Finset.mul_sum]
      congr 1
      rw [← Equiv.sum_comp (σ m)]
      refine Finset.sum_congr rfl fun r _ => ?_
      have heq : (fun e : Z => p4Code.evalEdge m (σ m r) e.1) =
          (fun e : Z => p4Code.evalEdge 0 r e.1) := funext fun e => hσ m r e.1 e.2
      simp only [Prod.mk.injEq, true_and]
      change (if (fun e : Z => p4Code.evalEdge m (σ m r) e.1) = y then (1 : ℝ) / 16 else 0) = _
      rw [heq]
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun r _ => ?_
      have : (m', fun e : Z => p4Code.evalEdge m' r e.1) ≠ (m, y) := fun h => hm' (congr_arg Prod.fst h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hq0_sum : ∑ y, q0 y = 1 := by
    unfold q0
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h16 : (p4Code.numRand : ℝ) = 16 := by norm_num [p4Code]
    rw [h16]; norm_num
  have hprod : p4Code.tapJointDist Z =
      (p4Code.tapJointDist Z).fst.prod (p4Code.tapJointDist Z).snd := by
    ext ⟨m, y⟩
    simp only [ProbDist.prod, ProbDist.fst, ProbDist.snd, hpmf]
    rw [← Finset.mul_sum, hq0_sum, mul_one]
    rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  exact mutualInfo_eq_zero_of_prod _ hprod

lemma p4Code_leakage_zero (Z : Finset (Fin p4DAG.numE)) (hZ : Z ∈ p4DAG.wiretaps) :
    p4Code.wiretapLeakage Z = 0 := by
  have hZ_cases : Z = {⟨0, by decide⟩, ⟨2, by decide⟩} ∨
      Z = {⟨0, by decide⟩, ⟨3, by decide⟩} ∨ Z = {⟨1, by decide⟩, ⟨3, by decide⟩} := by
    change Z ∈ ({({⟨0, by decide⟩, ⟨2, by decide⟩} : Finset (Fin p4DAG.numE)),
      {⟨0, by decide⟩, ⟨3, by decide⟩}, {⟨1, by decide⟩, ⟨3, by decide⟩}} : Finset _) at hZ
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hZ
  rcases hZ_cases with rfl | rfl | rfl
  · -- Z = {e₁, e₃}: shift (r0, r1, u0, u1) ↦ (r0, r1 ⊕ a, u0 ⊕ b, u1 ⊕ b)
    let f : Fin 4 → Fin 16 → Fin 16 := fun m r =>
      mkRand (rbit r 0) (xor (rbit r 1) (bit0 m)) (xor (rbit r 2) (bit1 m)) (xor (rbit r 3) (bit1 m))
    have hinv : ∀ m r, f m (f m r) = r := by
      intro m r
      simp only [f, rbit_mkRand0, rbit_mkRand1, rbit_mkRand2, rbit_mkRand3, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact mkRand_rbit r
    refine p4Code_leakage_zero_of_shift _ (fun m => ⟨f m, f m, hinv m, hinv m⟩) fun m r e he => ?_
    have he' : e = ⟨0, by decide⟩ ∨ e = ⟨2, by decide⟩ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he; exact he
    rcases he' with rfl | rfl
    · rw [p4Code_eval_source m _ ⟨0, by decide⟩ rfl, p4Code_eval_source 0 _ ⟨0, by decide⟩ rfl]
      change p4Code.sourceEnc m (f m r) ⟨0, by decide⟩ rfl = p4Code.sourceEnc 0 r ⟨0, by decide⟩ rfl
      funext idx; fin_cases idx <;>
        (dsimp only [p4Code, f]; simp only [rbit_mkRand0, rbit_mkRand1, rbit_mkRand2, rbit_mkRand3, bit0_zero, bit1_zero, Bool.false_xor]
         try (cases bit1 m <;> cases rbit r 3 <;> rfl))
    · rw [p4Code_eval_source m _ ⟨2, by decide⟩ rfl, p4Code_eval_source 0 _ ⟨2, by decide⟩ rfl]
      change p4Code.sourceEnc m (f m r) ⟨2, by decide⟩ rfl = p4Code.sourceEnc 0 r ⟨2, by decide⟩ rfl
      funext idx; fin_cases idx <;>
        (dsimp only [p4Code, f]; simp only [rbit_mkRand0, rbit_mkRand1, rbit_mkRand2, rbit_mkRand3, bit0_zero, bit1_zero, Bool.false_xor]
         try (cases bit0 m <;> cases rbit r 1 <;> rfl)
         try (cases bit1 m <;> cases rbit r 2 <;> rfl))
  · -- Z = {e₁, e₄}: shift (r0, r1, u0, u1) ↦ (r0, r1, u0, u1 ⊕ b)
    let f : Fin 4 → Fin 16 → Fin 16 := fun m r =>
      mkRand (rbit r 0) (rbit r 1) (rbit r 2) (xor (rbit r 3) (bit1 m))
    have hinv : ∀ m r, f m (f m r) = r := by
      intro m r
      simp only [f, rbit_mkRand0, rbit_mkRand1, rbit_mkRand2, rbit_mkRand3, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact mkRand_rbit r
    refine p4Code_leakage_zero_of_shift _ (fun m => ⟨f m, f m, hinv m, hinv m⟩) fun m r e he => ?_
    have he' : e = ⟨0, by decide⟩ ∨ e = ⟨3, by decide⟩ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he; exact he
    rcases he' with rfl | rfl
    · rw [p4Code_eval_source m _ ⟨0, by decide⟩ rfl, p4Code_eval_source 0 _ ⟨0, by decide⟩ rfl]
      change p4Code.sourceEnc m (f m r) ⟨0, by decide⟩ rfl = p4Code.sourceEnc 0 r ⟨0, by decide⟩ rfl
      funext idx; fin_cases idx <;>
        (dsimp only [p4Code, f]; simp only [rbit_mkRand0, rbit_mkRand1, rbit_mkRand2, rbit_mkRand3, bit0_zero, bit1_zero, Bool.false_xor]
         try (cases bit1 m <;> cases rbit r 3 <;> rfl))
    · rw [p4Code_eval_source m _ ⟨3, by decide⟩ rfl, p4Code_eval_source 0 _ ⟨3, by decide⟩ rfl]
      change p4Code.sourceEnc m (f m r) ⟨3, by decide⟩ rfl = p4Code.sourceEnc 0 r ⟨3, by decide⟩ rfl
      funext idx; fin_cases idx <;>
        (dsimp only [p4Code, f]; simp only [rbit_mkRand0, rbit_mkRand1, rbit_mkRand2, rbit_mkRand3, bit0_zero, bit1_zero, Bool.false_xor])
  · -- Z = {e₂, e₄}: shift (r0, r1, u0, u1) ↦ (r0 ⊕ a, r1, u0, u1)
    let f : Fin 4 → Fin 16 → Fin 16 := fun m r =>
      mkRand (xor (rbit r 0) (bit0 m)) (rbit r 1) (rbit r 2) (rbit r 3)
    have hinv : ∀ m r, f m (f m r) = r := by
      intro m r
      simp only [f, rbit_mkRand0, rbit_mkRand1, rbit_mkRand2, rbit_mkRand3, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact mkRand_rbit r
    refine p4Code_leakage_zero_of_shift _ (fun m => ⟨f m, f m, hinv m, hinv m⟩) fun m r e he => ?_
    have he' : e = ⟨1, by decide⟩ ∨ e = ⟨3, by decide⟩ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at he; exact he
    rcases he' with rfl | rfl
    · rw [p4Code_eval_source m _ ⟨1, by decide⟩ rfl, p4Code_eval_source 0 _ ⟨1, by decide⟩ rfl]
      change p4Code.sourceEnc m (f m r) ⟨1, by decide⟩ rfl = p4Code.sourceEnc 0 r ⟨1, by decide⟩ rfl
      funext idx; fin_cases idx <;>
        (dsimp only [p4Code, f]; simp only [rbit_mkRand0, rbit_mkRand1, rbit_mkRand2, rbit_mkRand3, bit0_zero, bit1_zero, Bool.false_xor]
         try (cases bit0 m <;> cases rbit r 0 <;> rfl))
    · rw [p4Code_eval_source m _ ⟨3, by decide⟩ rfl, p4Code_eval_source 0 _ ⟨3, by decide⟩ rfl]
      change p4Code.sourceEnc m (f m r) ⟨3, by decide⟩ rfl = p4Code.sourceEnc 0 r ⟨3, by decide⟩ rfl
      funext idx; fin_cases idx <;>
        (dsimp only [p4Code, f]; simp only [rbit_mkRand0, rbit_mkRand1, rbit_mkRand2, rbit_mkRand3, bit0_zero, bit1_zero, Bool.false_xor])

/-! ### 5. Edge-Removal Cut-Set Bound `U = 1` and Binary Linearity of `p4Code` -/

/-- A blocklength-`n` wiretap code on `G` with `2 ^ k` messages is **binary linear**
(vector linear over `ZMod 2`) if there exist bijections identifying edge symbols
`Fin n → Bool` with `Fin n → ZMod 2`, messages `Fin (2 ^ k)` with `Fin k → ZMod 2`,
and source randomness `Fin c.numRand` with `Fin d → ZMod 2` under which every source encoder,
every relay function, and every sink decoder is `ZMod 2`-linear. -/
def WiretapCode.IsBinaryLinear {G : WiretapDAG} {n k : ℕ}
    (c : WiretapCode G n (2 ^ k)) : Prop :=
  let F := ZMod 2
  ∃ (d : ℕ) (eBits : (Fin n → F) ≃ (Fin n → Bool))
    (eMsg : Fin (2 ^ k) ≃ (Fin k → F))
    (eKey : Fin c.numRand ≃ (Fin d → F))
    (Lsrc : ∀ e : Fin G.numE, G.tail e = G.source →
      ((Fin k → F) × (Fin d → F)) →ₗ[F] (Fin n → F))
    (Lrel : ∀ e : Fin G.numE, G.tail e ≠ G.source →
      ({ e' : Fin G.numE // G.head e' = G.tail e } → (Fin n → F)) →ₗ[F] (Fin n → F))
    (Ldec : ∀ s, s ∈ G.sinks →
      ({ e' : Fin G.numE // G.head e' = s } → (Fin n → F)) →ₗ[F] (Fin k → F)),
    (∀ msg r e hs, c.sourceEnc msg r e hs = eBits (Lsrc e hs (eMsg msg, eKey r))) ∧
    (∀ e hs y, c.relay e hs y = eBits (Lrel e hs (fun e' => eBits.symm (y e'.1 e'.2)))) ∧
    (∀ s hs y, c.dec s hs y = eMsg.symm (Ldec s hs (fun e' => eBits.symm (y e'.1 e'.2))))

private lemma one_le_minCutWithout_of_two_edge_path (G : WiretapDAG) (Z : Finset (Fin G.numE))
    {s t : Fin G.numV} (hst : s ≠ t) (e₁ e₂ : Fin G.numE)
    (ht₁ : G.tail e₁ = s) (hmid : G.head e₁ = G.tail e₂) (hh₂ : G.head e₂ = t)
    (hZ₁ : e₁ ∉ Z) (hZ₂ : e₂ ∉ Z) :
    1 ≤ G.minCutWithout Z s t hst := by
  obtain ⟨A, hsA, htA, hA⟩ := G.exists_minCutWithout Z hst
  rw [← hA]
  by_cases h1 : G.head e₁ ∈ A
  · refine Finset.card_pos.mpr ⟨e₂, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hmid ▸ h1, hh₂.symm ▸ htA⟩, hZ₂⟩⟩
  · refine Finset.card_pos.mpr ⟨e₁, Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ht₁.symm ▸ hsA, h1⟩, hZ₁⟩⟩

/-- Every sink `t ∈ p4DAG.sinks` has edge-removal cut-set bound `U = 1`. -/
lemma p4DAG_edgeRemovalBound_eq_one (t : Fin p4DAG.numV) (ht : t ∈ p4DAG.sinks) :
    p4DAG.edgeRemovalBound t (fun h => p4DAG.source_not_sink (h ▸ ht)) = 1 := by
  have ht_cases : t = ⟨5, by decide⟩ ∨ t = ⟨6, by decide⟩ ∨ t = ⟨7, by decide⟩ := by
    fin_cases t <;> first | (exfalso; revert ht; decide) | simp
  have hZ0 : ({⟨0, by decide⟩, ⟨2, by decide⟩} : Finset (Fin p4DAG.numE)) ∈ p4DAG.wiretaps := by
    decide
  have hZ_split : ∀ Z ∈ p4DAG.wiretaps,
      Z = {⟨0, by decide⟩, ⟨2, by decide⟩} ∨
      Z = {⟨0, by decide⟩, ⟨3, by decide⟩} ∨
      Z = {⟨1, by decide⟩, ⟨3, by decide⟩} := by
    intro Z hZ
    change Z ∈ ({({⟨0, by decide⟩, ⟨2, by decide⟩} : Finset (Fin p4DAG.numE)),
      {⟨0, by decide⟩, ⟨3, by decide⟩}, {⟨1, by decide⟩, ⟨3, by decide⟩}} : Finset _) at hZ
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hZ
  rcases ht_cases with rfl | rfl | rfl
  · apply le_antisymm
    · refine le_trans (Finset.inf'_le (f := fun Z => p4DAG.minCutWithout Z p4DAG.source ⟨5, by decide⟩ _) hZ0) ?_
      let A : Finset (Fin p4DAG.numV) :=
        {⟨0, by decide⟩, ⟨3, by decide⟩, ⟨4, by decide⟩, ⟨6, by decide⟩, ⟨7, by decide⟩}
      have hcut := p4DAG.minCutWithout_le_cut {⟨0, by decide⟩, ⟨2, by decide⟩}
        (by decide : p4DAG.source ≠ ⟨5, by decide⟩) (A := A) (by decide) (by decide)
      have hsub : p4DAG.cutEdges A \ {⟨0, by decide⟩, ⟨2, by decide⟩} ⊆ {⟨1, by decide⟩} := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨hcut', hnotZ⟩
        rcases (Finset.mem_filter.mp hcut').2 with ⟨htail, hhead⟩
        fin_cases e <;> first | exact Finset.mem_singleton_self _ | (exfalso; revert htail hhead hnotZ; decide)
      exact le_trans hcut (le_trans (Finset.card_le_card hsub) (by simp))
    · refine Finset.le_inf' _ _ fun Z hZ => ?_
      rcases hZ_split Z hZ with rfl | rfl | rfl
      · exact one_le_minCutWithout_of_two_edge_path p4DAG _ _ ⟨1, by decide⟩ ⟨5, by decide⟩
          rfl rfl rfl (by decide) (by decide)
      · exact one_le_minCutWithout_of_two_edge_path p4DAG _ _ ⟨1, by decide⟩ ⟨5, by decide⟩
          rfl rfl rfl (by decide) (by decide)
      · exact one_le_minCutWithout_of_two_edge_path p4DAG _ _ ⟨0, by decide⟩ ⟨4, by decide⟩
          rfl rfl rfl (by decide) (by decide)
  · apply le_antisymm
    · refine le_trans (Finset.inf'_le (f := fun Z => p4DAG.minCutWithout Z p4DAG.source ⟨6, by decide⟩ _) hZ0) ?_
      let A : Finset (Fin p4DAG.numV) :=
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩}
      have hcut := p4DAG.minCutWithout_le_cut {⟨0, by decide⟩, ⟨2, by decide⟩}
        (by decide : p4DAG.source ≠ ⟨6, by decide⟩) (A := A) (by decide) (by decide)
      have hsub : p4DAG.cutEdges A \ {⟨0, by decide⟩, ⟨2, by decide⟩} ⊆ {⟨1, by decide⟩} := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨hcut', hnotZ⟩
        rcases (Finset.mem_filter.mp hcut').2 with ⟨htail, hhead⟩
        fin_cases e <;> first | exact Finset.mem_singleton_self _ | (exfalso; revert htail hhead hnotZ; decide)
      exact le_trans hcut (le_trans (Finset.card_le_card hsub) (by simp))
    · refine Finset.le_inf' _ _ fun Z hZ => ?_
      rcases hZ_split Z hZ with rfl | rfl | rfl
      · exact one_le_minCutWithout_of_two_edge_path p4DAG _ _ ⟨1, by decide⟩ ⟨6, by decide⟩
          rfl rfl rfl (by decide) (by decide)
      · exact one_le_minCutWithout_of_two_edge_path p4DAG _ _ ⟨1, by decide⟩ ⟨6, by decide⟩
          rfl rfl rfl (by decide) (by decide)
      · exact one_le_minCutWithout_of_two_edge_path p4DAG _ _ ⟨2, by decide⟩ ⟨7, by decide⟩
          rfl rfl rfl (by decide) (by decide)
  · apply le_antisymm
    · refine le_trans (Finset.inf'_le (f := fun Z => p4DAG.minCutWithout Z p4DAG.source ⟨7, by decide⟩ _) hZ0) ?_
      let A : Finset (Fin p4DAG.numV) :=
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨5, by decide⟩, ⟨6, by decide⟩}
      have hcut := p4DAG.minCutWithout_le_cut {⟨0, by decide⟩, ⟨2, by decide⟩}
        (by decide : p4DAG.source ≠ ⟨7, by decide⟩) (A := A) (by decide) (by decide)
      have hsub : p4DAG.cutEdges A \ {⟨0, by decide⟩, ⟨2, by decide⟩} ⊆ {⟨3, by decide⟩} := by
        intro e he
        rcases Finset.mem_sdiff.mp he with ⟨hcut', hnotZ⟩
        rcases (Finset.mem_filter.mp hcut').2 with ⟨htail, hhead⟩
        fin_cases e <;> first | exact Finset.mem_singleton_self _ | (exfalso; revert htail hhead hnotZ; decide)
      exact le_trans hcut (le_trans (Finset.card_le_card hsub) (by simp))
    · refine Finset.le_inf' _ _ fun Z hZ => ?_
      rcases hZ_split Z hZ with rfl | rfl | rfl
      · exact one_le_minCutWithout_of_two_edge_path p4DAG _ _ ⟨3, by decide⟩ ⟨9, by decide⟩
          rfl rfl rfl (by decide) (by decide)
      · exact one_le_minCutWithout_of_two_edge_path p4DAG _ _ ⟨2, by decide⟩ ⟨8, by decide⟩
          rfl rfl rfl (by decide) (by decide)
      · exact one_le_minCutWithout_of_two_edge_path p4DAG _ _ ⟨2, by decide⟩ ⟨8, by decide⟩
          rfl rfl rfl (by decide) (by decide)

private def z2ToBool (x : ZMod 2) : Bool := x == 1
private def boolToZ2 (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma z2ToBool_boolToZ2 (b : Bool) : z2ToBool (boolToZ2 b) = b := by
  cases b <;> rfl

private lemma boolToZ2_z2ToBool (x : ZMod 2) : boolToZ2 (z2ToBool x) = x := by
  match x with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private lemma z2ToBool_add (x y : ZMod 2) : z2ToBool (x + y) = xor (z2ToBool x) (z2ToBool y) := by
  match x, y with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl

private def mkZ2Lin {V W : Type} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (f : V → W)
    (hadd : ∀ x y, f (x + y) = f x + f y) : V →ₗ[ZMod 2] W where
  toFun := f
  map_add' := hadd
  map_smul' := fun c x => by
    have hf0 : f 0 = 0 := by have := hadd 0 0; simpa using this
    match c with
    | ⟨0, _⟩ => change f ((0 : ZMod 2) • x) = (0 : ZMod 2) • f x; simp [zero_smul, hf0]
    | ⟨1, _⟩ => change f ((1 : ZMod 2) • x) = (1 : ZMod 2) • f x; simp [one_smul]

private def p4BitsEquiv : (Fin 3 → ZMod 2) ≃ (Fin 3 → Bool) where
  toFun := fun v i => z2ToBool (v i)
  invFun := fun v i => boolToZ2 (v i)
  left_inv := fun v => funext fun i => boolToZ2_z2ToBool (v i)
  right_inv := fun v => funext fun i => z2ToBool_boolToZ2 (v i)

private def p4MsgEquiv : Fin (2 ^ 2) ≃ (Fin 2 → ZMod 2) where
  toFun := fun m i => boolToZ2 (if i.1 = 0 then bit0 m else bit1 m)
  invFun := fun v => mkMsg (z2ToBool (v 0)) (z2ToBool (v 1))
  left_inv := fun m => by simp only [z2ToBool_boolToZ2]; exact mkMsg_bit m
  right_inv := fun v => by
    funext i
    fin_cases i
    · have h1 : bit0 (mkMsg (z2ToBool (v 0)) (z2ToBool (v 1))) = z2ToBool (v 0) := by
        cases z2ToBool (v 0) <;> cases z2ToBool (v 1) <;> rfl
      simp only [Fin.isValue, ↓reduceIte, h1, boolToZ2_z2ToBool]; rfl
    · have h2 : bit1 (mkMsg (z2ToBool (v 0)) (z2ToBool (v 1))) = z2ToBool (v 1) := by
        cases z2ToBool (v 0) <;> cases z2ToBool (v 1) <;> rfl
      simp only [Fin.isValue, one_ne_zero, ↓reduceIte, h2, boolToZ2_z2ToBool]; rfl

private def p4KeyEquiv : Fin p4Code.numRand ≃ (Fin 4 → ZMod 2) where
  toFun := fun r i => boolToZ2 (rbit r i)
  invFun := fun v => mkRand (z2ToBool (v 0)) (z2ToBool (v 1)) (z2ToBool (v 2)) (z2ToBool (v 3))
  left_inv := fun r => by simp only [z2ToBool_boolToZ2]; exact mkRand_rbit r
  right_inv := fun v => by
    funext i
    fin_cases i <;> simp [rbit_mkRand0, rbit_mkRand1, rbit_mkRand2, rbit_mkRand3, boolToZ2_z2ToBool]

private def p4Lsrc (e : Fin p4DAG.numE) (_ : p4DAG.tail e = p4DAG.source) :
    ((Fin 2 → ZMod 2) × (Fin 4 → ZMod 2)) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
  mkZ2Lin (fun p idx =>
    let a := p.1 0; let b := p.1 1
    let r0 := p.2 0; let r1 := p.2 1; let u0 := p.2 2; let u1 := p.2 3
    match e.1, idx.1 with
    | 0, 0 => r0
    | 0, 1 => b + u1
    | 0, _ => 0
    | 1, 0 => a + r0
    | 1, 1 => u0
    | 1, _ => u1
    | 2, 0 => r0
    | 2, 1 => a + r1
    | 2, _ => b + u0
    | _, 0 => r1
    | _, 1 => u0
    | _, _ => 0) (fun x y => by
    funext idx
    fin_cases e <;> fin_cases idx <;>
      simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add] <;> ring)

private def p4Lrel (e : Fin p4DAG.numE) (he : p4DAG.tail e ≠ p4DAG.source) :
    ({ e' : Fin p4DAG.numE // p4DAG.head e' = p4DAG.tail e } → (Fin 3 → ZMod 2)) →ₗ[ZMod 2]
      (Fin 3 → ZMod 2) :=
  match e with
  | ⟨4, _⟩ => mkZ2Lin (fun y => y ⟨⟨0, by decide⟩, rfl⟩) (fun _ _ => rfl)
  | ⟨5, _⟩ => mkZ2Lin (fun y => y ⟨⟨1, by decide⟩, rfl⟩) (fun _ _ => rfl)
  | ⟨6, _⟩ => mkZ2Lin (fun y => y ⟨⟨1, by decide⟩, rfl⟩) (fun _ _ => rfl)
  | ⟨7, _⟩ => mkZ2Lin (fun y => y ⟨⟨2, by decide⟩, rfl⟩) (fun _ _ => rfl)
  | ⟨8, _⟩ => mkZ2Lin (fun y => y ⟨⟨2, by decide⟩, rfl⟩) (fun _ _ => rfl)
  | ⟨9, _⟩ => mkZ2Lin (fun y => y ⟨⟨3, by decide⟩, rfl⟩) (fun _ _ => rfl)
  | ⟨0, _⟩ => absurd rfl he
  | ⟨1, _⟩ => absurd rfl he
  | ⟨2, _⟩ => absurd rfl he
  | ⟨3, _⟩ => absurd rfl he

private def p4Ldec (s : Fin p4DAG.numV) (_ : s ∈ p4DAG.sinks) :
    ({ e' : Fin p4DAG.numE // p4DAG.head e' = s } → (Fin 3 → ZMod 2)) →ₗ[ZMod 2]
      (Fin 2 → ZMod 2) :=
  match s with
  | ⟨5, _⟩ =>
    mkZ2Lin
      (fun y i =>
        let x1 := y ⟨⟨4, by decide⟩, rfl⟩
        let x2 := y ⟨⟨5, by decide⟩, rfl⟩
        if i.1 = 0 then x2 ⟨0, by decide⟩ + x1 ⟨0, by decide⟩
        else x1 ⟨1, by decide⟩ + x2 ⟨2, by decide⟩)
      (fun x y => by funext i; fin_cases i <;> simp only [Pi.add_apply, ↓reduceIte, one_ne_zero] <;> ring)
  | ⟨6, _⟩ =>
    mkZ2Lin
      (fun y i =>
        let x2 := y ⟨⟨6, by decide⟩, rfl⟩
        let x3 := y ⟨⟨7, by decide⟩, rfl⟩
        if i.1 = 0 then x2 ⟨0, by decide⟩ + x3 ⟨0, by decide⟩
        else x3 ⟨2, by decide⟩ + x2 ⟨1, by decide⟩)
      (fun x y => by funext i; fin_cases i <;> simp only [Pi.add_apply, ↓reduceIte, one_ne_zero] <;> ring)
  | ⟨7, _⟩ =>
    mkZ2Lin
      (fun y i =>
        let x3 := y ⟨⟨8, by decide⟩, rfl⟩
        let x4 := y ⟨⟨9, by decide⟩, rfl⟩
        if i.1 = 0 then x3 ⟨1, by decide⟩ + x4 ⟨0, by decide⟩
        else x3 ⟨2, by decide⟩ + x4 ⟨1, by decide⟩)
      (fun x y => by funext i; fin_cases i <;> simp only [Pi.add_apply, ↓reduceIte, one_ne_zero] <;> ring)
  | _ => 0

/-- The blocklength-3 code `p4Code` is binary linear over `ZMod 2`. -/
lemma p4Code_isBinaryLinear : WiretapCode.IsBinaryLinear (k := 2) p4Code := by
  refine ⟨4, p4BitsEquiv, p4MsgEquiv, p4KeyEquiv, p4Lsrc, p4Lrel, p4Ldec, ?_, ?_, ?_⟩
  · intro msg r e hs
    have he_cases : e = ⟨0, by decide⟩ ∨ e = ⟨1, by decide⟩ ∨
        e = ⟨2, by decide⟩ ∨ e = ⟨3, by decide⟩ := by
      fin_cases e <;> first | (exfalso; revert hs; decide) | simp
    have hz0 : z2ToBool (0 : ZMod 2) = false := rfl
    rcases he_cases with rfl | rfl | rfl | rfl <;>
      (funext idx; fin_cases idx <;>
        dsimp only [p4Code, p4BitsEquiv, p4MsgEquiv, p4Lsrc, mkZ2Lin,
          LinearMap.coe_mk, AddHom.coe_mk, Equiv.coe_fn_mk] <;>
        simp only [z2ToBool_add, z2ToBool_boolToZ2, hz0, Fin.val_zero, Fin.val_one,
          ↓reduceIte, one_ne_zero] <;>
        first | exact (z2ToBool_boolToZ2 _).symm | exact congrArg _ (z2ToBool_boolToZ2 _).symm)
  · intro e hs y
    have he_cases : e = ⟨4, by decide⟩ ∨ e = ⟨5, by decide⟩ ∨ e = ⟨6, by decide⟩ ∨
        e = ⟨7, by decide⟩ ∨ e = ⟨8, by decide⟩ ∨ e = ⟨9, by decide⟩ := by
      fin_cases e <;> first | (exfalso; exact hs rfl) | simp
    rcases he_cases with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (funext idx
       simp only [p4Code, p4BitsEquiv, p4Lrel, mkZ2Lin, LinearMap.coe_mk, AddHom.coe_mk,
         Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, z2ToBool_boolToZ2])
  · intro s hs y
    have hs_cases : s = ⟨5, by decide⟩ ∨ s = ⟨6, by decide⟩ ∨ s = ⟨7, by decide⟩ := by
      fin_cases s <;> first | (exfalso; revert hs; decide) | simp
    rcases hs_cases with rfl | rfl | rfl <;>
      simp only [p4Code, p4BitsEquiv, p4MsgEquiv, p4Ldec, mkZ2Lin, LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.coe_fn_symm_mk, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero,
        z2ToBool_add, z2ToBool_boolToZ2]

/-- **Proposition 1 (`prop:p4`):**
For the 3-sink `P_4` source-tap network:
1. `C_s^w(p4DAG) = C_s^p(p4DAG) = 2/3`.
2. The edge-removal cut-set bound is `U = 1` at every sink.
3. There exists a blocklength-3 binary linear code (`p4Code`) with `2^2 = 4` messages
   (exact rate `2/3`), zero decoding error at every sink, and exact perfect secrecy
   (`I(M; Y_Z) = 0`) at every wiretap set. -/
theorem proposition1_p4_separation :
    weakSecrecyCap p4DAG = 2 / 3 ∧
    perfectSecrecyCap p4DAG = 2 / 3 ∧
    (∀ t (ht : t ∈ p4DAG.sinks),
      p4DAG.edgeRemovalBound t (fun h => p4DAG.source_not_sink (h ▸ ht)) = 1) ∧
    ∃ c : WiretapCode p4DAG 3 (2 ^ 2),
      c.IsBinaryLinear ∧
      (∀ t (ht : t ∈ p4DAG.sinks), c.sinkErrorProb t ht = 0) ∧
      (∀ Z ∈ p4DAG.wiretaps, c.wiretapLeakage Z = 0) := by
  have hge : (2 : ℝ) / 3 ≤ perfectSecrecyCap p4DAG := by
    have h1 := perfectSecrecyCap_ge_of_single_code (by decide : 0 < 3) p4Code
      p4Code_error_zero p4Code_leakage_zero
    have hlog4 : log2 ((4 : ℕ) : ℝ) = 2 := by
      unfold log2
      have h4 : ((4 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [h4, Real.log_pow]
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      push_cast; field_simp
    rw [hlog4] at h1
    simpa using h1
  have hle_w : weakSecrecyCap p4DAG ≤ 2 / 3 := p4_weakSecrecyCap_le
  have hchain : perfectSecrecyCap p4DAG ≤ weakSecrecyCap p4DAG :=
    le_trans (perfectSecrecyCap_le_zeroErrorStrong p4DAG) (zeroErrorStrongSecrecyCap_le_weak p4DAG)
  exact ⟨by linarith, by linarith, p4DAG_edgeRemovalBound_eq_one,
    ⟨p4Code, p4Code_isBinaryLinear, p4Code_error_zero, p4Code_leakage_zero⟩⟩

end InfoTheory.PaperProofs.SecureNetworkCodingWiretap
