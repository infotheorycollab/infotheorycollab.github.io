import InfoTheory.PaperProofs.HierarchicalSecureAggregationDropoutsSupport.EntropyCalculus
import Mathlib.Topology.MetricSpace.Basic

/-!
# System Model for Two-Round Hierarchical Secure Aggregation With Dropouts

Exact formalization of Section II-A (`sec:model-def`) of the manuscript:
- Admissible parameter tuples `(U, U₀, V, V₀, T)` and derived quantities (`a, r, h, k, d, p, L_b, ...`)
- Admissible dropout patterns `P = ((A_u), B, (C_u), D)`
- Two-round deterministic schemes over arbitrary finite fields `Fq` and blocklengths `L ≥ 1`
- Decodability (2), delayed-packet server privacy (3), and relay privacy (4)
- Realized rate set `R_real`, its closure `R_real_cl`, and the achievable rate region `R_star`
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts

/-- Admissibility condition (1): `2 ≤ U₀ < U`, `1 ≤ V₀ < V`, `0 ≤ T < (U₀ - 1) * V₀`. -/
def Admissible (U U₀ V V₀ T : ℕ) : Prop :=
  2 ≤ U₀ ∧ U₀ < U ∧ 1 ≤ V₀ ∧ V₀ < V ∧ T < (U₀ - 1) * V₀

/-- Positive part `(z)_+ = max 0 z`. -/
noncomputable def posPart (z : ℝ) : ℝ := max 0 z

/-- Derived integer parameters from `(U, U₀, V, V₀, T)`. -/
def aParam (V₀ T : ℕ) : ℕ := T / V₀
def rParam (V₀ T : ℕ) : ℕ := T % V₀
def hParam (U₀ V₀ T : ℕ) : ℕ := U₀ - aParam V₀ T
def kParam (U₀ V₀ T : ℕ) : ℕ := U₀ * V₀ - T
def dParam (U V : ℕ) : ℕ := max U V
def pParam (U V T : ℕ) : ℕ := T + max U (V + 1)

/-- Vertex parameters for `b ∈ {0, r}`: `m_b = V₀ - b`, `s_b = a m_b + r - b`, `L_b = U₀ m_b - s_b`. -/
def mVertex (V₀ b : ℕ) : ℕ := V₀ - b
def sVertex (V₀ T b : ℕ) : ℕ := aParam V₀ T * mVertex V₀ b + rParam V₀ T - b
def LVertex (U₀ V₀ T b : ℕ) : ℕ := U₀ * mVertex V₀ b - sVertex V₀ T b

/-- Chaining counts `τ_r = min(T, (a+1)(r+1))` and `τ_r^sw = min(T, a(r+1))`. -/
def tauR (V₀ T : ℕ) : ℕ := min T ((aParam V₀ T + 1) * (rParam V₀ T + 1))
def tauRSw (V₀ T : ℕ) : ℕ := min T (aParam V₀ T * (rParam V₀ T + 1))

/-- Effective second-round rates `y_eff`, `u_eff`, and cut slack `ε(x, y)`. -/
noncomputable def yEff (V₀ : ℕ) (x y : ℝ) : ℝ := min y ((V₀ : ℝ) * x)
noncomputable def uEff (V₀ T : ℕ) (x y : ℝ) : ℝ := min y (((V₀ - rParam V₀ T : ℕ) : ℝ) * x)
noncomputable def epsCut (U₀ V₀ T : ℕ) (x y : ℝ) : ℝ :=
  posPart (((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ x y + uEff V₀ T x y - 1)

/-- First-round reconstruction factors `rec_I(x, y)` and `rec_II(x, y)`. -/
noncomputable def recI (U U₀ V V₀ T : ℕ) (x y : ℝ) : ℝ :=
  let h := (hParam U₀ V₀ T : ℝ)
  let r := rParam V₀ T
  max (U : ℝ)
    (max ((V : ℝ) + (if r = 0 then (1 : ℝ) else 0) / h)
         ((V : ℝ) + posPart (1 - uEff V₀ T x y) / (h - 1)))

noncomputable def recII (U U₀ V V₀ T : ℕ) (x y : ℝ) : ℝ :=
  let h := (hParam U₀ V₀ T : ℝ)
  max (U : ℝ)
    (max ((V : ℝ) + 1 / h)
         ((V : ℝ) + posPart (1 - uEff V₀ T x y) / (h - 1)))

/-- Unimodular converse `B_r^{xy}(x, y)` (Eq. 17) and Colluder-Switching `B_r^{sw}(x, y)` (Eq. 23). -/
noncomputable def B_r_xy (U U₀ V₀ T : ℕ) (x y : ℝ) : ℝ :=
  (1 + ((U - 1 : ℕ) : ℝ) * posPart (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ x y)) /
    ((V₀ - rParam V₀ T : ℕ) : ℝ)

noncomputable def B_r_sw (U U₀ V₀ T : ℕ) (x y : ℝ) : ℝ :=
  (1 + posPart ((U : ℝ) * posPart (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * yEff V₀ x y) -
      epsCut U₀ V₀ T x y)) /
    ((V₀ - rParam V₀ T : ℕ) : ℝ)

/-- Han-splitting quantities `H_han(y)` and `D_han(y)`. -/
noncomputable def H_han (U₀ V₀ T : ℕ) (y : ℝ) : ℝ :=
  ((V₀ : ℝ) / ((V₀ - rParam V₀ T : ℕ) : ℝ)) *
    posPart (1 - ((hParam U₀ V₀ T - 1 : ℕ) : ℝ) * y)

noncomputable def D_han (U U₀ V V₀ T : ℕ) (y : ℝ) : ℝ :=
  max (U : ℝ) ((V : ℝ) + H_han U₀ V₀ T y)

/-- Separation thresholds `U_Z^*` and `U_Σ^*` (Eqs. 27–28). -/
noncomputable def U_Z_star (U₀ V V₀ T : ℕ) : ℝ :=
  let a := aParam V₀ T
  let r := rParam V₀ T
  let h := hParam U₀ V₀ T
  let L0 := (LVertex U₀ V₀ T 0 : ℝ)
  let Lr := (LVertex U₀ V₀ T r : ℝ)
  let ind : ℝ := if 1 ≤ a then 1 else 0
  max (U₀ : ℝ) (max (V : ℝ)
    ((Lr * ((T : ℝ) + L0) - L0 * (((h - 1 : ℕ) : ℝ) + ind)) /
      (((h - 1 : ℕ) : ℝ) * (r : ℝ))))

noncomputable def U_Sigma_star (U₀ V V₀ T : ℕ) : ℝ :=
  let r := rParam V₀ T
  let h := hParam U₀ V₀ T
  let L0 := (LVertex U₀ V₀ T 0 : ℝ)
  let Lr := (LVertex U₀ V₀ T r : ℝ)
  let tr := (tauR V₀ T : ℝ)
  let trsw := (tauRSw V₀ T : ℝ)
  max (U₀ : ℝ) (max (V : ℝ)
    ((Lr * ((T : ℝ) * (L0 + (T : ℝ) - 1) + tr) - L0 * (tr * ((h - 1 : ℕ) : ℝ) + trsw)) /
      (tr * ((h - 1 : ℕ) : ℝ) * (r : ℝ))))

/-- Unlimited-`(x, y)` converse `R_Z^∞(U, U₀, T)` (Eq. 34). -/
noncomputable def R_Z_inf (U U₀ T : ℕ) : ℝ :=
  let k := (U₀ - T : ℕ)
  ((U + 1 : ℕ) : ℝ) / (k : ℝ) +
    posPart ((k : ℝ) - (T : ℝ) - 2) / ((k : ℝ) * ((U - T - 2 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ))

/-- Basic arithmetic facts under `Admissible U U₀ V V₀ T`. -/
lemma admissible_facts {U U₀ V V₀ T : ℕ} (hadm : Admissible U U₀ V V₀ T) :
    aParam V₀ T ≤ U₀ - 2 ∧
    rParam V₀ T < V₀ ∧
    aParam V₀ T * V₀ + rParam V₀ T = T ∧
    2 ≤ hParam U₀ V₀ T ∧
    hParam U₀ V₀ T ≤ U - aParam V₀ T - 1 ∧
    LVertex U₀ V₀ T 0 = kParam U₀ V₀ T ∧
    LVertex U₀ V₀ T (rParam V₀ T) = hParam U₀ V₀ T * (V₀ - rParam V₀ T) ∧
    1 ≤ LVertex U₀ V₀ T (rParam V₀ T) ∧
    LVertex U₀ V₀ T (rParam V₀ T) ≤ LVertex U₀ V₀ T 0 := by
  rcases hadm with ⟨hU0, hUU0, hV0, hVV0, hT⟩
  have hdiv : aParam V₀ T * V₀ + rParam V₀ T = T := by
    unfold aParam rParam; rw [mul_comm]; exact Nat.div_add_mod T V₀
  have hr : rParam V₀ T < V₀ := Nat.mod_lt T (by omega)
  have ha : aParam V₀ T ≤ U₀ - 2 := by
    have : aParam V₀ T * V₀ < (U₀ - 1) * V₀ := by omega
    have hlt : aParam V₀ T < U₀ - 1 := Nat.lt_of_mul_lt_mul_right this
    omega
  have hh : 2 ≤ hParam U₀ V₀ T := by unfold hParam; omega
  have hhu : hParam U₀ V₀ T ≤ U - aParam V₀ T - 1 := by unfold hParam; omega
  have hL0 : LVertex U₀ V₀ T 0 = kParam U₀ V₀ T := by
    unfold LVertex sVertex mVertex kParam
    simp only [Nat.sub_zero]
    rw [hdiv]
  have hLr : LVertex U₀ V₀ T (rParam V₀ T) = hParam U₀ V₀ T * (V₀ - rParam V₀ T) := by
    unfold LVertex sVertex mVertex hParam
    simp only [Nat.add_sub_cancel]
    rw [Nat.sub_mul]
  have hLr_pos : 1 ≤ LVertex U₀ V₀ T (rParam V₀ T) := by
    rw [hLr]
    have h1 : 1 ≤ V₀ - rParam V₀ T := by omega
    exact Nat.mul_pos (by omega) h1
  have hLr_le_L0 : LVertex U₀ V₀ T (rParam V₀ T) ≤ LVertex U₀ V₀ T 0 := by
    rw [hLr, hL0]
    unfold kParam hParam
    have h1 : (U₀ - aParam V₀ T) * (V₀ - rParam V₀ T) + (U₀ - aParam V₀ T - 1) * rParam V₀ T + T =
        U₀ * V₀ := by
      have : (U₀ - aParam V₀ T) * (V₀ - rParam V₀ T) + (U₀ - aParam V₀ T) * rParam V₀ T =
          (U₀ - aParam V₀ T) * V₀ := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (le_of_lt hr)]
      have h2 : (U₀ - aParam V₀ T) * V₀ = U₀ * V₀ - aParam V₀ T * V₀ := Nat.sub_mul U₀ (aParam V₀ T) V₀
      have h3 : (U₀ - aParam V₀ T) * rParam V₀ T =
          (U₀ - aParam V₀ T - 1) * rParam V₀ T + rParam V₀ T := by
        have : U₀ - aParam V₀ T = (U₀ - aParam V₀ T - 1) + 1 := by omega
        conv_lhs => rw [this, Nat.add_mul, one_mul]
      have h4 : aParam V₀ T * V₀ ≤ U₀ * V₀ := Nat.mul_le_mul_right V₀ (by omega)
      omega
    omega
  exact ⟨ha, hr, hdiv, hh, hhu, hL0, hLr, hLr_pos, hLr_le_L0⟩

/-- Users are pairs `(u, v) : Fin U × Fin V`. -/
abbrev User (U V : ℕ) := Fin U × Fin V

/-- Cluster `M_u` of relay `u`. -/
def cluster {U V : ℕ} (u : Fin U) : Finset (User U V) :=
  Finset.univ.image (fun v : Fin V => (u, v))

lemma card_cluster {U V : ℕ} (u : Fin U) : (cluster (U := U) (V := V) u).card = V := by
  unfold cluster
  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
  simp

/-- An admissible dropout pattern `P = ((A_u), B, (C_u), D)`. -/
structure AdmissiblePattern (U U₀ V V₀ : ℕ) where
  A_u : Fin U → Finset (Fin V)
  hA : ∀ u, V₀ ≤ (A_u u).card
  B : Finset (Fin U)
  hB : U₀ ≤ B.card
  C_u : Fin U → Finset (Fin V)
  hC_sub : ∀ u ∈ B, C_u u ⊆ A_u u
  hC_card : ∀ u ∈ B, V₀ ≤ (C_u u).card
  D : Finset (Fin U)
  hD_sub : D ⊆ B
  hD_card : U₀ ≤ D.card

/-- Surviving user set `A = ⋃_{u ∈ B} ({u} × A_u)`. -/
def AdmissiblePattern.A_set {U U₀ V V₀ : ℕ} (P : AdmissiblePattern U U₀ V V₀) :
    Finset (User U V) :=
  Finset.univ.filter (fun i => i.1 ∈ P.B ∧ i.2 ∈ P.A_u i.1)

/-- A valid two-round hierarchical secure aggregation scheme over a finite field `Fq`
    of blocklength `L ≥ 1`. -/
structure Scheme (U U₀ V V₀ T : ℕ) where
  Fq : Type
  [instField : Field Fq]
  [instFintypeFq : Fintype Fq]
  [instDecEqFq : DecidableEq Fq]
  L : ℕ
  hL : 1 ≤ L
  ZSigmaType : Type
  [instFintypeZSigma : Fintype ZSigmaType]
  [instNonemptyZSigma : Nonempty ZSigmaType]
  P_Z : ProbDist ZSigmaType
  ZType : User U V → Type
  [instFintypeZ : ∀ i, Fintype (ZType i)]
  keyAssign : ∀ i, ZSigmaType → ZType i
  X1Type : Type
  [instFintypeX1 : Fintype X1Type]
  [instNonemptyX1 : Nonempty X1Type]
  Y1Type : Type
  [instFintypeY1 : Fintype Y1Type]
  [instNonemptyY1 : Nonempty Y1Type]
  X2Type : Type
  [instFintypeX2 : Fintype X2Type]
  [instNonemptyX2 : Nonempty X2Type]
  Y2Type : Type
  [instFintypeY2 : Fintype Y2Type]
  [instNonemptyY2 : Nonempty Y2Type]
  f1 : ∀ i : User U V, (Fin L → Fq) → ZType i → X1Type
  g1 : ∀ _ : Fin U, (A_u : Finset (Fin V)) → (∀ _ : A_u, X1Type) → Y1Type
  f2 : ∀ i : User U V, (Fin L → Fq) → ZType i → Finset (User U V) → X2Type
  g2 : ∀ _ : Fin U, (C_u : Finset (Fin V)) → Finset (User U V) → (∀ _ : C_u, X2Type) → Y2Type

attribute [instance] Scheme.instField Scheme.instFintypeFq Scheme.instDecEqFq
  Scheme.instFintypeZSigma Scheme.instNonemptyZSigma Scheme.instFintypeZ
  Scheme.instFintypeX1 Scheme.instNonemptyX1 Scheme.instFintypeY1 Scheme.instNonemptyY1
  Scheme.instFintypeX2 Scheme.instNonemptyX2 Scheme.instFintypeY2 Scheme.instNonemptyY2

namespace Scheme

variable {U U₀ V V₀ T : ℕ} (S : Scheme U U₀ V V₀ T)

/-- Sample space `Ω = (User U V → Fin L → Fq) × ZSigmaType`. -/
abbrev Ω := (User U V → Fin S.L → S.Fq) × S.ZSigmaType

/-- Joint probability distribution `P = Uniform(W_M) × P_Z(Z_Σ)`. -/
noncomputable def dist : ProbDist S.Ω :=
  (ProbDist.uniform : ProbDist (User U V → Fin S.L → S.Fq)).prod S.P_Z

/-- Field size `q = |Fq| ≥ 2` and positive scaling factor `log₂ q > 0`. -/
lemma card_Fq_ge_two : 2 ≤ Fintype.card S.Fq := Fintype.one_lt_card

lemma log2_card_Fq_pos : 0 < log2 (Fintype.card S.Fq : ℝ) := by
  unfold log2
  have hq : (1 : ℝ) < (Fintype.card S.Fq : ℝ) := by exact_mod_cast (by have := S.card_Fq_ge_two; omega)
  exact div_pos (Real.log_pos hq) (Real.log_pos (by norm_num))

lemma L_log2_pos : 0 < (S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ) := by
  have hL : (0 : ℝ) < (S.L : ℝ) := by exact_mod_cast (by have := S.hL; omega)
  exact mul_pos hL S.log2_card_Fq_pos

/-- Random variables of the scheme. -/
def W_all (ω : S.Ω) : User U V → Fin S.L → S.Fq := ω.1
def W_rv (i : User U V) (ω : S.Ω) : Fin S.L → S.Fq := ω.1 i
def ZSigma_rv (ω : S.Ω) : S.ZSigmaType := ω.2
def Z_rv (i : User U V) (ω : S.Ω) : S.ZType i := S.keyAssign i ω.2

def sumSet (A : Finset (User U V)) (ω : S.Ω) : Fin S.L → S.Fq :=
  fun l => ∑ i ∈ A, ω.1 i l

def K_T (Tset : Finset (User U V)) (ω : S.Ω) :
    (∀ _ : Tset, Fin S.L → S.Fq) × (∀ i : Tset, S.ZType i.1) :=
  (fun i => ω.1 i.1, fun i => S.Z_rv i.1 ω)

def X1_rv (i : User U V) (ω : S.Ω) : S.X1Type := S.f1 i (ω.1 i) (S.Z_rv i ω)

def Y1_rv (u : Fin U) (A_u : Finset (Fin V)) (ω : S.Ω) : S.Y1Type :=
  S.g1 u A_u (fun v => S.X1_rv (u, v.1) ω)

def X2_rv (i : User U V) (A : Finset (User U V)) (ω : S.Ω) : S.X2Type :=
  S.f2 i (ω.1 i) (S.Z_rv i ω) A

def Y2_rv (u : Fin U) (C_u : Finset (Fin V)) (A : Finset (User U V)) (ω : S.Ω) : S.Y2Type :=
  S.g2 u C_u A (fun v => S.X2_rv (u, v.1) A ω)

def Y1_all (P : AdmissiblePattern U U₀ V V₀) (ω : S.Ω) : Fin U → S.Y1Type :=
  fun u => S.Y1_rv u (P.A_u u) ω

def Y1_B (P : AdmissiblePattern U U₀ V V₀) (ω : S.Ω) : ∀ _ : P.B, S.Y1Type :=
  fun u => S.Y1_rv u.1 (P.A_u u.1) ω

def Y2_B (P : AdmissiblePattern U U₀ V V₀) (ω : S.Ω) : ∀ _ : P.B, S.Y2Type :=
  fun u => S.Y2_rv u.1 (P.C_u u.1) P.A_set ω

def Y2_D (P : AdmissiblePattern U U₀ V V₀) (ω : S.Ω) : ∀ _ : P.D, S.Y2Type :=
  fun u => S.Y2_rv u.1 (P.C_u u.1) P.A_set ω

def X1_cluster (u : Fin U) (ω : S.Ω) : Fin V → S.X1Type :=
  fun v => S.X1_rv (u, v) ω

def X2_cluster (u : Fin U) (A : Finset (User U V)) (ω : S.Ω) :
    ∀ _ : (Finset.univ.filter fun v : Fin V => (u, v) ∈ A), S.X2Type :=
  fun v => S.X2_rv (u, v.1) A ω

/-- Validity of a scheme: Decodability (2), Server Privacy (3), and Relay Privacy (4). -/
structure IsValid : Prop where
  dec : ∀ (P : AdmissiblePattern U U₀ V V₀),
    rvHc S.dist (S.sumSet P.A_set) (fun ω => (S.Y1_B P ω, S.Y2_D P ω)) = 0
  srv_priv : ∀ (P : AdmissiblePattern U U₀ V V₀) (Tset : Finset (User U V)),
    Tset.card ≤ T →
    rvIc S.dist S.W_all (fun ω => (S.Y1_all P ω, S.Y2_B P ω))
      (fun ω => (S.sumSet P.A_set ω, S.K_T Tset ω)) = 0
  rel_priv : ∀ (P : AdmissiblePattern U U₀ V V₀) (u : Fin U) (Tset : Finset (User U V)),
    Tset.card ≤ T →
    rvIc S.dist S.W_all (fun ω => (S.X1_cluster u ω, S.X2_cluster u P.A_set ω))
      (S.K_T Tset) = 0

/-- Normalized realized communication and key rates. -/
noncomputable def R_X1 : ℝ :=
  log2 (Fintype.card S.X1Type : ℝ) / ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))

noncomputable def R_Y1 : ℝ :=
  log2 (Fintype.card S.Y1Type : ℝ) / ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))

noncomputable def xRate : ℝ :=
  log2 (Fintype.card S.X2Type : ℝ) / ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))

noncomputable def yRate : ℝ :=
  log2 (Fintype.card S.Y2Type : ℝ) / ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))

noncomputable def R_Z : ℝ :=
  if h : (Finset.univ : Finset (User U V)).Nonempty then
    (Finset.univ.sup' h (fun i => rvH S.dist (S.Z_rv i))) /
      ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))
  else 0

noncomputable def R_Sigma : ℝ :=
  rvH S.dist S.ZSigma_rv / ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ))

/-- Realized 6-tuple `(R_{X_1}, R_{Y_1}, x, y, R_Z, R_Σ) ∈ ℝ^6`. -/
noncomputable def rateTuple : Fin 6 → ℝ
  | 0 => S.R_X1
  | 1 => S.R_Y1
  | 2 => S.xRate
  | 3 => S.yRate
  | 4 => S.R_Z
  | 5 => S.R_Sigma

lemma rvH_Z_le_R_Z (i : User U V) :
    rvH S.dist (S.Z_rv i) ≤ S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) := by
  have hne : (Finset.univ : Finset (User U V)).Nonempty := ⟨i, Finset.mem_univ i⟩
  unfold R_Z
  rw [dite_eq_left hne, div_mul_cancel₀ _ (ne_of_gt S.L_log2_pos)]
  exact Finset.le_sup' (f := fun j => rvH S.dist (S.Z_rv j)) (Finset.mem_univ i)

lemma rvHc_Z_le_R_Z {γ : Type*} [Fintype γ] (i : User U V) (C : S.Ω → γ) :
    rvHc S.dist (S.Z_rv i) C ≤ S.R_Z * ((S.L : ℝ) * log2 (Fintype.card S.Fq : ℝ)) :=
  le_trans (rvHc_le_rvH S.dist (S.Z_rv i) C) (S.rvH_Z_le_R_Z i)

end Scheme

/-- Set `R_real` of realized rate 6-tuples of valid schemes. -/
def R_real (U U₀ V V₀ T : ℕ) : Set (Fin 6 → ℝ) :=
  { r | ∃ S : Scheme U U₀ V V₀ T, S.IsValid ∧ S.rateTuple = r }

/-- Closure `cl(R_real)` in `ℝ^6`. -/
def R_real_cl (U U₀ V V₀ T : ℕ) : Set (Fin 6 → ℝ) :=
  closure (R_real U U₀ V V₀ T)

/-- Achievable upper-budget rate region `R* = cl(R_real + ℝ_≥0^6)`. -/
def R_star (U U₀ V V₀ T : ℕ) : Set (Fin 6 → ℝ) :=
  closure { r | ∃ r' ∈ R_real U U₀ V V₀ T, ∀ i : Fin 6, r' i ≤ r i }

/-- Any continuous, componentwise-monotone inequality `0 ≤ F(r)` holding on `R_real`
    automatically extends to the entire achievable region `R_star`. -/
theorem R_star_of_continuous_monotone {U U₀ V V₀ T : ℕ}
    (F : (Fin 6 → ℝ) → ℝ)
    (hcont : Continuous F)
    (hmono : ∀ r' r : Fin 6 → ℝ, (∀ i, r' i ≤ r i) → F r' ≤ F r)
    (hreal : ∀ r' ∈ R_real U U₀ V V₀ T, 0 ≤ F r') :
    ∀ r ∈ R_star U U₀ V V₀ T, 0 ≤ F r := by
  have hsub : { r | ∃ r' ∈ R_real U U₀ V V₀ T, ∀ i : Fin 6, r' i ≤ r i } ⊆
      { r | 0 ≤ F r } := by
    rintro r ⟨r', hr', hle⟩
    exact le_trans (hreal r' hr') (hmono r' r hle)
  have hclosed : IsClosed { r : Fin 6 → ℝ | 0 ≤ F r } :=
    isClosed_Ici.preimage hcont
  exact closure_minimal hsub hclosed

end InfoTheory.PaperProofs.HierarchicalSecureAggregationDropouts
