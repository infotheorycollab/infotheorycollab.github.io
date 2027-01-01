import InfoTheory.Bridge.CoverThomas
import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.MetricSpace.Basic

/-!
# Model, Operational Regions, and Deterministic Sections for VLSA

Formalizes Section II (Definitions 1 and 2) of
"Individual Key Rates in Vector Linear Secure Aggregation: Geometry and Nonlinearity":
- Ambient finite-space Shannon entropy calculus (`H2`, `H2Cond`, `I2`, `I2Cond`, `Hq`, `HqCond`, `Iq`, `IqCond`)
- Reduced VLSA instances `(F, G)` over a finite field `Fq`
- Valid VLSA schemes, entropy-rate and fixed-length capacity regions (`R_ind`, `R_ind_fix`, `R_joint`, `R_joint_fix`),
  vector-linear capacity region (`R_lin`, `R_lin_L`), and symmetric capacities (`R_Z_star`, `R_Z_lin_star`, `R_Z_bin_star`)
- Binary rank-increment polyhedron `P_bin` and subset-cut polyhedron `P_cut`
- Deterministic sections `DetSection`, normalized coordinate entropy vectors `h(s)`, and `H_set`
- Adapted basis `H = [H_1 | H_2]` and linear matrix pencils
-/

open scoped BigOperators
open InfoTheory InfoTheory.Bridge

namespace InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry

/-! ### 1. Ambient Entropy Calculus -/

section AmbientEntropy

variable {Ω α β γ δ : Type*} [Fintype Ω] [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]

/-- Shannon entropy (in bits) of a random variable `f : Ω → α` under `P : ProbDist Ω`. -/
noncomputable def H2 (P : ProbDist Ω) (f : Ω → α) : ℝ :=
  shannonEntropy (P.map f)

/-- Conditional Shannon entropy (in bits) `H_2(f | g) = H_2(f, g) - H_2(g)`. -/
noncomputable def H2Cond (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  H2 P (fun ω => (f ω, g ω)) - H2 P g

/-- Mutual information (in bits) `I_2(f; g) = H_2(f) + H_2(g) - H_2(f, g)`. -/
noncomputable def I2 (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  H2 P f + H2 P g - H2 P (fun ω => (f ω, g ω))

/-- Conditional mutual information (in bits) `I_2(f; g | h)`. -/
noncomputable def I2Cond (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) : ℝ :=
  H2 P (fun ω => (f ω, h ω)) + H2 P (fun ω => (g ω, h ω)) -
    H2 P (fun ω => (f ω, g ω, h ω)) - H2 P h

/-- Base-`q` entropy `H_q(f) = H_2(f) / log_2(q)`. -/
noncomputable def Hq (q : ℕ) (P : ProbDist Ω) (f : Ω → α) : ℝ :=
  H2 P f / log2 q

/-- Base-`q` conditional entropy `H_q(f | g)`. -/
noncomputable def HqCond (q : ℕ) (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  H2Cond P f g / log2 q

/-- Base-`q` mutual information `I_q(f; g)`. -/
noncomputable def Iq (q : ℕ) (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) : ℝ :=
  I2 P f g / log2 q

/-- Base-`q` conditional mutual information `I_q(f; g | h)`. -/
noncomputable def IqCond (q : ℕ) (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) : ℝ :=
  I2Cond P f g h / log2 q

lemma probDist_ext {P Q : ProbDist α} (h : ∀ a, P.pmf a = Q.pmf a) : P = Q := by
  cases P; cases Q; simp only [ProbDist.mk.injEq]; exact funext h

lemma log2_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) : 0 < log2 q := by
  unfold log2
  apply div_pos
  · exact Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  · exact Real.log_pos (by norm_num)

lemma H2_nonneg (P : ProbDist Ω) (f : Ω → α) : 0 ≤ H2 P f := by
  unfold H2 shannonEntropy
  apply Finset.sum_nonneg
  intro a _
  apply negPLogP_nonneg
  have hle : (P.map f).pmf a ≤ ∑ x : α, (P.map f).pmf x :=
    Finset.single_le_sum (fun x _ => (P.map f).nonneg x) (Finset.mem_univ a)
  linarith [(P.map f).sum_one]

lemma H2_map_le (P : ProbDist Ω) (f : Ω → α) (φ : α → β) :
    H2 P (φ ∘ f) ≤ H2 P f := by
  unfold H2
  rw [← map_comp_eq]
  exact shannonEntropy_map_le φ (P.map f)

lemma H2_congr_equiv (P : ProbDist Ω) (f : Ω → α) (e : α ≃ β) :
    H2 P (e ∘ f) = H2 P f := by
  unfold H2
  rw [← map_comp_eq]
  exact shannonEntropy_map_equiv e (P.map f)

lemma H2_pair_symm (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    H2 P (fun ω => (f ω, g ω)) = H2 P (fun ω => (g ω, f ω)) := by
  have h := H2_congr_equiv P (fun ω => (f ω, g ω)) (Equiv.prodComm α β)
  simpa [Function.comp_def] using h.symm

lemma H2_le_pair_left (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    H2 P f ≤ H2 P (fun ω => (f ω, g ω)) :=
  H2_map_le P (fun ω => (f ω, g ω)) Prod.fst

lemma H2_le_pair_right (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    H2 P g ≤ H2 P (fun ω => (f ω, g ω)) :=
  H2_map_le P (fun ω => (f ω, g ω)) Prod.snd

lemma H2_pair_le_add (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) :
    H2 P (fun ω => (f ω, g ω)) ≤ H2 P f + H2 P g := by
  unfold H2
  have hsub := shannonEntropy_subadd (P.map (fun ω => (f ω, g ω)))
  have hfst : (P.map (fun ω => (f ω, g ω))).fst = P.map f := by
    classical
    apply probDist_ext; intro a
    simp only [ProbDist.fst, ProbDist.map]
    rw [Finset.sum_comm]
    congr 1; ext ω
    by_cases h : f ω = a
    · subst h
      simp [Prod.mk.injEq]
    · simp [h]
  have hsnd : (P.map (fun ω => (f ω, g ω))).snd = P.map g := by
    classical
    apply probDist_ext; intro b
    simp only [ProbDist.snd, ProbDist.map]
    rw [Finset.sum_comm]
    congr 1; ext ω
    by_cases h : g ω = b
    · subst h
      simp [Prod.mk.injEq]
    · simp [h]
  rw [hfst, hsnd] at hsub
  exact hsub

lemma I2Cond_nonneg (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    0 ≤ I2Cond P f g h := by
  unfold I2Cond H2
  have hcm := condMutualInfo_nonneg (P.map (fun ω => (f ω, g ω, h ω)))
  unfold condMutualInfo at hcm
  have h1 : (P.map (fun ω => (f ω, g ω, h ω))).map (fun t => (t.1, t.2.2)) =
      P.map (fun ω => (f ω, h ω)) := by
    rw [map_comp_eq]; rfl
  have h2 : (P.map (fun ω => (f ω, g ω, h ω))).map (fun t => (t.2.1, t.2.2)) =
      P.map (fun ω => (g ω, h ω)) := by
    rw [map_comp_eq]; rfl
  have h3 : (P.map (fun ω => (f ω, g ω, h ω))).map (fun t => t.2.2) = P.map h := by
    rw [map_comp_eq]; rfl
  rw [h1, h2, h3] at hcm
  exact hcm

/-- Shannon submodularity: `H(f, g, h) + H(h) ≤ H(f, h) + H(g, h)`. -/
lemma H2_submod (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    H2 P (fun ω => (f ω, g ω, h ω)) + H2 P h ≤
      H2 P (fun ω => (f ω, h ω)) + H2 P (fun ω => (g ω, h ω)) := by
  have := I2Cond_nonneg P f g h
  unfold I2Cond at this
  linarith

/-- Adding a deterministic function does not change joint entropy. -/
lemma H2_pair_det (P : ProbDist Ω) (f : Ω → α) (φ : α → β) :
    H2 P (fun ω => (f ω, φ (f ω))) = H2 P f := by
  apply le_antisymm
  · exact H2_map_le P f (fun a => (a, φ a))
  · exact H2_le_pair_left P f (φ ∘ f)

/-- Adding a deterministic function of two variables does not change joint entropy. -/
lemma H2_triple_det (P : ProbDist Ω) (f : Ω → α) (g : Ω → β) (φ : α → β → γ) :
    H2 P (fun ω => (f ω, g ω, φ (f ω) (g ω))) = H2 P (fun ω => (f ω, g ω)) := by
  apply le_antisymm
  · exact H2_map_le P (fun ω => (f ω, g ω)) (fun ab => (ab.1, ab.2, φ ab.1 ab.2))
  · exact H2_map_le P (fun ω => (f ω, g ω, φ (f ω) (g ω))) (fun t => (t.1, t.2.1))

lemma H2_uniform [Nonempty α] : H2 (ProbDist.uniform (α := α)) id = log2 (Fintype.card α) := by
  unfold H2 shannonEntropy negPLogP
  have hid : (ProbDist.uniform (α := α)).map id = ProbDist.uniform := by
    classical
    apply probDist_ext; intro a
    simp [ProbDist.map, ProbDist.uniform]
  rw [hid]
  have hcard : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hpos : (0 : ℝ) < 1 / (Fintype.card α : ℝ) := div_pos one_pos hcard
  have hnotle : ¬ (1 / (Fintype.card α : ℝ) ≤ 0) := not_le.mpr hpos
  simp only [ProbDist.uniform, hnotle, ↓reduceIte]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hlog : log2 (1 / (Fintype.card α : ℝ)) = -log2 (Fintype.card α) := by
    unfold log2
    rw [one_div, Real.log_inv, neg_div]
  rw [hlog]
  have hne : (Fintype.card α : ℝ) ≠ 0 := ne_of_gt hcard
  field_simp [hne]

lemma H2_le_log2_card [Nonempty α] (P : ProbDist Ω) (f : Ω → α) :
    H2 P f ≤ log2 (Fintype.card α) := by
  unfold H2
  have h := condEntropy_le_log2_card (P := (P.map f).prod (ProbDist.uniform (α := Unit)))
  have hce : condEntropy ((P.map f).prod (ProbDist.uniform (α := Unit))) = shannonEntropy (P.map f) := by
    unfold condEntropy
    rw [shannonEntropy_prod]
    have hsnd : ((P.map f).prod (ProbDist.uniform (α := Unit))).snd = ProbDist.uniform := by
      apply probDist_ext; intro u
      simp [ProbDist.snd, ProbDist.prod, ProbDist.uniform, (P.map f).sum_one]
    rw [hsnd]
    ring
  linarith

lemma H2_map_le_log2_card_image [DecidableEq α] (P : ProbDist Ω) (f : Ω → α)
    (S : Finset α) (hS : ∀ ω, P.pmf ω ≠ 0 → f ω ∈ S) (hSne : S.Nonempty) :
    H2 P f ≤ log2 S.card := by
  classical
  have : Nonempty {a : α // a ∈ S} := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  let g : Ω → {a : α // a ∈ S} := fun ω =>
    if h : f ω ∈ S then ⟨f ω, h⟩ else ⟨hSne.choose, hSne.choose_spec⟩
  have hmap : P.map f = (P.map g).map Subtype.val := by
    rw [map_comp_eq]
    apply probDist_ext; intro a
    simp only [ProbDist.map, Function.comp_apply]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases h0 : P.pmf ω = 0
    · simp [h0]
    · have hmem : f ω ∈ S := hS ω h0
      have hg : (g ω).1 = f ω := by simp [g, hmem]
      simp [hg]
  have hle : H2 P f ≤ H2 P g := by
    unfold H2
    rw [hmap]
    exact shannonEntropy_map_le Subtype.val (P.map g)
  have hcard : H2 P g ≤ log2 (Fintype.card {a : α // a ∈ S}) := H2_le_log2_card P g
  rw [Fintype.card_coe] at hcard
  exact hle.trans hcard

end AmbientEntropy

/-! ### 2. Reduced VLSA Instances and Rank-Increment Polyhedra -/

/-- Vertically stacked matrix `[F; G]`. -/
def stackMatrix {Fq : Type*} {M N K : ℕ}
    (F : Matrix (Fin M) (Fin K) Fq) (G : Matrix (Fin N) (Fin K) Fq) :
    Matrix (Fin M ⊕ Fin N) (Fin K) Fq :=
  Sum.elim F G

/-- A reduced Vector Linear Secure Aggregation (VLSA) instance `(F, G)` over a finite field `Fq`:
`F ∈ Fq^{M × K}` has all columns nonzero and rank `M`, and `[F; G]` has rank `M + N`. -/
structure VLSAInstance (Fq : Type*) [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (M N K : ℕ) where
  F : Matrix (Fin M) (Fin K) Fq
  G : Matrix (Fin N) (Fin K) Fq
  col_ne_zero : ∀ k : Fin K, ∃ i : Fin M, F i k ≠ 0
  rank_F : F.rank = M
  rank_FG : (stackMatrix F G).rank = M + N

namespace VLSAInstance

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] {M N K : ℕ}

/-- Codimension `d = K - M - N`. -/
def codim (_ : VLSAInstance Fq M N K) : ℕ := K - M - N

/-- Column submatrix of `F` indexed by a subset `B ⊆ Fin K`. -/
def subF (inst : VLSAInstance Fq M N K) (B : Finset (Fin K)) :
    Matrix (Fin M) {k : Fin K // k ∈ B} Fq :=
  inst.F.submatrix id Subtype.val

/-- Column submatrix of `[F; G]` indexed by a subset `B ⊆ Fin K`. -/
def subFG (inst : VLSAInstance Fq M N K) (B : Finset (Fin K)) :
    Matrix (Fin M ⊕ Fin N) {k : Fin K // k ∈ B} Fq :=
  (stackMatrix inst.F inst.G).submatrix id Subtype.val

/-- Rank `r(B) = rank([F_B; G_B])`. -/
noncomputable def subRank (inst : VLSAInstance Fq M N K) (B : Finset (Fin K)) : ℕ :=
  (inst.subFG B).rank

/-- Security rank increment `ρ(B) = rank([F_B; G_B]) - rank(F_B)`. -/
noncomputable def rho (inst : VLSAInstance Fq M N K) (B : Finset (Fin K)) : ℕ :=
  (inst.subFG B).rank - (inst.subF B).rank

/-- Indicator vector `1_I ∈ ℝ^K` of a subset `I ⊆ Fin K`. -/
def indicatorVec (I : Finset (Fin K)) : Fin K → ℝ :=
  fun k => if k ∈ I then 1 else 0

/-- Upward hull `S + ℝ_{≥ 0}^K`. -/
def upwardHull (S : Set (Fin K → ℝ)) : Set (Fin K → ℝ) :=
  {R | ∃ R' ∈ S, ∀ k, R' k ≤ R k}

/-- Binary rank-increment polyhedron `P_bin(F, G) = conv{1_I : ρ(I) = N} + ℝ_{≥ 0}^K`. -/
def P_bin (inst : VLSAInstance Fq M N K) : Set (Fin K → ℝ) :=
  upwardHull (convexHull ℝ {v : Fin K → ℝ | ∃ I : Finset (Fin K), inst.rho I = N ∧ v = indicatorVec I})

/-- Subset-cut polyhedron `P_cut(F, G) = {R ≥ 0 : ∑_{k ∈ A} R_k ≥ N - ρ(Aᶜ) ∀ A}`. -/
def P_cut (inst : VLSAInstance Fq M N K) : Set (Fin K → ℝ) :=
  {R | (∀ k, 0 ≤ R k) ∧ ∀ A : Finset (Fin K),
    ((N : ℝ) - (inst.rho Aᶜ : ℝ)) ≤ ∑ k ∈ A, R k}

/-- Minimum symmetric binary rate `R_{Z,bin}^*`. -/
noncomputable def R_Z_bin_star (inst : VLSAInstance Fq M N K) : ℝ :=
  sInf {R : ℝ | (fun _ => R) ∈ inst.P_bin}

/-- Minimum symmetric cut rate `R_{Z,cut}^*`. -/
noncomputable def R_Z_cut_star (inst : VLSAInstance Fq M N K) : ℝ :=
  sInf {R : ℝ | (fun _ => R) ∈ inst.P_cut}

end VLSAInstance

/-! ### 3. Valid VLSA Schemes and Capacity Regions (Definition 1) -/

/-- A valid VLSA scheme at blocklength `L ≥ 1` (Definition 1).
`W` is uniform on `Fq^{K × L}` and independent of the finite-alphabet keys `Z = (Z_1, …, Z_K)`. -/
structure ValidVLSAScheme {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M N K : ℕ} (inst : VLSAInstance Fq M N K) (L : ℕ) where
  hL : 0 < L
  /-- Finite key alphabet per user. -/
  KeyAlph : Fin K → Type
  [keyFintype : ∀ k, Fintype (KeyAlph k)]
  /-- Finite message alphabet per user. -/
  MsgAlph : Fin K → Type
  [msgFintype : ∀ k, Fintype (MsgAlph k)]
  /-- Joint distribution of the correlated secret keys `(Z_1, …, Z_K)`. -/
  keyDist : ProbDist (∀ k, KeyAlph k)
  /-- Deterministic encoder `X_k = f_k(W_k, Z_k)` for each user `k`. -/
  enc : ∀ k, (Fin L → Fq) → KeyAlph k → MsgAlph k
  /-- Zero-error decodability: `H_q(F W | X_1, …, X_K) = 0`. -/
  decodable :
    let P := (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).prod keyDist
    H2Cond P (fun wz => inst.F * wz.1) (fun wz k => enc k (wz.1 k) (wz.2 k)) = 0
  /-- Perfect security: `I_q(G W; X_1, …, X_K | F W) = 0`. -/
  secure :
    let P := (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).prod keyDist
    I2Cond P (fun wz => inst.G * wz.1) (fun wz k => enc k (wz.1 k) (wz.2 k))
      (fun wz => inst.F * wz.1) = 0

attribute [instance] ValidVLSAScheme.keyFintype ValidVLSAScheme.msgFintype

namespace ValidVLSAScheme

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
  {M N K L : ℕ} {inst : VLSAInstance Fq M N K}

/-- Ambient joint distribution of `(W, Z)`. -/
noncomputable def jointDist (S : ValidVLSAScheme inst L) :
    ProbDist (Matrix (Fin K) (Fin L) Fq × (∀ k, S.KeyAlph k)) :=
  (ProbDist.uniform (α := Matrix (Fin K) (Fin L) Fq)).prod S.keyDist

/-- Normalized individual key entropy rate `H_q(Z_k) / L`. -/
noncomputable def keyEntropyRate (S : ValidVLSAScheme inst L) (k : Fin K) : ℝ :=
  Hq (Fintype.card Fq) S.keyDist (fun z => z k) / (L : ℝ)

/-- Normalized communication rate `H_q(X_k) / L`. -/
noncomputable def commEntropyRate (S : ValidVLSAScheme inst L) (k : Fin K) : ℝ :=
  Hq (Fintype.card Fq) S.jointDist (fun wz => S.enc k (wz.1 k) (wz.2 k)) / (L : ℝ)

/-- Normalized total key entropy rate `H_q(Z_1, …, Z_K) / L`. -/
noncomputable def totalKeyEntropyRate (S : ValidVLSAScheme inst L) : ℝ :=
  Hq (Fintype.card Fq) S.keyDist id / (L : ℝ)

/-- Support size `|supp(Z_k)|` of user `k`'s key. -/
noncomputable def keySupportCard (S : ValidVLSAScheme inst L) (k : Fin K) : ℕ := by
  classical
  exact (Finset.univ.filter fun zk => (S.keyDist.map (fun z => z k)).pmf zk ≠ 0).card

/-- Support size `|supp(X_k)|` of user `k`'s message. -/
noncomputable def msgSupportCard (S : ValidVLSAScheme inst L) (k : Fin K) : ℕ := by
  classical
  exact (Finset.univ.filter fun xk =>
    (S.jointDist.map (fun wz => S.enc k (wz.1 k) (wz.2 k))).pmf xk ≠ 0).card

/-- Support size `|supp(Z_1, …, Z_K)|` of the joint key tuple. -/
noncomputable def totalKeySupportCard (S : ValidVLSAScheme inst L) : ℕ := by
  classical
  exact (Finset.univ.filter fun z => S.keyDist.pmf z ≠ 0).card

end ValidVLSAScheme

/-! ### 4. Deterministic Sections (Definition 2) and Capacity Regions -/

/-- A deterministic section `s : Fq^{N × L} → Fq^{K × L}` with `F s(u) = 0` and `G s(u) = u`
(Definition 2). -/
structure DetSection {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M N K : ℕ} (inst : VLSAInstance Fq M N K) (L : ℕ) where
  hL : 0 < L
  toFun : Matrix (Fin N) (Fin L) Fq → Matrix (Fin K) (Fin L) Fq
  ker_F : ∀ u, inst.F * toFun u = 0
  sec_G : ∀ u, inst.G * toFun u = u

namespace DetSection

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
  {M N K L : ℕ} {inst : VLSAInstance Fq M N K}

/-- Normalized coordinate entropy vector `h(s) = (H_q(s_k(U))/L)_{k=1}^K`. -/
noncomputable def coordEntropyVec (s : DetSection inst L) : Fin K → ℝ :=
  fun k => Hq (Fintype.card Fq) (ProbDist.uniform (α := Matrix (Fin N) (Fin L) Fq))
    (fun u => s.toFun u k) / (L : ℝ)

/-- An `Fq`-linear deterministic section. -/
def IsLinear (s : DetSection inst L) : Prop :=
  (∀ u v, s.toFun (u + v) = s.toFun u + s.toFun v) ∧
  (∀ (c : Fq) u, s.toFun (c • u) = c • s.toFun u)

end DetSection

namespace VLSAInstance

variable {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] {M N K : ℕ}

/-- Set `H(F, G)` of normalized coordinate entropy vectors `h(s)` over all deterministic sections. -/
def H_set (inst : VLSAInstance Fq M N K) : Set (Fin K → ℝ) :=
  {h | ∃ (L : ℕ) (s : DetSection inst L), s.coordEntropyVec = h}

/-- Achievable individual key rate tuples (entropy model). -/
def AchievableInd (inst : VLSAInstance Fq M N K) : Set (Fin K → ℝ) :=
  {R | ∃ (L : ℕ) (S : ValidVLSAScheme inst L), ∀ k, S.keyEntropyRate k ≤ R k}

/-- Individual key rate capacity region `R_ind^*(F, G)` (closure of achievable tuples). -/
def R_ind (inst : VLSAInstance Fq M N K) : Set (Fin K → ℝ) :=
  closure inst.AchievableInd

/-- Fixed-length achievable individual key rate tuples. -/
def AchievableIndFix (inst : VLSAInstance Fq M N K) : Set (Fin K → ℝ) :=
  {R | ∃ (L : ℕ) (S : ValidVLSAScheme inst L) (L_Z : Fin K → ℕ),
    (∀ k, S.keySupportCard k ≤ (Fintype.card Fq) ^ (L_Z k)) ∧
    (∀ k, (L_Z k : ℝ) / (L : ℝ) ≤ R k)}

/-- Fixed-length individual key rate capacity region `R_{ind,fix}^*(F, G)`. -/
def R_ind_fix (inst : VLSAInstance Fq M N K) : Set (Fin K → ℝ) :=
  closure inst.AchievableIndFix

/-- Achievable joint rate tuples `((R_{X,k}), (R_k), R_Σ)` (entropy model). -/
def AchievableJoint (inst : VLSAInstance Fq M N K) : Set ((Fin K → ℝ) × (Fin K → ℝ) × ℝ) :=
  {t | ∃ (L : ℕ) (S : ValidVLSAScheme inst L),
    (∀ k, S.commEntropyRate k ≤ t.1 k) ∧
    (∀ k, S.keyEntropyRate k ≤ t.2.1 k) ∧
    S.totalKeyEntropyRate ≤ t.2.2}

/-- Joint capacity region `R_joint^*(F, G)`. -/
def R_joint (inst : VLSAInstance Fq M N K) : Set ((Fin K → ℝ) × (Fin K → ℝ) × ℝ) :=
  closure inst.AchievableJoint

/-- Fixed-length achievable joint rate tuples. -/
def AchievableJointFix (inst : VLSAInstance Fq M N K) : Set ((Fin K → ℝ) × (Fin K → ℝ) × ℝ) :=
  {t | ∃ (L : ℕ) (S : ValidVLSAScheme inst L) (L_X L_Z : Fin K → ℕ) (L_Sigma : ℕ),
    (∀ k, S.msgSupportCard k ≤ (Fintype.card Fq) ^ (L_X k)) ∧
    (∀ k, S.keySupportCard k ≤ (Fintype.card Fq) ^ (L_Z k)) ∧
    S.totalKeySupportCard ≤ (Fintype.card Fq) ^ L_Sigma ∧
    (∀ k, (L_X k : ℝ) / (L : ℝ) ≤ t.1 k) ∧
    (∀ k, (L_Z k : ℝ) / (L : ℝ) ≤ t.2.1 k) ∧
    (L_Sigma : ℝ) / (L : ℝ) ≤ t.2.2}

/-- Fixed-length joint capacity region `R_{joint,fix}^*(F, G)`. -/
def R_joint_fix (inst : VLSAInstance Fq M N K) : Set ((Fin K → ℝ) × (Fin K → ℝ) × ℝ) :=
  closure inst.AchievableJointFix

/-- Single-blocklength `ℓ` vector-linear achievable region `R_lin^{(ℓ)}(F, G)` (upward hull of
linear deterministic section rate vectors at blocklength `ℓ`). -/
def R_lin_single (inst : VLSAInstance Fq M N K) (ℓ : ℕ) : Set (Fin K → ℝ) :=
  upwardHull {h | ∃ (s : DetSection inst ℓ), s.IsLinear ∧ s.coordEntropyVec = h}

/-- Vector-linear individual key rate capacity region `R_lin^*(F, G)`. -/
def R_lin (inst : VLSAInstance Fq M N K) : Set (Fin K → ℝ) :=
  closure (⋃ ℓ : ℕ, inst.R_lin_single ℓ)

/-- Minimum symmetric unrestricted key rate `R_Z^*`. -/
noncomputable def R_Z_star (inst : VLSAInstance Fq M N K) : ℝ :=
  sInf {R : ℝ | (fun _ => R) ∈ inst.R_ind}

/-- Minimum symmetric vector-linear key rate `R_{Z,lin}^*`. -/
noncomputable def R_Z_lin_star (inst : VLSAInstance Fq M N K) : ℝ :=
  sInf {R : ℝ | (fun _ => R) ∈ inst.R_lin}

/-- Minimum symmetric vector-linear rate achievable by time-sharing constituent schemes of
blocklength at most `L`: `R_{Z,lin}^{(L)}`. -/
noncomputable def R_Z_lin_cap (inst : VLSAInstance Fq M N K) (L : ℕ) : ℝ :=
  sInf {R : ℝ | (fun _ => R) ∈ convexHull ℝ (⋃ (ℓ : ℕ) (_ : 1 ≤ ℓ ∧ ℓ ≤ L), inst.R_lin_single ℓ)}

end VLSAInstance

/-! ### 5. Adapted Basis and Linear Matrix Pencils -/

/-- An adapted basis `H = [H_1 | H_2]` of `ker F` with `G H_1 = I_N` and `G H_2 = 0`. -/
structure AdaptedBasis {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {M N K : ℕ} (inst : VLSAInstance Fq M N K) (d : ℕ) where
  H1 : Matrix (Fin K) (Fin N) Fq
  H2 : Matrix (Fin K) (Fin d) Fq
  FH1 : inst.F * H1 = 0
  FH2 : inst.F * H2 = 0
  GH1 : inst.G * H1 = 1
  GH2 : inst.G * H2 = 0
  spans_kerF : ∀ v : Fin K → Fq, inst.F.mulVec v = 0 →
    ∃ (u : Fin N → Fq) (w : Fin d → Fq), v = H1.mulVec u + H2.mulVec w

/-- Linear matrix pencil evaluated at row `(a_k, b_k)` for matrices `A_1, …, A_d ∈ Fq^{L × (N*L)}`:
`M_k = (a_k^T ⊗ I_L) + ∑_j b_{k,j} A_j`. -/
def pencilMatrix {Fq : Type*} [Field Fq] {N d L : ℕ}
    (a : Fin N → Fq) (b : Fin d → Fq)
    (A : Fin d → Matrix (Fin L) (Fin N × Fin L) Fq) :
    Matrix (Fin L) (Fin N × Fin L) Fq :=
  Matrix.of (fun r c => (if r = c.2 then a c.1 else 0) + ∑ j : Fin d, b j * A j r c)

/-- Special case `N = 1`: square `L × L` projective matrix pencil `x I_L + ∑_j b_j A_j`. -/
def squarePencil {Fq : Type*} [Field Fq] {d L : ℕ}
    (x0 : Fq) (b : Fin d → Fq) (A : Fin d → Matrix (Fin L) (Fin L) Fq) :
    Matrix (Fin L) (Fin L) Fq :=
  x0 • (1 : Matrix (Fin L) (Fin L) Fq) + ∑ j : Fin d, b j • A j

end InfoTheory.PaperProofs.VectorLinearSecureAggregationGeometry
