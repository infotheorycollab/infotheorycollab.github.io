import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.ReeRegularized
import InfoTheory.PaperProofs.RegularizedReeAdditivityBoundsSupport.PrivacyMult

/-!
# Shield-Dimension-Independent Distillable-Key Strong Superadditivity (Theorem 6)

Formalizes Definition 2 (`def:kd-cane`) and Theorem 6 (`thm:kd-ssa`) of
`regularized-ree-additivity-bounds`:
- `genRobustness τ`: generalized robustness of entanglement `R_G(τ)`
- `CPTPMap`: finite-Kraus CPTP map `Λ` and its stabilized extension `Λ ⊗ id_{A'B'}`
- `PrivateState`: `K`-dimensional twisted private state `γ_K` and privacy-test projector `P_priv`
- `IsCANE_Achievable`, `kdCANE`: completely asymptotically non-entangling distillable key `K_D^{c-ANE}`
- `GQSLHypothesis`: the published generalized quantum Stein's lemma for `SEP`
  (Hayashi–Yamasaki 2025; Lami 2025), passed as an explicit hypothesis (never an axiom)
- `distillable_key_ssa` (**Theorem 6**): conditional on `GQSLHypothesis`,
  `E_R^∞(z) ≥ max(K_D^{c-ANE}(z_{AB}) + E_R^∞(z_{A'B'}), E_R^∞(z_{AB}) + K_D^{c-ANE}(z_{A'B'}))`.
-/

open scoped BigOperators Matrix ComplexOrder
open Filter Topology

namespace InfoTheory.PaperProofs.RegularizedReeAdditivityBounds

open InfoTheory

section GQSLDistillableKey

/-- Generalized robustness of entanglement `R_G(τ) = inf { t ≥ 0 | ∃ τ' ∈ D, (τ + t τ')/(1 + t) ∈ SEP }`. -/
noncomputable def genRobustness {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (τ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf { t : ℝ | 0 ≤ t ∧ ∃ τ' : Matrix (A × B) (A × B) ℂ, IsDensityMatrix τ' ∧
    (((1 / (1 + t) : ℝ) : ℂ) • (τ + (t : ℂ) • τ')) ∈ SEP A B }

/-- A completely positive trace-preserving (CPTP) map given by `m ≥ 1` Kraus operators. -/
structure CPTPMap (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] where
  m : ℕ
  hm : 0 < m
  kraus : Fin m → Matrix J I ℂ
  tp : ∑ k : Fin m, (kraus k)ᴴ * kraus k = 1

/-- Action `Λ(X) = ∑_k K_k X K_kᴴ`. -/
def CPTPMap.apply {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (Λ : CPTPMap I J) (X : Matrix I I ℂ) : Matrix J J ℂ :=
  ∑ k : Fin Λ.m, Λ.kraus k * X * (Λ.kraus k)ᴴ

/-- Stabilized bipartite Kraus operator `(K_k ⊗ I_{A'B'})` acting on `(A × A') × (B × B')`. -/
def bipartiteIdKraus {A B A_out B_out A' B' : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (K : Matrix (A_out × B_out) (A × B) ℂ) :
    Matrix ((A_out × A') × (B_out × B')) ((A × A') × (B × B')) ℂ :=
  Matrix.of fun p q =>
    if p.1.2 = q.1.2 ∧ p.2.2 = q.2.2 then K (p.1.1, p.2.1) (q.1.1, q.2.1) else 0

/-- Stabilized channel `(Λ ⊗ id_{A'B'})(Z)`. -/
def CPTPMap.applyId {A B A_out B_out A' B' : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (Λ : CPTPMap (A × B) (A_out × B_out))
    (Z : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    Matrix ((A_out × A') × (B_out × B')) ((A_out × A') × (B_out × B')) ℂ :=
  ∑ k : Fin Λ.m, bipartiteIdKraus (Λ.kraus k) * Z * (bipartiteIdKraus (Λ.kraus k))ᴴ

lemma bipartiteIdKraus_tp {A B A_out B_out A' B' : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (Λ : CPTPMap (A × B) (A_out × B_out)) :
    ∑ k : Fin Λ.m, (bipartiteIdKraus (A' := A') (B' := B') (Λ.kraus k))ᴴ *
      bipartiteIdKraus (Λ.kraus k) = 1 := by
  ext ⟨⟨a₁, a₁'⟩, ⟨b₁, b₁'⟩⟩ ⟨⟨a₂, a₂'⟩, ⟨b₂, b₂'⟩⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, bipartiteIdKraus,
    Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h2 : a₁' = a₂' ∧ b₁' = b₂'
  · rcases h2 with ⟨rfl, rfl⟩
    simp only [and_true]
    have hinner : ∀ k : Fin Λ.m,
        (∑ x : (A_out × A') × (B_out × B'),
          star (if x.1.2 = a₁' ∧ x.2.2 = b₁' then Λ.kraus k (x.1.1, x.2.1) (a₁, b₁) else 0) *
          (if x.1.2 = a₁' ∧ x.2.2 = b₁' then Λ.kraus k (x.1.1, x.2.1) (a₂, b₂) else 0)) =
        ((Λ.kraus k)ᴴ * Λ.kraus k) (a₁, b₁) (a₂, b₂) := fun k => by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      let e : (A_out × B_out) × (A' × B') ≃ (A_out × A') × (B_out × B') :=
        regroupEquiv A_out B_out A' B'
      rw [← e.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single (a₁', b₁')]
      · simp [e, regroupEquiv]
      · intro q _ hq
        have hne : ¬(q.1 = a₁' ∧ q.2 = b₁') := fun h => hq (Prod.ext h.1 h.2)
        simp [e, regroupEquiv, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    have htp := congrFun (congrFun Λ.tp (a₁, b₁)) (a₂, b₂)
    simpa [Matrix.sum_apply, Matrix.one_apply, Prod.mk.injEq] using htp
  · have hfalse : ¬((a₁ = a₂ ∧ a₁' = a₂') ∧ b₁ = b₂ ∧ b₁' = b₂') := fun h => h2 ⟨h.1.2, h.2.2⟩
    rw [if_neg hfalse]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun x _ => ?_
    by_cases hx : x.1.2 = a₁' ∧ x.2.2 = b₁'
    · have hx2 : ¬(x.1.2 = a₂' ∧ x.2.2 = b₂') := fun h => h2 ⟨hx.1.symm.trans h.1, hx.2.symm.trans h.2⟩
      simp [hx, h2]
    · simp [hx]

lemma applyId_marginal1 {A B A_out B_out A' B' : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (Λ : CPTPMap (A × B) (A_out × B_out))
    (Z : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    marginal1 (Λ.applyId Z) = Λ.apply (marginal1 Z) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [marginal1, partialTraceRight, CPTPMap.applyId, CPTPMap.apply, Matrix.of_apply,
    Matrix.submatrix_apply, regroupEquiv, Equiv.coe_fn_mk, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, bipartiteIdKraus]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- For each `p' = (a', b') : A' × B'`, the inner sums collapse to `x.1.2 = a', x.2.2 = b'`
  have hcollapse : ∀ p' : A' × B',
      (∑ y : (A × A') × (B × B'),
        (∑ x : (A × A') × (B × B'),
          (if p'.1 = x.1.2 ∧ p'.2 = x.2.2 then Λ.kraus k (a₁, b₁) (x.1.1, x.2.1) else 0) * Z x y) *
        star (if p'.1 = y.1.2 ∧ p'.2 = y.2.2 then Λ.kraus k (a₂, b₂) (y.1.1, y.2.1) else 0)) =
      ∑ q₁ : A × B, ∑ q₂ : A × B,
        Λ.kraus k (a₁, b₁) q₁ * Z ((q₁.1, p'.1), (q₁.2, p'.2)) ((q₂.1, p'.1), (q₂.2, p'.2)) *
          star (Λ.kraus k (a₂, b₂) q₂) := fun p' => by
    let e := regroupEquiv A B A' B'
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ q₂ : A × B,
        (∑ r₂ : A' × B',
          (∑ x : (A × A') × (B × B'),
            (if p'.1 = x.1.2 ∧ p'.2 = x.2.2 then Λ.kraus k (a₁, b₁) (x.1.1, x.2.1) else 0) *
              Z x (e (q₂, r₂))) *
          star (if p'.1 = (e (q₂, r₂)).1.2 ∧ p'.2 = (e (q₂, r₂)).2.2 then Λ.kraus k (a₂, b₂) ((e (q₂, r₂)).1.1, (e (q₂, r₂)).2.1) else 0)) =
        ∑ q₁ : A × B,
          Λ.kraus k (a₁, b₁) q₁ * Z ((q₁.1, p'.1), (q₁.2, p'.2)) ((q₂.1, p'.1), (q₂.2, p'.2)) *
            star (Λ.kraus k (a₂, b₂) q₂) := fun q₂ => by
      rw [Finset.sum_eq_single p']
      · simp only [e, regroupEquiv, Equiv.coe_fn_mk, and_self, ↓reduceIte]
        rw [← (regroupEquiv A B A' B').sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_eq_single p']
        · simp [regroupEquiv]
        · intro r₁ _ hr₁
          have hne : ¬(p'.1 = r₁.1 ∧ p'.2 = r₁.2) := fun h => hr₁ (Prod.ext h.1.symm h.2.symm)
          simp [regroupEquiv, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r₂ _ hr₂
        have hne : ¬(p'.1 = r₂.1 ∧ p'.2 = r₂.2) := fun h => hr₂ (Prod.ext h.1.symm h.2.symm)
        simp [e, regroupEquiv, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    exact Finset.sum_comm
  simp_rw [hcollapse]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext q₁
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₂ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun q₁ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]

lemma applyId_marginal2 {A B A_out B_out A' B' : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype A_out] [DecidableEq A_out] [Fintype B_out] [DecidableEq B_out]
    [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
    (Λ : CPTPMap (A × B) (A_out × B_out))
    (Z : Matrix ((A × A') × (B × B')) ((A × A') × (B × B')) ℂ) :
    marginal2 (Λ.applyId Z) = marginal2 Z := by
  ext ⟨a₁', b₁'⟩ ⟨a₂', b₂'⟩
  simp only [marginal2, partialTraceLeft, CPTPMap.applyId, Matrix.of_apply, Matrix.submatrix_apply,
    regroupEquiv, Equiv.coe_fn_mk, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    bipartiteIdKraus]
  have hcollapse : ∀ (p_out : A_out × B_out) (k : Fin Λ.m),
      (∑ y : (A × A') × (B × B'),
        (∑ x : (A × A') × (B × B'),
          (if a₁' = x.1.2 ∧ b₁' = x.2.2 then Λ.kraus k p_out (x.1.1, x.2.1) else 0) * Z x y) *
        star (if a₂' = y.1.2 ∧ b₂' = y.2.2 then Λ.kraus k p_out (y.1.1, y.2.1) else 0)) =
      ∑ q₁ : A × B, ∑ q₂ : A × B,
        (star (Λ.kraus k p_out q₂) * Λ.kraus k p_out q₁) *
          Z ((q₁.1, a₁'), (q₁.2, b₁')) ((q₂.1, a₂'), (q₂.2, b₂')) := fun p_out k => by
    let e := regroupEquiv A B A' B'
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hinner : ∀ q₂ : A × B,
        (∑ r₂ : A' × B',
          (∑ x : (A × A') × (B × B'),
            (if a₁' = x.1.2 ∧ b₁' = x.2.2 then Λ.kraus k p_out (x.1.1, x.2.1) else 0) *
              Z x (e (q₂, r₂))) *
          star (if a₂' = (e (q₂, r₂)).1.2 ∧ b₂' = (e (q₂, r₂)).2.2 then Λ.kraus k p_out ((e (q₂, r₂)).1.1, (e (q₂, r₂)).2.1) else 0)) =
        ∑ q₁ : A × B,
          (star (Λ.kraus k p_out q₂) * Λ.kraus k p_out q₁) *
            Z ((q₁.1, a₁'), (q₁.2, b₁')) ((q₂.1, a₂'), (q₂.2, b₂')) := fun q₂ => by
      rw [Finset.sum_eq_single (a₂', b₂')]
      · simp only [e, regroupEquiv, Equiv.coe_fn_mk, and_self, ↓reduceIte]
        rw [← (regroupEquiv A B A' B').sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_eq_single (a₁', b₁')]
        · simp [regroupEquiv]; ring
        · intro r₁ _ hr₁
          have hne : ¬(a₁' = r₁.1 ∧ b₁' = r₁.2) := fun h => hr₁ (Prod.ext h.1.symm h.2.symm)
          simp [regroupEquiv, hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro r₂ _ hr₂
        have hne : ¬(a₂' = r₂.1 ∧ b₂' = r₂.2) := fun h => hr₂ (Prod.ext h.1.symm h.2.symm)
        simp [e, regroupEquiv, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    exact Finset.sum_comm
  simp_rw [hcollapse]
  calc ∑ p_out : A_out × B_out, ∑ k : Fin Λ.m, ∑ q₁ : A × B, ∑ q₂ : A × B,
        (star (Λ.kraus k p_out q₂) * Λ.kraus k p_out q₁) *
          Z ((q₁.1, a₁'), (q₁.2, b₁')) ((q₂.1, a₂'), (q₂.2, b₂'))
      = ∑ q₁ : A × B, ∑ q₂ : A × B,
        (∑ k : Fin Λ.m, ∑ p_out : A_out × B_out, star (Λ.kraus k p_out q₂) * Λ.kraus k p_out q₁) *
          Z ((q₁.1, a₁'), (q₁.2, b₁')) ((q₂.1, a₂'), (q₂.2, b₂')) := by
        rw [Finset.sum_comm]
        have hpull : ∀ f : Fin Λ.m → (A_out × B_out) → (A × B) → (A × B) → ℂ,
            (∑ k, ∑ p, ∑ q₁, ∑ q₂, f k p q₁ q₂) = ∑ q₁, ∑ q₂, ∑ k, ∑ p, f k p q₁ q₂ := by
          intro f
          calc (∑ k, ∑ p, ∑ q₁, ∑ q₂, f k p q₁ q₂)
              = ∑ k, ∑ q₁, ∑ p, ∑ q₂, f k p q₁ q₂ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ q₁, ∑ k, ∑ p, ∑ q₂, f k p q₁ q₂ := Finset.sum_comm
            _ = ∑ q₁, ∑ k, ∑ q₂, ∑ p, f k p q₁ q₂ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ q₁, ∑ q₂, ∑ k, ∑ p, f k p q₁ q₂ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hpull]
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ q₁ : A × B, ∑ q₂ : A × B,
        (if q₂ = q₁ then (1 : ℂ) else 0) * Z ((q₁.1, a₁'), (q₁.2, b₁')) ((q₂.1, a₂'), (q₂.2, b₂')) := by
        refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        congr 1
        have htp := congrFun (congrFun Λ.tp q₂) q₁
        simpa [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using htp
    _ = ∑ q₁ : A × B, Z ((q₁.1, a₁'), (q₁.2, b₁')) ((q₁.1, a₂'), (q₁.2, b₂')) := by
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_eq_single q₁]
        · simp
        · intro q₂ _ hq₂; simp [hq₂]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- A `K`-dimensional twisted private state on key-shield space `(Fin K × A₁) × (Fin K × B₁)`. -/
structure PrivateState (K : ℕ) (A₁ B₁ : Type)
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁] where
  hK : 0 < K
  U_shield : Fin K → Fin K → Matrix (A₁ × B₁) (A₁ × B₁) ℂ
  hU : ∀ i j, (U_shield i j)ᴴ * U_shield i j = 1
  τ_s : Matrix (A₁ × B₁) (A₁ × B₁) ℂ
  hτ : IsDensityMatrix τ_s

/-- Privacy-test projector `P_priv = U_twist (Φ_K ⊗ I) U_twist†` of a `PrivateState`. -/
noncomputable def PrivateState.privTest {K : ℕ} {A₁ B₁ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    (γ : PrivateState K A₁ B₁) :
    Matrix ((Fin K × A₁) × (Fin K × B₁)) ((Fin K × A₁) × (Fin K × B₁)) ℂ :=
  stdPrivacyTest id id (fun _ : Fin K => (1 : ℝ) / (K : ℝ)) γ.U_shield

/-- **Definition 2 (`def:kd-cane`)**: `c-ANE`-achievability of a key rate `R ≥ 0` for `ρ`.
(Note: `‖Λ_n(ρ^{⊗n}) - γ_n‖_1 → 0` implies `Tr(P_{priv,n} Λ_n(ρ^{⊗n})) → 1`; we encode the
privacy-test fidelity convergence directly, which is strictly weaker as a hypothesis and
immediately implied by trace-norm convergence.) -/
def IsCANE_Achievable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (R : ℝ) : Prop :=
  0 ≤ R ∧
  ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (K : ℕ) (A₁ B₁ : Type) (_ : Fintype A₁) (_ : DecidableEq A₁) (_ : Nonempty A₁)
        (_ : Fintype B₁) (_ : DecidableEq B₁) (_ : Nonempty B₁)
        (Λ : CPTPMap ((Fin n → A) × (Fin n → B)) ((Fin K × A₁) × (Fin K × B₁)))
        (γ : PrivateState K A₁ B₁) (η : ℝ),
        0 ≤ η ∧
        R - δ ≤ log2 (K : ℝ) / (n : ℝ) ∧
        1 - ε ≤ (γ.privTest * Λ.apply (bipartitePower n ρ)).trace.re ∧
        log2 (1 + η) / (n : ℝ) ≤ δ ∧
        ∀ (A' B' : Type) [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
          (σ : Matrix (((Fin n → A) × A') × ((Fin n → B) × B')) (((Fin n → A) × A') × ((Fin n → B) × B')) ℂ),
          σ ∈ SEP ((Fin n → A) × A') ((Fin n → B) × B') →
          ∃ σ_tilde ∈ SEP ((Fin K × A₁) × A') ((Fin K × B₁) × B'),
            (((1 + η : ℝ) : ℂ) • σ_tilde - Λ.applyId σ).PosSemidef

/-- The `c-ANE` distillable key `K_D^{c-ANE}(ρ) = sup { R ≥ 0 | R is c-ANE-achievable }`. -/
noncomputable def kdCANE {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sSup { R : ℝ | IsCANE_Achievable ρ R }

/-- **Published GQSL for `SEP`** (Hayashi–Yamasaki 2025; Lami 2025), stated as an explicit
hypothesis parameter (never an axiom). -/
def GQSLHypothesis : Prop :=
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Nonempty A] [Nonempty B]
    (ρ : Matrix (A × B) (A × B) ℂ), IsDensityMatrix ρ →
    ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ∃ M : Matrix ((Fin n → A) × (Fin n → B)) ((Fin n → A) × (Fin n → B)) ℂ,
          M.PosSemidef ∧ (1 - M).PosSemidef ∧
          1 - ε ≤ (M * bipartitePower n ρ).trace.re ∧
          hSEP M ≤ (2 : ℝ) ^ (-(n : ℝ) * (regRelEntEntang ρ - δ))

/-- Operator union bound: if `0 ≤ P ≤ 1` and `0 ≤ Q ≤ 1`, then
`1 - P ⊗ Q ≤ (1 - P) ⊗ 1 + 1 ⊗ (1 - Q)`. -/
lemma operator_union_bound {A₁ B₁ A₂ B₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    {P : Matrix (A₁ × B₁) (A₁ × B₁) ℂ} {Q : Matrix (A₂ × B₂) (A₂ × B₂) ℂ}
    (hP : P.PosSemidef) (hP1 : (1 - P).PosSemidef)
    (hQ : Q.PosSemidef) (hQ1 : (1 - Q).PosSemidef) :
    ((tensorBipartite (1 - P) 1 + tensorBipartite 1 (1 - Q)) -
      (1 - tensorBipartite P Q)).PosSemidef := by
  have heq : (tensorBipartite (1 - P) 1 + tensorBipartite 1 (1 - Q)) -
      (1 - tensorBipartite P Q) = tensorBipartite (1 - P) (1 - Q) := by
    ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
    simp only [Matrix.add_apply, Matrix.sub_apply, tensorBipartite, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    by_cases ha1 : a₁ = a₁' <;> by_cases hb1 : b₁ = b₁' <;>
      by_cases ha2 : a₂ = a₂' <;> by_cases hb2 : b₂ = b₂' <;>
      simp [ha1, hb1, ha2, hb2] <;> ring
  rw [heq]
  exact tensorBipartite_posSemidef hP1 hQ1

/-- Elementary binary relative entropy lower bound:
for `0 < p ≤ 1`, `0 < q ≤ 1` with `q = 1 → p = 1`, `binRelEnt p q ≥ -p * log2 q - 1`. -/
lemma binRelEnt_ge_neg_mul_log2_sub_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hq1p : q = 1 → p = 1) :
    -p * log2 q - 1 ≤ binRelEnt p q := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold binRelEnt
  rw [if_pos hp0]
  have h1 : p * log2 (p / q) = p * log2 p - p * log2 q := by
    unfold log2
    rw [Real.log_div hp0.ne' hq0.ne', sub_div, mul_sub]
  rw [h1]
  by_cases hp_eq : p = 1
  · subst hp_eq
    simp only [sub_self, lt_self_iff_false, ↓reduceIte, add_zero, log2, Real.log_one,
      zero_div, mul_zero, zero_sub]
    linarith
  · have h1mp : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp_eq)
    have h1mq : 0 < 1 - q := by
      have hne : q ≠ 1 := fun h => hp_eq (hq1p h)
      exact sub_pos.mpr (lt_of_le_of_ne hq1 hne)
    rw [if_pos h1mp]
    have h2 : (1 - p) * log2 (1 - p) ≤ (1 - p) * log2 ((1 - p) / (1 - q)) := by
      refine mul_le_mul_of_nonneg_left ?_ h1mp.le
      unfold log2
      refine div_le_div_of_nonneg_right (Real.log_le_log h1mp ?_) hlog2_pos.le
      rw [le_div_iff₀ h1mq]
      nlinarith
    -- Prove `-1 ≤ p * log2 p + (1 - p) * log2 (1 - p)` via `log x ≤ x - 1`
    have hbin : -1 ≤ p * log2 p + (1 - p) * log2 (1 - p) := by
      have ha := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * p) by positivity)
      have hb := Real.log_le_sub_one_of_pos (show 0 < 1 / (2 * (1 - p)) by positivity)
      have hsum : p * Real.log (1 / (2 * p)) + (1 - p) * Real.log (1 / (2 * (1 - p))) ≤ 0 := by
        have hpa := mul_le_mul_of_nonneg_left ha hp0.le
        have hpb := mul_le_mul_of_nonneg_left hb h1mp.le
        have hcalc : p * (1 / (2 * p) - 1) + (1 - p) * (1 / (2 * (1 - p)) - 1) = 0 := by
          field_simp [hp0.ne', h1mp.ne']; ring
        linarith
      have hlog_a : Real.log (1 / (2 * p)) = -(Real.log 2 + Real.log p) := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hp0.ne']
      have hlog_b : Real.log (1 / (2 * (1 - p))) = -(Real.log 2 + Real.log (1 - p)) := by
        rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1mp.ne']
      rw [hlog_a, hlog_b] at hsum
      have hlog_ge : -Real.log 2 ≤ p * Real.log p + (1 - p) * Real.log (1 - p) := by linarith
      unfold log2
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, le_div_iff₀ hlog2_pos]
      linarith
    linarith

lemma matFunc_isHermitian {I : Type*} [Fintype I] [DecidableEq I]
    (f : ℝ → ℝ) {M : Matrix I I ℂ} (hM : M.IsHermitian) :
    (matFunc f M).IsHermitian := by
  rw [matFunc_eq_of_isHermitian f hM]
  change ((hM.eigenvectorUnitary : Matrix I I ℂ) *
      Matrix.diagonal (fun i => (f (hM.eigenvalues i) : ℂ)) *
      (hM.eigenvectorUnitary : Matrix I I ℂ)ᴴ)ᴴ = _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  congr 2

lemma posSemidef_trace_mul_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    {X Y : Matrix I I ℂ} (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    0 ≤ (X * Y).trace.re := by
  let S := matFunc (fun x => Real.sqrt (max x 0)) X
  have hSH : S.IsHermitian := matFunc_isHermitian _ hX.isHermitian
  have hS_sq : S * S = X := by
    dsimp only [S]; rw [matFunc_mul_matFunc _ _ hX.isHermitian]
    have heq : matFunc (fun x => Real.sqrt (max x 0) * Real.sqrt (max x 0)) X = matFunc (id : ℝ → ℝ) X := by
      rw [matFunc_eq_of_isHermitian _ hX.isHermitian, matFunc_eq_of_isHermitian _ hX.isHermitian]
      congr 2; ext i j; simp only [Matrix.diagonal_apply]
      split_ifs
      · congr 1; simp [max_eq_left (hX.eigenvalues_nonneg i), Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
      · rfl
    rw [heq, matFunc_eq_of_isHermitian _ hX.isHermitian]; exact (spectral_decomp_mat hX.isHermitian).symm
  have htr_eq : (X * Y).trace = (S * Y * Sᴴ).trace := by
    calc (X * Y).trace = (S * S * Y).trace := by rw [hS_sq]
      _ = (Sᴴ * (S * Y)).trace := by rw [hSH.eq, Matrix.mul_assoc]
      _ = (S * Y * Sᴴ).trace := (Matrix.trace_mul_comm _ _).symm
  rw [htr_eq]
  have hpos := hY.mul_mul_conjTranspose_same S
  rw [hpos.isHermitian.trace_eq_sum_eigenvalues, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => by simpa using hpos.eigenvalues_nonneg i

set_option maxHeartbeats 800000 in
/-- One-slot version of Theorem 6: `K_D^{c-ANE}(z_{A₁B₁}) + E_R^∞(z_{A₂B₂}) ≤ E_R^∞(z)`. -/
theorem distillable_key_ssa_slot1 {A₁ B₁ A₂ B₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    (hGQSL : GQSLHypothesis)
    {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) :
    kdCANE (marginal1 z) + regRelEntEntang (marginal2 z) ≤ regRelEntEntang z := by
  let ρ₁ := marginal1 z
  let ρ₂ := marginal2 z
  have hρ₁ : IsDensityMatrix ρ₁ := marginal1_isDensityMatrix hz
  have hρ₂ : IsDensityMatrix ρ₂ := marginal2_isDensityMatrix hz
  -- Show every `c-ANE`-achievable rate `R` satisfies `R + E_R^∞(ρ₂) ≤ E_R^∞(z)`
  have hach : ∀ R : ℝ, IsCANE_Achievable ρ₁ R → R + regRelEntEntang ρ₂ ≤ regRelEntEntang z := by
    intro R hR
    by_cases hR0 : R = 0
    · rw [hR0, zero_add]; exact regRelEntEntang_marginal2_le hz
    have hRpos : 0 < R := lt_of_le_of_ne hR.1 (Ne.symm hR0)
    -- Show `(1 - 2 ε) * (R + E_R^∞(ρ₂) - 3 δ) ≤ E_R^∞(z)` for every `ε ∈ (0, 1/4)` and `δ ∈ (0, R/8)`
    suffices hεδ : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ δ : ℝ, 0 < δ → δ < R / 8 →
        (1 - 2 * ε) * (R + regRelEntEntang ρ₂ - 3 * δ) ≤ regRelEntEntang z by
      -- First let `δ → 0+`
      have hε : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → (1 - 2 * ε) * (R + regRelEntEntang ρ₂) ≤ regRelEntEntang z := by
        intro ε hε0 hε1
        have ht : Tendsto (fun m : ℕ => (1 - 2 * ε) * (R + regRelEntEntang ρ₂ - 3 * (R / (9 * ((m : ℝ) + 1)))))
            atTop (𝓝 ((1 - 2 * ε) * (R + regRelEntEntang ρ₂))) := by
          have h0 : Tendsto (fun m : ℕ => R / (9 * ((m : ℝ) + 1))) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
          simpa using (tendsto_const_nhds.sub (h0.const_mul 3)).const_mul (1 - 2 * ε)
        exact le_of_tendsto ht (eventually_atTop.mpr ⟨0, fun m _ =>
          hεδ ε hε0 hε1 (R / (9 * ((m : ℝ) + 1))) (by positivity) (by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
            nlinarith [Nat.cast_nonneg (α := ℝ) m])⟩)
      -- Then let `ε → 0+`
      have ht2 : Tendsto (fun m : ℕ => (1 - 2 * (1 / (5 * ((m : ℝ) + 1)))) * (R + regRelEntEntang ρ₂))
          atTop (𝓝 (R + regRelEntEntang ρ₂)) := by
        have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / (5 * ((m : ℝ) + 1))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        simpa using (tendsto_const_nhds (x := (1 : ℝ)).sub (h0.const_mul 2)).mul_const (R + regRelEntEntang ρ₂)
      exact le_of_tendsto ht2 (eventually_atTop.mpr ⟨0, fun m _ =>
        hε (1 / (5 * ((m : ℝ) + 1))) (by positivity) (by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith [Nat.cast_nonneg (α := ℝ) m])⟩)
    intro ε hε0 hε1 δ hδ0 hδ1
    obtain ⟨N₁, hN₁⟩ := hR.2 ε hε0 δ hδ0
    obtain ⟨N₂, hN₂⟩ := hGQSL ρ₂ hρ₂ ε hε0 δ hδ0
    -- For all `n ≥ max (max N₁ N₂) 1`, bound `E_R(z^{⊗n}) / n` from below!
    have hlow : ∀ n : ℕ, max (max N₁ N₂) 1 ≤ n →
        (1 - 2 * ε) * (R + regRelEntEntang ρ₂ - 3 * δ - 1 / (n : ℝ)) - 1 / (n : ℝ) ≤
          relEntEntang (bipartitePower n z) / (n : ℝ) := by
      intro n hn
      have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
      have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
      have hn_pos : 0 < n := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hn)
      have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      obtain ⟨K, A₁s, B₁s, _, _, _, _, _, _, Λ, γ, η, hη_nn, hK_rate, hfid, hη_rate, hrob⟩ := hN₁ n hn1
      obtain ⟨M₂, hM₂_psd, hM₂_le1, hM₂_tr, hM₂_hSEP⟩ := hN₂ n hn2
      haveI : Nonempty (Fin K) := ⟨⟨0, γ.hK⟩⟩
      -- Regroup `bipartitePower n z` to `((Fin n → A₁) × (Fin n → A₂)) × ((Fin n → B₁) × (Fin n → B₂))`
      let eA := funProdEquiv A₁ A₂ n
      let eB := funProdEquiv B₁ B₂ n
      let zn := (bipartitePower n z).submatrix (Prod.map eA.symm eB.symm) (Prod.map eA.symm eB.symm)
      have hzn_dm : IsDensityMatrix zn := by
        have h1 := bipartitePower_isDensityMatrix n hz
        refine ⟨h1.1.submatrix _, ?_⟩
        simp only [Matrix.trace, Matrix.diag, zn, Matrix.submatrix_apply]
        exact ((Equiv.prodCongr eA.symm eB.symm).sum_comp _).trans h1.2
      have hzn_E : relEntEntang zn = relEntEntang (bipartitePower n z) :=
        relEntEntang_submatrix_bipartite eA.symm eB.symm (bipartitePower_isDensityMatrix n hz)
      have hzn_m1 : marginal1 zn = bipartitePower n ρ₁ := by
        ext ⟨a₁, b₁⟩ ⟨a₁', b₁'⟩
        simp only [marginal1, partialTraceRight, zn, bipartitePower, Matrix.of_apply,
          Matrix.submatrix_apply, regroupEquiv, Equiv.coe_fn_mk, Prod.map_apply, eA, eB,
          funProdEquiv, Equiv.coe_fn_symm_mk, ρ₁]
        calc ∑ p : (Fin n → A₂) × (Fin n → B₂),
              ∏ t : Fin n, z ((a₁ t, p.1 t), (b₁ t, p.2 t)) ((a₁' t, p.1 t), (b₁' t, p.2 t))
            = ∑ f : Fin n → A₂ × B₂,
                ∏ t : Fin n, z ((a₁ t, (f t).1), (b₁ t, (f t).2)) ((a₁' t, (f t).1), (b₁' t, (f t).2)) :=
              (funProdEquiv A₂ B₂ n).symm.sum_comp (fun f : Fin n → A₂ × B₂ =>
                ∏ t : Fin n, z ((a₁ t, (f t).1), (b₁ t, (f t).2)) ((a₁' t, (f t).1), (b₁' t, (f t).2)))
          _ = ∏ t : Fin n, ∑ p : A₂ × B₂, z ((a₁ t, p.1), (b₁ t, p.2)) ((a₁' t, p.1), (b₁' t, p.2)) :=
              (Fintype.prod_sum (fun (t : Fin n) (p : A₂ × B₂) =>
                z ((a₁ t, p.1), (b₁ t, p.2)) ((a₁' t, p.1), (b₁' t, p.2)))).symm
      have hzn_m2 : marginal2 zn = bipartitePower n ρ₂ := (bipartitePower_marginal2_eq n z).symm
      -- Apply `Λ ⊗ id` to `zn` and test with `T_n = tensorBipartite γ.privTest M₂`
      let ρ_tilde := Λ.applyId zn
      let T := tensorBipartite γ.privTest M₂
      -- `γ.privTest` satisfies `0 ≤ P_priv ≤ 1`
      have hP_psd : γ.privTest.PosSemidef := by
        unfold PrivateState.privTest stdPrivacyTest
        exact (tensorBipartite_posSemidef (outerProd_posSemidef _) Matrix.PosSemidef.one).mul_mul_conjTranspose_same _
      have hP_le1 : (1 - γ.privTest).PosSemidef := by
        unfold PrivateState.privTest stdPrivacyTest
        let U := stdTwistUnitary γ.U_shield
        have hUU' : U * Uᴴ = 1 := by
          have hU'U : Uᴴ * U = 1 := by
            ext ⟨⟨i₁, a₁⟩, ⟨j₁, b₁⟩⟩ ⟨⟨i₂, a₂⟩, ⟨j₂, b₂⟩⟩
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, stdTwistUnitary,
              Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
            by_cases h1 : i₁ = i₂ ∧ j₁ = j₂
            · rcases h1 with ⟨rfl, rfl⟩
              simp only [true_and]
              have hsum : (∑ x : (Fin K × A₁s) × (Fin K × B₁s),
                  star (if x.1.1 = i₁ ∧ x.2.1 = j₁ then γ.U_shield x.1.1 x.2.1 (x.1.2, x.2.2) (a₁, b₁) else 0) *
                  (if x.1.1 = i₁ ∧ x.2.1 = j₁ then γ.U_shield x.1.1 x.2.1 (x.1.2, x.2.2) (a₂, b₂) else 0)) =
                  ((γ.U_shield i₁ j₁)ᴴ * γ.U_shield i₁ j₁) (a₁, b₁) (a₂, b₂) := by
                let e := regroupEquiv (Fin K) (Fin K) A₁s B₁s
                rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (i₁, j₁)]
                · simp [e, regroupEquiv, Matrix.mul_apply, Matrix.conjTranspose_apply]
                · intro p _ hp
                  have hne : ¬(p.1 = i₁ ∧ p.2 = j₁) := fun h => hp (Prod.ext h.1 h.2)
                  simp [e, regroupEquiv, hne]
                · intro h; exact absurd (Finset.mem_univ _) h
              rw [hsum, γ.hU i₁ j₁]; simp [Matrix.one_apply, Prod.mk.injEq]
            · have hfalse : ¬((i₁ = i₂ ∧ a₁ = a₂) ∧ j₁ = j₂ ∧ b₁ = b₂) := fun h => h1 ⟨h.1.1, h.2.1⟩
              rw [if_neg hfalse]
              refine Finset.sum_eq_zero fun x _ => ?_
              by_cases hx : x.1.1 = i₁ ∧ x.2.1 = j₁
              · have hx2 : ¬(x.1.1 = i₂ ∧ x.2.1 = j₂) := fun h => h1 ⟨hx.1.symm.trans h.1, hx.2.symm.trans h.2⟩
                simp [hx, h1]
              · simp [hx]
          exact mul_eq_one_comm.mp hU'U
        let ψ : Fin K × Fin K → ℂ := fun p =>
          ∑ i : Fin K, if p = (i, i) then (Real.sqrt ((1 : ℝ) / (K : ℝ)) : ℂ) else 0
        have hψ_norm : vecNormSq ψ = 1 := by
          have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr γ.hK
          simp only [vecNormSq, ψ, Fintype.sum_prod_type]
          have hterm : ∀ i : Fin K, (∑ j : Fin K, ‖∑ k : Fin K, if (i, j) = (k, k) then (Real.sqrt (1 / (K : ℝ)) : ℂ) else 0‖ ^ 2) =
              1 / (K : ℝ) := fun i => by
            rw [Finset.sum_eq_single i]
            · rw [Finset.sum_eq_single i]
              · simp [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))]
              · intro k _ hk; simp [Prod.mk.injEq, Ne.symm hk]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro j _ hj
              have h0 : (∑ k : Fin K, if (i, j) = (k, k) then (Real.sqrt (1 / (K : ℝ)) : ℂ) else 0) = 0 :=
                Finset.sum_eq_zero fun k _ => by
                  have hne : (i, j) ≠ (k, k) := fun h => hj ((congrArg Prod.fst h).trans (congrArg Prod.snd h).symm).symm
                  simp [hne]
              rw [h0]; simp
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hK_pos.ne']
        have hψ_le1 : (1 - outerProd ψ).PosSemidef := by
          have hidem : outerProd ψ * outerProd ψ = outerProd ψ := by
            ext p q
            simp only [Matrix.mul_apply, outerProd, Matrix.of_apply]
            have h1 : (∑ r : Fin K × Fin K, ψ p * star (ψ r) * (ψ r * star (ψ q))) =
                (ψ p * star (ψ q)) * ∑ r : Fin K × Fin K, star (ψ r) * ψ r := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
            rw [h1]
            have h2 : ∑ r : Fin K × Fin K, star (ψ r) * ψ r = 1 := by
              have h := outerProd_trace ψ
              rw [hψ_norm, Complex.ofReal_one] at h
              simpa [Matrix.trace, Matrix.diag, outerProd, mul_comm] using h
            rw [h2, mul_one]
          have h12 : (1 - outerProd ψ) * (1 - outerProd ψ) = 1 - outerProd ψ := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hidem]; abel
          have hherm : (1 - outerProd ψ).IsHermitian :=
            Matrix.isHermitian_one.sub (outerProd_posSemidef ψ).isHermitian
          have hpos := Matrix.posSemidef_conjTranspose_mul_self (1 - outerProd ψ)
          rw [hherm.eq, h12] at hpos
          exact hpos
        have hsub : 1 - U * tensorBipartite (outerProd ψ) 1 * Uᴴ =
            U * tensorBipartite (1 - outerProd ψ) 1 * Uᴴ := by
          have h1 : tensorBipartite (1 - outerProd ψ) (1 : Matrix (A₁s × B₁s) (A₁s × B₁s) ℂ) =
              1 - tensorBipartite (outerProd ψ) 1 := by
            ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
            simp only [Matrix.sub_apply, tensorBipartite, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
            by_cases ha1 : a₁ = a₁' <;> by_cases hb1 : b₁ = b₁' <;>
              by_cases ha2 : a₂ = a₂' <;> by_cases hb2 : b₂ = b₂' <;>
              simp [ha1, hb1, ha2, hb2]
          rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU']
        change (1 - U * tensorBipartite (outerProd ψ) 1 * Uᴴ).PosSemidef
        rw [hsub]
        exact (tensorBipartite_posSemidef hψ_le1 Matrix.PosSemidef.one).mul_mul_conjTranspose_same U
      have hT_psd : T.PosSemidef := tensorBipartite_posSemidef hP_psd hM₂_psd
      have hT_le1 : (1 - T).PosSemidef := by
        have h1 : 1 - T = tensorBipartite (1 - γ.privTest) 1 + tensorBipartite γ.privTest (1 - M₂) := by
          ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
          simp only [T, Matrix.add_apply, Matrix.sub_apply, tensorBipartite, Matrix.of_apply,
            Matrix.one_apply, Prod.mk.injEq]
          by_cases ha1 : a₁ = a₁' <;> by_cases hb1 : b₁ = b₁' <;>
            by_cases ha2 : a₂ = a₂' <;> by_cases hb2 : b₂ = b₂' <;>
            simp [ha1, hb1, ha2, hb2] <;> ring
        rw [h1]
        exact (tensorBipartite_posSemidef hP_le1 Matrix.PosSemidef.one).add
          (tensorBipartite_posSemidef hP_psd hM₂_le1)
      -- Density matrix `ρ_tilde` has marginals `Λ(ρ₁^{⊗n})` and `ρ₂^{⊗n}`
      let Kk : Fin Λ.m → Matrix (((Fin K × A₁s) × (Fin n → A₂)) × ((Fin K × B₁s) × (Fin n → B₂)))
          (((Fin n → A₁) × (Fin n → A₂)) × ((Fin n → B₁) × (Fin n → B₂))) ℂ :=
        fun k => bipartiteIdKraus (Λ.kraus k)
      have hKk_tp : ∑ k : Fin Λ.m, (Kk k)ᴴ * Kk k = 1 := bipartiteIdKraus_tp Λ
      have hρt_dm : IsDensityMatrix ρ_tilde := by
        refine ⟨posSemidef_sum Finset.univ _ fun k _ => hzn_dm.1.mul_mul_conjTranspose_same _, ?_⟩
        change (∑ k : Fin Λ.m, Kk k * zn * (Kk k)ᴴ).trace = 1
        calc (∑ k : Fin Λ.m, Kk k * zn * (Kk k)ᴴ).trace
            = ∑ k : Fin Λ.m, ((Kk k)ᴴ * Kk k * zn).trace := by
              rw [Matrix.trace_sum]; refine Finset.sum_congr rfl fun k _ => by
                rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = ((∑ k : Fin Λ.m, (Kk k)ᴴ * Kk k) * zn).trace := by
              rw [Matrix.sum_mul, Matrix.trace_sum]
          _ = 1 := by rw [hKk_tp, Matrix.one_mul, hzn_dm.2]
      -- Trace of `T * ρ_tilde ≥ 1 - 2 ε` via operator union bound!
      have hp_ge : 1 - 2 * ε ≤ (T * ρ_tilde).trace.re := by
        have hub := operator_union_bound hP_psd hP_le1 hM₂_psd hM₂_le1
        have hnn := posSemidef_trace_mul_nonneg hub hρt_dm.1
        -- `Tr((A ⊗ 1) ρ_tilde) = Tr(A * marginal1 ρ_tilde)` and `Tr((1 ⊗ B) ρ_tilde) = Tr(B * marginal2 ρ_tilde)`
        have hm1_tr : ∀ A : Matrix ((Fin K × A₁s) × (Fin K × B₁s)) ((Fin K × A₁s) × (Fin K × B₁s)) ℂ,
            (tensorBipartite A (1 : Matrix ((Fin n → A₂) × (Fin n → B₂)) _ ℂ) * ρ_tilde).trace =
              (A * marginal1 ρ_tilde).trace := by
          intro A
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorBipartite, marginal1,
            partialTraceRight, Matrix.of_apply, Matrix.submatrix_apply, regroupEquiv,
            Equiv.coe_fn_mk, Matrix.one_apply]
          let e := regroupEquiv (Fin K × A₁s) (Fin K × B₁s) (Fin n → A₂) (Fin n → B₂)
          rw [← e.sum_comp, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          trans (∑ p₂ : (Fin n → A₂) × (Fin n → B₂),
              ∑ q₁ : (Fin K × A₁s) × (Fin K × B₁s), A p₁ q₁ * ρ_tilde (e (q₁, p₂)) (e (p₁, p₂)))
          · refine Finset.sum_congr rfl fun p₂ _ => ?_
            rw [← e.sum_comp, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun q₁ _ => ?_
            rw [Finset.sum_eq_single p₂]
            · simp [e, regroupEquiv]
            · intro q₂ _ hq₂; simp [e, regroupEquiv, Ne.symm hq₂]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₁ _ => by rw [Finset.mul_sum]; rfl
        have hm2_tr : ∀ B : Matrix ((Fin n → A₂) × (Fin n → B₂)) ((Fin n → A₂) × (Fin n → B₂)) ℂ,
            (tensorBipartite (1 : Matrix ((Fin K × A₁s) × (Fin K × B₁s)) _ ℂ) B * ρ_tilde).trace =
              (B * marginal2 ρ_tilde).trace := by
          intro B
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, tensorBipartite, marginal2,
            partialTraceLeft, Matrix.of_apply, Matrix.submatrix_apply, regroupEquiv,
            Equiv.coe_fn_mk, Matrix.one_apply]
          let e := regroupEquiv (Fin K × A₁s) (Fin K × B₁s) (Fin n → A₂) (Fin n → B₂)
          rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          trans (∑ p₁ : (Fin K × A₁s) × (Fin K × B₁s),
              ∑ q₂ : (Fin n → A₂) × (Fin n → B₂), B p₂ q₂ * ρ_tilde (e (p₁, q₂)) (e (p₁, p₂)))
          · refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single p₁]
            · simp [e, regroupEquiv]
            · intro q₁ _ hq₁; refine Finset.sum_eq_zero fun q₂ _ => by simp [e, regroupEquiv, Ne.symm hq₁]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₂ _ => by rw [Finset.mul_sum]; rfl
        rw [Matrix.sub_mul, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
          Matrix.trace_add, Matrix.trace_sub, hm1_tr, hm2_tr, applyId_marginal1, applyId_marginal2,
          hzn_m1, hzn_m2, hρt_dm.2, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_mul, Matrix.one_mul,
          Matrix.trace_sub, Matrix.trace_sub] at hnn
        have htr1 : (Λ.apply (bipartitePower n ρ₁)).trace = 1 := by
          have h := (marginal1_isDensityMatrix hρt_dm).2
          rwa [applyId_marginal1, hzn_m1] at h
        have htr2 : (bipartitePower n ρ₂).trace = 1 := (bipartitePower_isDensityMatrix n hρ₂).2
        rw [htr1, htr2] at hnn
        simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at hnn
        linarith
      -- Now bound `D(zn ‖ σ)` for every feasible `σ ∈ SEP`!
      rw [← hzn_E]
      rw [le_div_iff₀ hn_r]
      refine le_relEntEntang_of_forall fun σ hσ hsupp => ?_
      have hσ_psd := posSemidef_of_mem_coneSEP hσ.1
      -- Step 1: Data processing under `Λ ⊗ id` (`qRelEnt_kraus_le`)
      have hdpi1 : qRelEnt ρ_tilde (Λ.applyId σ) ≤ qRelEnt zn σ :=
        qRelEnt_kraus_le Λ.hm (fun k => bipartiteIdKraus (Λ.kraus k)) (bipartiteIdKraus_tp Λ)
          hzn_dm.1 hσ_psd hsupp
      have hΛσ_dm : IsDensityMatrix (Λ.applyId σ) := by
        refine ⟨posSemidef_sum Finset.univ _ fun k _ => hσ_psd.mul_mul_conjTranspose_same _, ?_⟩
        change (∑ k : Fin Λ.m, Kk k * σ * (Kk k)ᴴ).trace = 1
        calc (∑ k : Fin Λ.m, Kk k * σ * (Kk k)ᴴ).trace
            = ∑ k : Fin Λ.m, ((Kk k)ᴴ * Kk k * σ).trace := by
              rw [Matrix.trace_sum]; refine Finset.sum_congr rfl fun k _ => by
                rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
          _ = ((∑ k : Fin Λ.m, (Kk k)ᴴ * Kk k) * σ).trace := by
              rw [Matrix.sum_mul, Matrix.trace_sum]
          _ = 1 := by rw [hKk_tp, Matrix.one_mul, hσ.2]
      have hsupp_t : suppIncluded ρ_tilde (Λ.applyId σ) := by
        intro v hv
        have hq0 : ∑ k : Fin Λ.m, (star ((bipartiteIdKraus (Λ.kraus k))ᴴ.mulVec v) ⬝ᵥ
            σ.mulVec ((bipartiteIdKraus (Λ.kraus k))ᴴ.mulVec v)).re = 0 := by
          have h1 : star v ⬝ᵥ (Λ.applyId σ).mulVec v =
              ∑ k : Fin Λ.m, star ((bipartiteIdKraus (Λ.kraus k))ᴴ.mulVec v) ⬝ᵥ
                σ.mulVec ((bipartiteIdKraus (Λ.kraus k))ᴴ.mulVec v) := by
            dsimp [CPTPMap.applyId]
            rw [Matrix.sum_mulVec, dotProduct_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
              dotProduct_mulVec_conjTranspose]
          rw [← Complex.re_sum, ← h1, hv, dotProduct_zero, Complex.zero_re]
        dsimp [ρ_tilde, CPTPMap.applyId]
        rw [Matrix.sum_mulVec]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hk0 : (star ((bipartiteIdKraus (Λ.kraus k))ᴴ.mulVec v) ⬝ᵥ
            σ.mulVec ((bipartiteIdKraus (Λ.kraus k))ᴴ.mulVec v)).re = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hσ_psd.re_dotProduct_nonneg _).mp hq0 k (Finset.mem_univ k)
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          hsupp _ (posSemidef_mulVec_eq_zero_of_quad_eq_zero hσ_psd hk0), Matrix.mulVec_zero]
      -- Step 2: Robustness bound `q = Tr(T * Λ.applyId σ) ≤ (1 + η) * (1/K) * hSEP M₂`
      have hq_bound : (T * Λ.applyId σ).trace.re ≤
          (1 + η) * (2 : ℝ) ^ (-(n : ℝ) * (R + regRelEntEntang ρ₂ - 2 * δ)) := by
        obtain ⟨σ_tilde, hσ_tilde_SEP, hdom⟩ := hrob (Fin n → A₂) (Fin n → B₂) σ hσ
        -- `Tr(T * Λ.applyId σ) ≤ (1 + η) * Tr(T * σ_tilde)`
        have hdom_tr : 0 ≤ (T * (((1 + η : ℝ) : ℂ) • σ_tilde - Λ.applyId σ)).trace.re :=
          posSemidef_trace_mul_nonneg hT_psd hdom
        rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
          Complex.sub_re, Complex.re_ofReal_mul] at hdom_tr
        have hle_sep : (T * σ_tilde).trace.re ≤ hSEP T := trace_mul_le_hSEP T hσ_tilde_SEP
        -- Apply Theorem 4 (`privacy_test_multiplicativity_std`): `hSEP T = (1 / K) * hSEP M₂`
        have hT_hSEP : hSEP T = (1 / (K : ℝ)) * hSEP M₂ := by
          dsimp only [T, PrivateState.privTest]
          exact privacy_test_multiplicativity_std id id Function.injective_id Function.injective_id
            (fun _ : Fin K => (1 : ℝ) / (K : ℝ)) (fun _ => by positivity)
            ((1 : ℝ) / (K : ℝ)) (fun _ => le_rfl) ⟨⟨0, γ.hK⟩, rfl⟩
            γ.U_shield γ.hU M₂ hM₂_psd
        have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr γ.hK
        have h1K_le : 1 / (K : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) * (R - δ)) := by
          have hlog : (n : ℝ) * (R - δ) ≤ log2 (K : ℝ) := by
            rwa [le_div_iff₀ hn_r, mul_comm] at hK_rate
          have hpow : (2 : ℝ) ^ ((n : ℝ) * (R - δ)) ≤ (K : ℝ) := by
            have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
            have h2log : (2 : ℝ) ^ log2 (K : ℝ) = (K : ℝ) := by
              unfold log2
              rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
                mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne', Real.exp_log hK_pos]
            rwa [h2log] at h2
          rw [neg_mul, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) hpow
        have hprod : (1 / (K : ℝ)) * hSEP M₂ ≤
            (2 : ℝ) ^ (-(n : ℝ) * (R + regRelEntEntang ρ₂ - 2 * δ)) := by
          calc (1 / (K : ℝ)) * hSEP M₂
              ≤ (2 : ℝ) ^ (-(n : ℝ) * (R - δ)) * (2 : ℝ) ^ (-(n : ℝ) * (regRelEntEntang ρ₂ - δ)) :=
                mul_le_mul h1K_le hM₂_hSEP (hSEP_nonneg hM₂_psd) (Real.rpow_nonneg (by norm_num) _)
            _ = (2 : ℝ) ^ (-(n : ℝ) * (R - δ) + (-(n : ℝ) * (regRelEntEntang ρ₂ - δ))) :=
                (Real.rpow_add (by norm_num : (0 : ℝ) < 2) _ _).symm
            _ = (2 : ℝ) ^ (-(n : ℝ) * (R + regRelEntEntang ρ₂ - 2 * δ)) := by congr 1; ring
        have h1η : (0 : ℝ) ≤ 1 + η := by linarith
        nlinarith [hT_hSEP]
      -- Step 3: Binary measurement DPI (`qRelEnt_binary_measurement_le`)
      have hdpi2 := qRelEnt_binary_measurement_le hρt_dm hΛσ_dm hsupp_t hT_psd hT_le1
      let p : ℝ := (T * ρ_tilde).trace.re
      let q : ℝ := (T * Λ.applyId σ).trace.re
      have hp0 : 0 < p := by linarith
      have hp1 : p ≤ 1 := by
        have h := posSemidef_trace_mul_nonneg hT_le1 hρt_dm.1
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρt_dm.2, Complex.sub_re, Complex.one_re] at h
        linarith
      have hq1 : q ≤ 1 := by
        have h := posSemidef_trace_mul_nonneg hT_le1 hΛσ_dm.1
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hΛσ_dm.2, Complex.sub_re, Complex.one_re] at h
        linarith
      have hq_nn : 0 ≤ q := posSemidef_trace_mul_nonneg hT_psd hΛσ_dm.1
      have hq0 : 0 < q := by
        by_contra hle; push_neg at hle
        have hq_zero : q = 0 := le_antisymm hle hq_nn
        -- `Tr(T * Λ.applyId σ) = 0` implies `Tr(T * ρ_tilde) = 0` via `hsupp_t`, contradicting `p > 0`
        let S := matFunc (fun x => Real.sqrt (max x 0)) T
        have hSH : S.IsHermitian := matFunc_isHermitian _ hT_psd.isHermitian
        have hS_sq : S * S = T := by
          dsimp only [S]; rw [matFunc_mul_matFunc _ _ hT_psd.isHermitian]
          have heq : matFunc (fun x => Real.sqrt (max x 0) * Real.sqrt (max x 0)) T = matFunc (id : ℝ → ℝ) T := by
            rw [matFunc_eq_of_isHermitian _ hT_psd.isHermitian, matFunc_eq_of_isHermitian _ hT_psd.isHermitian]
            congr 2; ext i j; simp only [Matrix.diagonal_apply]
            split_ifs
            · congr 1; simp [max_eq_left (hT_psd.eigenvalues_nonneg i), Real.mul_self_sqrt (hT_psd.eigenvalues_nonneg i)]
            · rfl
          rw [heq, matFunc_eq_of_isHermitian _ hT_psd.isHermitian]; exact (spectral_decomp_mat hT_psd.isHermitian).symm
        have hSΛ_tr : (S * Λ.applyId σ * Sᴴ).trace.re = 0 := by
          have h1 : (T * Λ.applyId σ).trace = (S * Λ.applyId σ * Sᴴ).trace := by
            calc (T * Λ.applyId σ).trace = (S * S * Λ.applyId σ).trace := by rw [hS_sq]
              _ = (Sᴴ * (S * Λ.applyId σ)).trace := by rw [hSH.eq, Matrix.mul_assoc]
              _ = (S * Λ.applyId σ * Sᴴ).trace := (Matrix.trace_mul_comm _ _).symm
          rw [← h1]; exact hq_zero
        have hSρ_tr : (S * ρ_tilde * Sᴴ).trace.re = 0 := by
          have hpos := hΛσ_dm.1.mul_mul_conjTranspose_same S
          have hdiag0 : ∀ i, (star (Sᴴ.mulVec (Pi.single i 1)) ⬝ᵥ
              (Λ.applyId σ).mulVec (Sᴴ.mulVec (Pi.single i 1))).re = 0 := by
            have hsum0 : ∑ i, ((S * Λ.applyId σ * Sᴴ) i i).re = 0 := by
              simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hSΛ_tr
            intro i
            have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
              have hj := hpos.re_dotProduct_nonneg (Pi.single j 1)
              simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hj).mp hsum0 i (Finset.mem_univ i)
            have hrew : (S * Λ.applyId σ * Sᴴ) i i =
                star (Sᴴ.mulVec (Pi.single i 1)) ⬝ᵥ (Λ.applyId σ).mulVec (Sᴴ.mulVec (Pi.single i 1)) := by
              have h1 : star (Pi.single i (1 : ℂ)) ⬝ᵥ (S * Λ.applyId σ * Sᴴ).mulVec (Pi.single i 1) =
                  (S * Λ.applyId σ * Sᴴ) i i := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
              rw [← h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                dotProduct_mulVec_conjTranspose]
            rwa [← hrew]
          have hsum_ρ : ∑ i, ((S * ρ_tilde * Sᴴ) i i).re = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hv0 := hsupp_t _ (posSemidef_mulVec_eq_zero_of_quad_eq_zero hΛσ_dm.1 (hdiag0 i))
              have hrew : (S * ρ_tilde * Sᴴ) i i =
                  star (Sᴴ.mulVec (Pi.single i 1)) ⬝ᵥ ρ_tilde.mulVec (Sᴴ.mulVec (Pi.single i 1)) := by
                have h1 : star (Pi.single i (1 : ℂ)) ⬝ᵥ (S * ρ_tilde * Sᴴ).mulVec (Pi.single i 1) =
                    (S * ρ_tilde * Sᴴ) i i := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
                rw [← h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                  dotProduct_mulVec_conjTranspose]
              rw [hrew, hv0, dotProduct_zero, Complex.zero_re]
          simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hsum_ρ
        have hp_zero : p = 0 := by
          have h1 : (T * ρ_tilde).trace = (S * ρ_tilde * Sᴴ).trace := by
            calc (T * ρ_tilde).trace = (S * S * ρ_tilde).trace := by rw [hS_sq]
              _ = (Sᴴ * (S * ρ_tilde)).trace := by rw [hSH.eq, Matrix.mul_assoc]
              _ = (S * ρ_tilde * Sᴴ).trace := (Matrix.trace_mul_comm _ _).symm
          change (T * ρ_tilde).trace.re = 0
          rw [h1]; exact hSρ_tr
        linarith
      have hq1p : q = 1 → p = 1 := by
        intro hqeq
        have h1q : ((1 - T) * Λ.applyId σ).trace.re = 0 := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hΛσ_dm.2, Complex.sub_re, Complex.one_re]
          linarith
        let S := matFunc (fun x => Real.sqrt (max x 0)) (1 - T)
        have hSH : S.IsHermitian := matFunc_isHermitian _ hT_le1.isHermitian
        have hS_sq : S * S = 1 - T := by
          dsimp only [S]; rw [matFunc_mul_matFunc _ _ hT_le1.isHermitian]
          have heq : matFunc (fun x => Real.sqrt (max x 0) * Real.sqrt (max x 0)) (1 - T) = matFunc (id : ℝ → ℝ) (1 - T) := by
            rw [matFunc_eq_of_isHermitian _ hT_le1.isHermitian, matFunc_eq_of_isHermitian _ hT_le1.isHermitian]
            congr 2; ext i j; simp only [Matrix.diagonal_apply]
            split_ifs
            · congr 1; simp [max_eq_left (hT_le1.eigenvalues_nonneg i), Real.mul_self_sqrt (hT_le1.eigenvalues_nonneg i)]
            · rfl
          rw [heq, matFunc_eq_of_isHermitian _ hT_le1.isHermitian]; exact (spectral_decomp_mat hT_le1.isHermitian).symm
        have hSΛ_tr : (S * Λ.applyId σ * Sᴴ).trace.re = 0 := by
          have h1 : ((1 - T) * Λ.applyId σ).trace = (S * Λ.applyId σ * Sᴴ).trace := by
            calc ((1 - T) * Λ.applyId σ).trace = (S * S * Λ.applyId σ).trace := by rw [hS_sq]
              _ = (Sᴴ * (S * Λ.applyId σ)).trace := by rw [hSH.eq, Matrix.mul_assoc]
              _ = (S * Λ.applyId σ * Sᴴ).trace := (Matrix.trace_mul_comm _ _).symm
          rw [← h1]; exact h1q
        have hSρ_tr : (S * ρ_tilde * Sᴴ).trace.re = 0 := by
          have hpos := hΛσ_dm.1.mul_mul_conjTranspose_same S
          have hdiag0 : ∀ i, (star (Sᴴ.mulVec (Pi.single i 1)) ⬝ᵥ
              (Λ.applyId σ).mulVec (Sᴴ.mulVec (Pi.single i 1))).re = 0 := by
            have hsum0 : ∑ i, ((S * Λ.applyId σ * Sᴴ) i i).re = 0 := by
              simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hSΛ_tr
            intro i
            have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by
              have hj := hpos.re_dotProduct_nonneg (Pi.single j 1)
              simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using hj).mp hsum0 i (Finset.mem_univ i)
            have hrew : (S * Λ.applyId σ * Sᴴ) i i =
                star (Sᴴ.mulVec (Pi.single i 1)) ⬝ᵥ (Λ.applyId σ).mulVec (Sᴴ.mulVec (Pi.single i 1)) := by
              have h1 : star (Pi.single i (1 : ℂ)) ⬝ᵥ (S * Λ.applyId σ * Sᴴ).mulVec (Pi.single i 1) =
                  (S * Λ.applyId σ * Sᴴ) i i := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
              rw [← h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                dotProduct_mulVec_conjTranspose]
            rwa [← hrew]
          have hsum_ρ : ∑ i, ((S * ρ_tilde * Sᴴ) i i).re = 0 :=
            Finset.sum_eq_zero fun i _ => by
              have hv0 := hsupp_t _ (posSemidef_mulVec_eq_zero_of_quad_eq_zero hΛσ_dm.1 (hdiag0 i))
              have hrew : (S * ρ_tilde * Sᴴ) i i =
                  star (Sᴴ.mulVec (Pi.single i 1)) ⬝ᵥ ρ_tilde.mulVec (Sᴴ.mulVec (Pi.single i 1)) := by
                have h1 : star (Pi.single i (1 : ℂ)) ⬝ᵥ (S * ρ_tilde * Sᴴ).mulVec (Pi.single i 1) =
                    (S * ρ_tilde * Sᴴ) i i := by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
                rw [← h1, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                  dotProduct_mulVec_conjTranspose]
              rw [hrew, hv0, dotProduct_zero, Complex.zero_re]
          simpa [Matrix.trace, Matrix.diag, Complex.re_sum] using hsum_ρ
        have h1p : ((1 - T) * ρ_tilde).trace.re = 0 := by
          have h1 : ((1 - T) * ρ_tilde).trace = (S * ρ_tilde * Sᴴ).trace := by
            calc ((1 - T) * ρ_tilde).trace = (S * S * ρ_tilde).trace := by rw [hS_sq]
              _ = (Sᴴ * (S * ρ_tilde)).trace := by rw [hSH.eq, Matrix.mul_assoc]
              _ = (S * ρ_tilde * Sᴴ).trace := (Matrix.trace_mul_comm _ _).symm
          rw [h1]; exact hSρ_tr
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, hρt_dm.2, Complex.sub_re, Complex.one_re] at h1p
        linarith
      have hbin_ge := binRelEnt_ge_neg_mul_log2_sub_one hp0 hp1 hq0 hq1 hq1p
      have hlogq_le : log2 q ≤ log2 (1 + η) - (n : ℝ) * (R + regRelEntEntang ρ₂ - 2 * δ) := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have h1η_pos : 0 < 1 + η := by linarith
        have hpow_pos : 0 < (2 : ℝ) ^ (-(n : ℝ) * (R + regRelEntEntang ρ₂ - 2 * δ)) :=
          Real.rpow_pos_of_pos (by norm_num) _
        have hle := div_le_div_of_nonneg_right (Real.log_le_log hq0 hq_bound) hlog2_pos.le
        have hrhs : Real.log ((1 + η) * (2 : ℝ) ^ (-(n : ℝ) * (R + regRelEntEntang ρ₂ - 2 * δ))) / Real.log 2 =
            log2 (1 + η) - (n : ℝ) * (R + regRelEntEntang ρ₂ - 2 * δ) := by
          rw [Real.log_mul h1η_pos.ne' hpow_pos.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2),
            add_div, mul_div_cancel_right₀ _ hlog2_pos.ne']
          unfold log2; ring
        calc log2 q = Real.log q / Real.log 2 := rfl
          _ ≤ Real.log ((1 + η) * (2 : ℝ) ^ (-(n : ℝ) * (R + regRelEntEntang ρ₂ - 2 * δ))) / Real.log 2 := hle
          _ = log2 (1 + η) - (n : ℝ) * (R + regRelEntEntang ρ₂ - 2 * δ) := hrhs
      have hη_le_n : log2 (1 + η) ≤ (n : ℝ) * δ := by
        rwa [div_le_iff₀ hn_r, mul_comm] at hη_rate
      have hneg_logq : (n : ℝ) * (R + regRelEntEntang ρ₂ - 3 * δ) ≤ -log2 q := by linarith
      have hneg_logq_nn : 0 ≤ (n : ℝ) * (R + regRelEntEntang ρ₂ - 3 * δ) := by
        have hE2_nn : 0 ≤ regRelEntEntang ρ₂ := regRelEntEntang_nonneg hρ₂
        nlinarith
      have hmul_p : (1 - 2 * ε) * ((n : ℝ) * (R + regRelEntEntang ρ₂ - 3 * δ)) ≤ -p * log2 q := by
        have h1 : (1 - 2 * ε) * ((n : ℝ) * (R + regRelEntEntang ρ₂ - 3 * δ)) ≤
            p * ((n : ℝ) * (R + regRelEntEntang ρ₂ - 3 * δ)) :=
          mul_le_mul_of_nonneg_right hp_ge hneg_logq_nn
        have h2 : p * ((n : ℝ) * (R + regRelEntEntang ρ₂ - 3 * δ)) ≤ p * (-log2 q) :=
          mul_le_mul_of_nonneg_left hneg_logq hp0.le
        linarith
      have hfinal : ((1 - 2 * ε) * (R + regRelEntEntang ρ₂ - 3 * δ - 1 / (n : ℝ)) - 1 / (n : ℝ)) * (n : ℝ) ≤
          (1 - 2 * ε) * ((n : ℝ) * (R + regRelEntEntang ρ₂ - 3 * δ)) - 1 := by
        have h1n : (1 / (n : ℝ)) * (n : ℝ) = 1 := one_div_mul_cancel hn_r.ne'
        have hsub : ((1 - 2 * ε) * (R + regRelEntEntang ρ₂ - 3 * δ - 1 / (n : ℝ)) - 1 / (n : ℝ)) * (n : ℝ) =
            (1 - 2 * ε) * ((n : ℝ) * (R + regRelEntEntang ρ₂ - 3 * δ)) - (1 - 2 * ε) - 1 := by
          have : (R + regRelEntEntang ρ₂ - 3 * δ - 1 / (n : ℝ)) * (n : ℝ) =
              (n : ℝ) * (R + regRelEntEntang ρ₂ - 3 * δ) - 1 := by
            rw [sub_mul, h1n]; ring
          calc _ = (1 - 2 * ε) * ((R + regRelEntEntang ρ₂ - 3 * δ - 1 / (n : ℝ)) * (n : ℝ)) -
                  (1 / (n : ℝ)) * (n : ℝ) := by ring
            _ = _ := by rw [this, h1n]; ring
        rw [hsub]; linarith
      have hdpi2' : binRelEnt p q ≤ qRelEnt ρ_tilde (Λ.applyId σ) :=
        hdpi2 (fun _ => hq0) (fun h => by
          have hne : q ≠ 1 := fun hq => by linarith [hq1p hq]
          exact sub_pos.mpr (lt_of_le_of_ne hq1 hne))
      linarith [hdpi1, hdpi2', hbin_ge, hmul_p, hfinal]
    -- Pass to limit as `n → ∞` using `regRelEntEntang_tendsto hz`!
    have htend_l : Tendsto (fun n : ℕ =>
        (1 - 2 * ε) * (R + regRelEntEntang ρ₂ - 3 * δ - 1 / (n : ℝ)) - 1 / (n : ℝ))
        atTop (𝓝 ((1 - 2 * ε) * (R + regRelEntEntang ρ₂ - 3 * δ))) := by
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using ((tendsto_const_nhds.sub h0).const_mul (1 - 2 * ε)).sub h0
    exact le_of_tendsto_of_tendsto htend_l (regRelEntEntang_tendsto hz)
      (eventually_atTop.mpr ⟨max (max N₁ N₂) 1, hlow⟩)
  -- Take `sSup` over all `c-ANE`-achievable rates `R`!
  unfold kdCANE
  by_cases hne : { R : ℝ | IsCANE_Achievable ρ₁ R }.Nonempty
  · have hsup : sSup { R : ℝ | IsCANE_Achievable ρ₁ R } ≤ regRelEntEntang z - regRelEntEntang ρ₂ :=
      csSup_le hne fun R hR => by linarith [hach R hR]
    linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty, zero_add]
    exact regRelEntEntang_marginal2_le hz

/-- **Theorem 6 (Shield-dimension-independent distillable-key strong superadditivity, `thm:kd-ssa`)**:
Conditional on `GQSLHypothesis`, every joint bipartite state `z` satisfies
`E_R^∞(z) ≥ max(K_D^{c-ANE}(z_{A₁B₁}) + E_R^∞(z_{A₂B₂}), E_R^∞(z_{A₁B₁}) + K_D^{c-ANE}(z_{A₂B₂}))`. -/
theorem distillable_key_ssa {A₁ B₁ A₂ B₂ : Type}
    [Fintype A₁] [DecidableEq A₁] [Fintype B₁] [DecidableEq B₁]
    [Fintype A₂] [DecidableEq A₂] [Fintype B₂] [DecidableEq B₂]
    [Nonempty A₁] [Nonempty B₁] [Nonempty A₂] [Nonempty B₂]
    (hGQSL : GQSLHypothesis)
    {z : Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ}
    (hz : IsDensityMatrix z) :
    max (kdCANE (marginal1 z) + regRelEntEntang (marginal2 z))
        (regRelEntEntang (marginal1 z) + kdCANE (marginal2 z)) ≤
      regRelEntEntang z := by
  refine max_le (distillable_key_ssa_slot1 hGQSL hz) ?_
  -- Swap slots 1 and 2 via `Equiv.prodComm`!
  let eA : (A₂ × A₁) ≃ (A₁ × A₂) := Equiv.prodComm A₂ A₁
  let eB : (B₂ × B₁) ≃ (B₁ × B₂) := Equiv.prodComm B₂ B₁
  let z' := z.submatrix (Prod.map eA eB) (Prod.map eA eB)
  have hz' : IsDensityMatrix z' := by
    refine ⟨hz.1.submatrix _, ?_⟩
    simp only [Matrix.trace, Matrix.diag, z', Matrix.submatrix_apply]
    exact ((Equiv.prodCongr eA eB).sum_comp _).trans hz.2
  have hm1' : marginal1 z' = marginal2 z := by
    ext ⟨a₂, b₂⟩ ⟨a₂', b₂'⟩
    simp [marginal1, marginal2, partialTraceRight, partialTraceLeft, z', regroupEquiv, eA, eB]
  have hm2' : marginal2 z' = marginal1 z := by
    ext ⟨a₁, b₁⟩ ⟨a₁', b₁'⟩
    simp [marginal1, marginal2, partialTraceRight, partialTraceLeft, z', regroupEquiv, eA, eB]
  have hE' : regRelEntEntang z' = regRelEntEntang z :=
    regRelEntEntang_submatrix_bipartite eA eB hz
  have hslot := distillable_key_ssa_slot1 hGQSL hz'
  rw [hm1', hm2', hE'] at hslot
  linarith

end GQSLDistillableKey

end InfoTheory.PaperProofs.RegularizedReeAdditivityBounds
