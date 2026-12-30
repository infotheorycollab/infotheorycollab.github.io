import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Protocol

/-!
# One resource simulates a qubit-input channel for all inputs iff it does so for each input
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

theorem kron_proj_gen {A B A' B' : Type} [Fintype A] [Fintype B] (K : Matrix A' A ℂ)
    (L : Matrix B' B ℂ) (M : Matrix A B ℂ) :
    (K ⊗ₖ L) * proj M * (K ⊗ₖ L)ᴴ = proj (K * M * Lᵀ) := by
  have h1 : ∀ p : A' × B', (K * M * Lᵀ) p.1 p.2 = ∑ x : A × B, (K ⊗ₖ L) p x * M x.1 x.2 := by
    intro p
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  ext p q
  simp only [proj, Matrix.of_apply]
  rw [h1, h1, star_sum, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul', Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun x _ => by simp only [Matrix.of_apply]; ring

/-! ### Running a protocol next to a reference system -/

namespace Locc
variable {A' B' R T : Type} [Fintype A'] [DecidableEq A'] [Fintype B'] [DecidableEq B']
  [Fintype R] [DecidableEq R] [Fintype T] [DecidableEq T]

theorem kron_complete {A : Type} [Fintype A] [DecidableEq A] {m : ℕ} {X : Fin m → Type}
    [∀ k, Fintype (X k)] (K : ∀ k, Matrix (X k) A ℂ) (hK : ∑ k, (K k)ᴴ * K k = 1) :
    ∑ k, ((1 : Matrix R R ℂ) ⊗ₖ K k)ᴴ * ((1 : Matrix R R ℂ) ⊗ₖ K k) = 1 := by
  have h : ∀ k, ((1 : Matrix R R ℂ) ⊗ₖ K k)ᴴ * ((1 : Matrix R R ℂ) ⊗ₖ K k) =
      (1 : Matrix R R ℂ) ⊗ₖ ((K k)ᴴ * K k) := fun k => by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]; simp
  simp only [h]
  rw [← Matrix.one_kronecker_one, ← hK]
  ext p q
  simp [Matrix.sum_apply, Finset.mul_sum]

/-- Sums over records only depend on the protocol. -/
theorem sum_of_eq {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {β : Type} [AddCommMonoid β] {P Q : Locc A' B' A B} (h : P = Q)
    (f : Matrix A' A ℂ → Matrix B' B ℂ → β) :
    ∑ l, f (P.opA l) (P.opB l) = ∑ l, f (Q.opA l) (Q.opB l) := by subst h; rfl

/-- Run `P` next to an untouched reference `R` held by Alice, then apply the isometry `V`. -/
def besides (V : Matrix T (R × A') ℂ) (hV : Vᴴ * V = 1) :
    {A B : Type} → [Fintype A] → [DecidableEq A] → [Fintype B] → [DecidableEq B] →
    Locc A' B' A B → Locc T B' (R × A) B
  | _, _, _, _, _, _, .done => .alice 1 (fun _ => T) (fun _ => V) (by simpa using hV) fun _ => .done
  | _, _, _, _, _, _, @alice _ _ _ _ _ _ _ _ _ _ _ _ m X _ _ K hK next =>
      .alice m (fun k => R × X k) (fun k => (1 : Matrix R R ℂ) ⊗ₖ K k)
        (kron_complete K hK)
        fun k => besides V hV (next k)
  | _, _, _, _, _, _, @bob _ _ _ _ _ _ _ _ _ _ _ _ m X _ _ K hK next =>
      .bob m X K hK fun k => besides V hV (next k)

theorem sum_besides (V : Matrix T (R × A') ℂ) (hV : Vᴴ * V = 1) {β : Type} [AddCommMonoid β]
    {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (P : Locc A' B' A B)
    (f : Matrix T (R × A) ℂ → Matrix B' B ℂ → β) :
    ∑ l, f ((besides V hV P).opA l) ((besides V hV P).opB l) =
      ∑ l, f (V * ((1 : Matrix R R ℂ) ⊗ₖ P.opA l)) (P.opB l) := by
  induction P with
  | done =>
    have e : besides (R := R) V hV (.done : Locc A' B' A' B') =
        .alice 1 (fun _ => T) (fun _ => V) (by simpa using hV) (fun _ => .done) := by
      first | rfl | rw [besides]
    rw [sum_of_eq e f, sum_leaf_alice, sum_leaf_done]
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [sum_leaf_done]
    simp [opA, opB]
  | alice m X K hK next ih =>
    have e : besides (R := R) V hV (.alice m X K hK next) =
        .alice m (fun k => R × X k) (fun k => (1 : Matrix R R ℂ) ⊗ₖ K k) (kron_complete K hK)
          (fun k => besides V hV (next k)) := by first | rfl | rw [besides]
    rw [sum_of_eq e f, sum_leaf_alice, sum_leaf_alice]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := ih k (fun a b => f (a * ((1 : Matrix R R ℂ) ⊗ₖ K k)) b)
    simp only [opA, opB]
    rw [this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  | bob m X K hK next ih =>
    have e : besides (R := R) V hV (.bob m X K hK next) =
        .bob m X K hK (fun k => besides V hV (next k)) := by first | rfl | rw [besides]
    rw [sum_of_eq e f, sum_leaf_bob, sum_leaf_bob]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact ih k (fun a b => f a (b * K k))

/-- The operation on a pure state, in terms of coefficient matrices. -/
theorem app_proj {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (P : Locc A' B' A B) (M : Matrix A B ℂ) :
    P.app (proj M) = ∑ l, proj (P.opA l * M * (P.opB l)ᵀ) := by
  unfold app
  exact Finset.sum_congr rfl fun l _ => kron_proj_gen _ _ _

end Locc

section convert
variable {R D A₀ B₀ : Type} [Fintype R] [DecidableEq R] [Fintype D] [DecidableEq D]
  [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀]

/-- No LOCC conversion of a pure state lowers the average largest Schmidt coefficient. -/
theorem tailRoof_le_of_convert (Q : Locc R D A₀ B₀) (Φ : Matrix A₀ B₀ ℂ) (hΦ : hs Φ = 1)
    {σ : Matrix (R × D) (R × D) ℂ} (h : Q.app (proj Φ) = σ) : tailRoof σ ≤ 1 - lamMax Φ := by
  let e : Unit × A₀ ≃ A₀ := Equiv.punitProd A₀
  let M : Matrix (Unit × A₀) B₀ ℂ := Φ.submatrix e id
  have hb : ∀ l, ((1 : Matrix Unit Unit ℂ) ⊗ₖ Q.opA l) * M * (Q.opB l)ᵀ =
      (Q.opA l * Φ * (Q.opB l)ᵀ).submatrix (Equiv.punitProd R) id := fun l => by
    ext ⟨u, r⟩ d
    simp [Matrix.mul_apply, M, e, Fintype.sum_prod_type]
  have hh : ∀ {S E : Type} [Fintype S] [Fintype E] (Y : Matrix S E ℂ),
      hs (Y.submatrix (Equiv.punitProd S) id) = hs Y := fun Y => by
    simp [hs, Fintype.sum_prod_type]
  have hl : ∀ {S E : Type} [Fintype S] [DecidableEq S] [Fintype E] [DecidableEq E]
      (Y : Matrix S E ℂ), lamMax (Y.submatrix (Equiv.punitProd S) id) = lamMax Y := fun Y => by
    have h : ∀ x, hv (Y.submatrix (Equiv.punitProd _) id *ᵥ x) = hv (Y *ᵥ x) := fun x => by
      simp [hv, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
    exact le_antisymm (lamMax_le (lamMax_nonneg _) fun x => by rw [h]; exact hv_mulVec_le _ _)
      (lamMax_le (lamMax_nonneg _) fun x => by rw [← h]; exact hv_mulVec_le _ _)
  have h1 := Q.sum_hs M
  have h2 := Q.lamMax_le_sum M
  simp only [hb, hh, hl, M, e] at h1 h2
  rw [hΦ] at h1
  rw [← h, Q.app_proj]
  refine (roof_le tail_homog _ h1).trans ?_
  simp only [tail, Finset.sum_sub_distrib]
  rw [h1]; linarith

variable {A : Type} [Fintype A] [DecidableEq A]

/-- A simulator turns the resource into the output for any chosen pure input. -/
theorem convert_of_simulates {N : Chan A D} {P : Locc Unit D (A × A₀) B₀} {Φ : Matrix A₀ B₀ ℂ}
    (h : Simulates P (proj Φ) N) (X : Matrix R A ℂ) (hX : hs X = 1) :
    ∃ Q : Locc R D A₀ B₀, Q.app (proj Φ) = N.ext (proj X) := by
  let V : Matrix R (R × Unit) ℂ := Matrix.of fun r p => if r = p.1 then 1 else 0
  have hV : Vᴴ * V = 1 := by
    ext ⟨r, u⟩ ⟨r', u'⟩
    simp [V, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  let I : Matrix (R × (A × A₀)) A₀ ℂ := Matrix.of fun p a => if p.2.2 = a then X p.1 p.2.1 else 0
  have hI : Iᴴ * I = 1 := by
    ext a a'
    have hX' : ∑ r, ∑ b, star (X r b) * X r b = 1 := by
      have : ((hs X : ℝ) : ℂ) = 1 := by rw [hX]; simp
      rw [← this, hs]; push_cast
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
        rw [RCLike.star_def, Complex.conj_mul']
    by_cases haa : a = a'
    · subst haa
      simp only [I, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fintype.sum_prod_type, Matrix.one_apply_eq, apply_ite star, star_zero, ite_mul, zero_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_eq]
      simpa using hX'
    · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, I, Matrix.of_apply,
        Matrix.one_apply_ne haa]
      refine Finset.sum_eq_zero fun p _ => ?_
      by_cases h1 : p.2.2 = a
      · have : p.2.2 ≠ a' := fun h2 => haa (h1.symm.trans h2)
        simp [this]
      · simp [h1]
  refine ⟨.alice 1 (fun _ => R × (A × A₀)) (fun _ => I) (by simpa using hI)
    fun _ => P.besides V hV, ?_⟩
  rw [Locc.app_proj, Locc.sum_leaf_alice]
  simp only [Finset.univ_unique, Finset.sum_singleton, Locc.opA, Locc.opB]
  have h1 := Locc.sum_besides V hV P (fun a b => proj (a * I * Φ * bᵀ))
  simp only [Matrix.mul_assoc] at h1 ⊢
  rw [h1, ext_proj, ((Locc.simulates_iff P Φ N).1 h).mul X]
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  have hj : I * Φ = Locc.joint X Φ := by
    ext p b; simp [I, Locc.joint, Matrix.mul_apply]
  have h2 := Locc.branch_eq P X Φ l
  rw [← hj] at h2
  have h3 : V * (((1 : Matrix R R ℂ) ⊗ₖ P.opA l) * (I * Φ) * (P.opB l)ᵀ) =
      X * (P.eff Φ l)ᵀ := by
    rw [h2]; ext r d; simp [V, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [← h3]; simp only [Matrix.mul_assoc]

end convert

section main
variable {D A₀ B₀ : Type} [Fintype D] [DecidableEq D]
  [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀]

/-- **Theorem 1, part 1.** For a channel with qubit input and a pure resource `Φ`, the following
are equivalent: (a) one one-way protocol simulates `N` on all inputs; (b) one LOCC protocol does;
(c) for each pure two-qubit input separately, some LOCC protocol turns `Φ` into the corresponding
output; (d) `λ_max(Φ) ≤ 1 - t(N)`. -/
theorem one_shot_tfae (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) (Φ : Matrix A₀ B₀ ℂ)
    (hΦ : hs Φ = 1) : List.TFAE
      [∃ P : Locc Unit D (Fin 2 × A₀) B₀, P.OneWay ∧ Simulates P (proj Φ) N,
       ∃ P : Locc Unit D (Fin 2 × A₀) B₀, Simulates P (proj Φ) N,
       ∀ X : Matrix (Fin 2) (Fin 2) ℂ, hs X = 1 →
         ∃ Q : Locc (Fin 2) D A₀ B₀, Q.app (proj Φ) = N.ext (proj X),
       lamMax Φ ≤ 1 - chanTail N] := by
  tfae_have 1 → 2 := fun ⟨P, _, h⟩ => ⟨P, h⟩
  tfae_have 2 → 3 := fun ⟨_, h⟩ X hX => convert_of_simulates h X hX
  tfae_have 3 → 4 := by
    intro h
    have hle : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, hs X = 1 →
        tailRoof (N.ext (proj X)) ≤ 1 - lamMax Φ := fun X hX => by
      obtain ⟨Q, hQ⟩ := h X hX
      exact tailRoof_le_of_convert Q Φ hΦ hQ
    rcases le_total (1 - lamMax Φ) (1 / 2) with h2 | h2
    · have h0 : 0 ≤ 1 - lamMax Φ := by
        have := lamMax_le_hs Φ; rw [hΦ] at this; linarith
      have := chanTail_le (mem_effSet_of_forall_le hD N h0 h2 hle)
      linarith
    · have := chanTail_le_half hD N
      linarith
  tfae_have 4 → 1 := fun h =>
    exists_simulator N (chanTail_nonneg N) (chanTail_le_half hD N) (chanTail_mem hD N) Φ hΦ h
  tfae_finish

/-! ### Entanglement-breaking channels -/

/-- An unnormalized separable operator: a finite sum of projections on product vectors. -/
def Separable {A B : Type} (S : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (m : ℕ) (a : Fin m → A → ℂ) (b : Fin m → B → ℂ), S = ∑ k, proj (Matrix.vecMulVec (a k) (b k))

/-- `N` is entanglement breaking: every output with a finite reference is separable. -/
def EntBreaking {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Chan A B) : Prop :=
  ∀ (n : ℕ) (ρ : Matrix (Fin n × A) (Fin n × A) ℂ), IsState ρ → Separable (N.ext ρ)

theorem tail_vecMulVec {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (a : A → ℂ) (b : B → ℂ) : tail (Matrix.vecMulVec a b) = 0 := by
  have h1 : hs (Matrix.vecMulVec a b) = hv a * hv b := by
    simp only [hs, hv, Matrix.vecMulVec_apply, norm_mul, mul_pow, Finset.sum_mul_sum]
  refine le_antisymm ?_ (by have := lamMax_le_hs (Matrix.vecMulVec a b); rw [tail]; linarith)
  rw [tail, h1, sub_nonpos]
  have h2 := hv_mulVec_le (Matrix.vecMulVec a b) (star b)
  have h3 : Matrix.vecMulVec a b *ᵥ star b = ((hv b : ℝ) : ℂ) • a := by
    have hb : b ⬝ᵥ star b = (hv b : ℂ) := by rw [dotProduct_comm]; exact star_dot_self b
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    rw [← hb, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h3, hv_smul, hv_star, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  rcases (hv_nonneg b).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact lamMax_nonneg _
  · nlinarith

/-- **Theorem 1.** `t(N) = 0` exactly for entanglement-breaking channels. -/
theorem chanTail_eq_zero_iff (hD : 2 ≤ Fintype.card D) (N : Chan (Fin 2) D) :
    chanTail N = 0 ↔ EntBreaking N := by
  constructor
  · intro h n ρ hρ
    have hm := chanTail_mem hD N
    rw [h] at hm
    obtain ⟨ι, _, w, hw, hfam, hY⟩ := hm
    have hz : ∀ i a, (w i).2.2.2 a = 0 := fun i a => by
      have := congrFun (congrFun hY a) a
      simp only [Complex.ofReal_zero, zero_smul, Matrix.zero_apply, Matrix.sum_apply, out,
        Matrix.of_apply, RCLike.star_def, Complex.mul_conj'] at this
      have h2 : ∑ i, ‖(w i).2.2.2 a‖ ^ 2 = 0 := by exact_mod_cast this.symm
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖(w k).2.2.2 a‖).1 h2 i
        (Finset.mem_univ _)
      simpa using this
    obtain ⟨X, hX, -⟩ := hρ.ensemble
    let e := Fintype.equivFin ((Fin n × Fin 2) × ι)
    refine ⟨_, fun k => X (e.symm k).1 *ᵥ star (w (e.symm k).2).2.2.1,
      fun k => (w (e.symm k).2).1, ?_⟩
    rw [e.symm.sum_comp (fun p : (Fin n × Fin 2) × ι =>
      proj (Matrix.vecMulVec (X p.1 *ᵥ star (w p.2).2.2.1) (w p.2).1)), hX, ext_sum_proj]
    symm
    rw [Fintype.sum_prod_type]
    symm
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hfam.mul (X k)]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    ext r d
    simp only [Matrix.mul_apply, Matrix.transpose_apply, op, Matrix.of_apply, hz, star_zero,
      mul_zero, add_zero, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Pi.star_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro h
    refine le_antisymm (csSup_le (tail_set_nonempty N) ?_) (chanTail_nonneg N)
    rintro r ⟨n, ρ, hρ, rfl⟩
    obtain ⟨m, a, b, hS⟩ := h n ρ hρ
    have h1 : ∑ k, hs (Matrix.vecMulVec (a k) (b k)) = 1 :=
      sum_hs_of_state (ext_isState N hρ) hS
    rw [hS]
    refine (roof_le tail_homog _ h1).trans ?_
    simp [tail_vecMulVec]

end main

end InfoTheory.PaperProofs.QubitLocc
