import InfoTheory.PaperProofs.QuantumRateDistortionNonadditivitySupport.Thm2Scalar

/-!
# From channels and purifications to the matrix converse

Generic facts about `Ep` and `Ek` (normalization, nonnegativity, the trivial-receiver-ancilla
purification), and the one-copy transport from the alphabet `Fin 1 → Fin 2` to `Fin 2`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity

open Matrix Real
open scoped Matrix ComplexOrder ComplexConjugate BigOperators

section Generic

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Purification with environment `X = Fin n` (Kraus index) and trivial receiver ancilla. -/
def canonM (w : α → ℝ) (N : KChan α β) : Matrix (α × Fin N.n) (β × Unit) ℂ :=
  Matrix.of fun r c => (Real.sqrt (w r.1) : ℂ) * N.K r.2 c.1 r.1

theorem canonM_isPurif (w : α → ℝ) (N : KChan α β) : IsPurif (omega w N) (canonM w N) := by
  intro a b a' b'
  simp [canonM, omega]

theorem kraus_diag_sum (N : KChan α β) (a : α) :
    ∑ j, ∑ b, N.K j b a * star (N.K j b a) = 1 := by
  have h := congrFun (congrFun N.tp a) a
  rw [Matrix.sum_apply] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h
  rw [← h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem trace_omega {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1) (N : KChan α β) :
    ∑ a, ∑ b, omega w N (a, b) (a, b) = 1 := by
  have e : ∀ a b, omega w N (a, b) (a, b) = (w a : ℂ) * ∑ j, N.K j b a * star (N.K j b a) := by
    intro a b
    simp only [omega, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : (Real.sqrt (w a) : ℂ) * Real.sqrt (w a) = w a := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 a)]
    linear_combination (N.K j b a * (starRingEnd ℂ) (N.K j b a)) * this
  simp only [e, ← Finset.mul_sum]
  have : ∀ a, ∑ b, ∑ j, N.K j b a * star (N.K j b a) = 1 := by
    intro a; rw [Finset.sum_comm]; exact kraus_diag_sum N a
  simp only [this, mul_one]
  exact_mod_cast hw

theorem sum_sq_of_isPurif {X Y : Type} [Fintype X] [Fintype Y] {ω : Matrix (α × β) (α × β) ℂ}
    {M : Matrix (α × X) (β × Y) ℂ} (h : IsPurif ω M) :
    ((∑ r, ∑ c, ‖M r c‖ ^ 2 : ℝ) : ℂ) = ∑ a, ∑ b, ω (a, b) (a, b) := by
  push_cast
  simp only [← Complex.mul_conj', Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← h a b a b]
  rfl

theorem S_nonneg_of_purif {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1) {N : KChan α β}
    {M : Matrix (α × X) (β × Y) ℂ} (h : IsPurif (omega w N) M) : 0 ≤ S (M * Mᴴ) := by
  rw [S_MMH]
  have hsum : ∑ i, sv M i = 1 := by
    rw [sum_sv]
    apply Complex.ofReal_injective
    rw [sum_sq_of_isPurif h, trace_omega hw0 hw]; simp
  refine Finset.sum_nonneg fun i _ => negPLogP_nonneg' (sv_nonneg M i) ?_
  rw [← hsum]; exact Finset.single_le_sum (fun j _ => sv_nonneg M j) (Finset.mem_univ i)

theorem Ep_nonneg {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1) (N : KChan α β) :
    0 ≤ Ep (omega w N) := by
  apply Real.sInf_nonneg
  rintro r ⟨X, Y, _, _, _, _, M, hM, rfl⟩
  exact S_nonneg_of_purif hw0 hw hM

theorem Ep_le {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1) (N : KChan α β)
    {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {M : Matrix (α × X) (β × Y) ℂ} (h : IsPurif (omega w N) M) :
    Ep (omega w N) ≤ S (M * Mᴴ) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro r ⟨X, Y, _, _, _, _, M, hM, rfl⟩
    exact S_nonneg_of_purif hw0 hw hM
  · exact ⟨X, Y, inferInstance, inferInstance, inferInstance, inferInstance, M, h, rfl⟩

theorem le_Ep {w : α → ℝ} (N : KChan α β) {b : ℝ}
    (H : ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      (M : Matrix (α × X) (β × Y) ℂ), IsPurif (omega w N) M → b ≤ S (M * Mᴴ)) :
    b ≤ Ep (omega w N) := by
  apply le_csInf
  · exact ⟨_, Fin N.n, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
      canonM w N, canonM_isPurif w N, rfl⟩
  · rintro r ⟨X, Y, _, _, _, _, M, hM, rfl⟩
    exact H X Y M hM

theorem sum_prodW {w : α → ℝ} (hw : ∑ a, w a = 1) (k : ℕ) : ∑ f, prodW w k f = 1 := by
  unfold prodW
  rw [← Fintype.piFinset_univ, Finset.sum_prod_piFinset Finset.univ (fun _ a => w a)]
  simp [hw]

theorem prodW_nonneg {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (k : ℕ) (f : Fin k → α) :
    0 ≤ prodW w k f := Finset.prod_nonneg fun i _ => hw0 (f i)

theorem Ek_le {w : α → ℝ} (hw0 : ∀ a, 0 ≤ w a) (hw : ∑ a, w a = 1) {k : ℕ} {D : ℝ}
    {N : KChan (Fin k → α) (Fin k → α)} (hN : avgDist w k N ≤ D) :
    Ek w k D ≤ Ep (omega (prodW w k) N) := by
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro e ⟨N, -, rfl⟩
    exact Ep_nonneg (prodW_nonneg hw0 k) (sum_prodW hw k) N
  · exact ⟨N, hN, rfl⟩

theorem le_Ek {w : α → ℝ} {k : ℕ} {D b : ℝ}
    (hne : ∃ N : KChan (Fin k → α) (Fin k → α), avgDist w k N ≤ D)
    (H : ∀ N : KChan (Fin k → α) (Fin k → α), avgDist w k N ≤ D →
      b ≤ Ep (omega (prodW w k) N)) : b ≤ Ek w k D := by
  apply le_csInf
  · obtain ⟨N, hN⟩ := hne; exact ⟨_, N, hN, rfl⟩
  · rintro e ⟨N, hN, rfl⟩; exact H N hN

/-- `∑_j ∑_b K_j(b,a) conj K_j(b,a') = δ_{a a'}` (trace preservation). -/
theorem kraus_sum (N : KChan α β) (a a' : α) :
    ∑ j, ∑ b, N.K j b a * star (N.K j b a') = if a = a' then 1 else 0 := by
  have h := congrFun (congrFun N.tp a') a
  rw [Matrix.sum_apply] at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h
  rw [Matrix.one_apply] at h
  rw [show (if a = a' then (1 : ℂ) else 0) = if a' = a then 1 else 0 by
    by_cases e : a = a' <;> simp [e, eq_comm], ← h]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- A purification of `(id ⊗ N)(ψ_w)` has reference marginal `diag(w)`. -/
theorem refMarg_of_isPurif {X Y : Type} [Fintype X] [Fintype Y] {w : α → ℝ}
    (hw0 : ∀ a, 0 ≤ w a) {N : KChan α α} {M : Matrix (α × X) (α × Y) ℂ}
    (h : IsPurif (omega w N) M) : RefMarg M w := by
  intro a a'
  have e1 : ∑ x, ∑ c : α × Y, M (a, x) c * star (M (a', x) c) =
      ∑ b, omega w N (a, b) (a', b) := by
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => h a b a' b
  rw [e1]
  simp only [omega, Matrix.of_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  have e2 : ∀ b j, (Real.sqrt (w a) : ℂ) * N.K j b a *
      ((Real.sqrt (w a') : ℂ) * (starRingEnd ℂ) (N.K j b a')) =
      ((Real.sqrt (w a) : ℂ) * Real.sqrt (w a')) * (N.K j b a * star (N.K j b a')) := by
    intro b j; rw [Complex.star_def]; ring
  simp only [e2, ← Finset.mul_sum]
  rw [Finset.sum_comm, kraus_sum]
  by_cases e : a = a'
  · subst e; simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hw0 a)]
  · simp [e]

end Generic

/-! ### The one-copy alphabet `Fin 1 → Fin 2` -/

/-- `Fin 2 ≃ (Fin 1 → Fin 2)`, `a ↦ const a`. -/
def c1 : Fin 2 ≃ (Fin 1 → Fin 2) where
  toFun a := fun _ => a
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i => by fin_cases i; rfl

/-- Transport of a one-copy purification matrix to the `Fin 2` reference/output alphabet. -/
def red {X Y : Type} (M : Matrix ((Fin 1 → Fin 2) × X) ((Fin 1 → Fin 2) × Y) ℂ) :
    Matrix (Fin 2 × X) (Fin 2 × Y) ℂ :=
  M.submatrix (c1.prodCongr (Equiv.refl X)) (c1.prodCongr (Equiv.refl Y))

theorem S_red {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (M : Matrix ((Fin 1 → Fin 2) × X) ((Fin 1 → Fin 2) × Y) ℂ) :
    S (red M * (red M)ᴴ) = S (M * Mᴴ) := by
  unfold red
  rw [conjTranspose_submatrix, submatrix_mul_equiv]
  have := S_reindex (c1.prodCongr (Equiv.refl X)).symm (M * Mᴴ)
  rw [Matrix.reindex_apply, Equiv.symm_symm] at this
  exact this

@[simp] theorem c1_apply (a : Fin 2) (i : Fin 1) : c1 a i = a := rfl

theorem prodW_one (w : Fin 2 → ℝ) (a : Fin 2) : prodW w 1 (c1 a) = w a := by
  simp [prodW, c1]

theorem update_c1 (f : Fin 1 → Fin 2) (c : Fin 2) : Function.update f 0 c = c1 c := by
  funext i; fin_cases i; simp [c1]

theorem refMarg_red {X Y : Type} [Fintype X] [Fintype Y] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {N : KChan (Fin 1 → Fin 2) (Fin 1 → Fin 2)}
    {M : Matrix ((Fin 1 → Fin 2) × X) ((Fin 1 → Fin 2) × Y) ℂ}
    (h : IsPurif (omega (prodW (qw p) 1) N) M) : RefMarg (red M) (qw p) := by
  have hw0 : ∀ f, 0 ≤ prodW (qw p) 1 f := prodW_nonneg (fun a => by
    fin_cases a <;> simp [qw] <;> linarith) 1
  have H := refMarg_of_isPurif hw0 h
  intro a a'
  have := H (c1 a) (c1 a')
  have e : ∀ x, ∑ c : Fin 2 × Y, red M (a, x) c * star (red M (a', x) c) =
      ∑ c, M (c1 a, x) c * star (M (c1 a', x) c) := by
    intro x
    exact (c1.prodCongr (Equiv.refl Y)).sum_comp (fun c => M (c1 a, x) c * star (M (c1 a', x) c))
  simp only [e, this, c1.injective.eq_iff, prodW_one]

theorem avgDist_one (w : Fin 2 → ℝ) (N : KChan (Fin 1 → Fin 2) (Fin 1 → Fin 2)) :
    avgDist w 1 N = 1 - copyFid w (omega (prodW w 1) N) 0 := by
  simp [avgDist]

/-- The one-copy fidelity is `‖G‖_F²` for any purification. -/
theorem copyFid_eq_frob {X Y : Type} [Fintype X] [Fintype Y] {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {N : KChan (Fin 1 → Fin 2) (Fin 1 → Fin 2)}
    {M : Matrix ((Fin 1 → Fin 2) × X) ((Fin 1 → Fin 2) × Y) ℂ}
    (h : IsPurif (omega (prodW (qw p) 1) N) M) :
    copyFid (qw p) (omega (prodW (qw p) 1) N) 0 = frob (Gmat p (red M)) := by
  set ω := omega (prodW (qw p) 1) N
  set u : ℂ := (Real.sqrt p : ℂ)
  set v : ℂ := (Real.sqrt (1 - p) : ℂ)
  set A : Fin 2 → X → Y → ℂ := fun a x y => M (c1 a, x) (c1 a, y)
  have hω : ∀ a c, ω (c1 a, c1 a) (c1 c, c1 c) = ∑ x, ∑ y, A a x y * star (A c x y) :=
    fun a c => (h (c1 a) (c1 a) (c1 c) (c1 c)).symm
  have hpsi : ∀ a b : Fin 2, psi (qw p) a b = if a = b then (if a = 0 then u else v) else 0 := by
    intro a b; fin_cases a <;> fin_cases b <;> simp [psi, qw, u, v]
  -- the complex sum defining the fidelity
  have hsum : (∑ f : Fin 1 → Fin 2, ∑ g : Fin 1 → Fin 2, ∑ c : Fin 2,
      star (psi (qw p) (f 0) (g 0)) * ω (f, g) (Function.update f 0 c, Function.update g 0 c) *
        psi (qw p) c c) =
      ∑ x, ∑ y, ((u * A 0 x y + v * A 1 x y) * star (u * A 0 x y + v * A 1 x y)) := by
    have hs1 : ∀ F : (Fin 1 → Fin 2) → ℂ, ∑ f, F f = ∑ a, F (c1 a) := fun F => (c1.sum_comp F).symm
    simp only [hs1, update_c1, c1_apply]
    simp +decide only [Fin.sum_univ_two, hpsi, hω, ite_true, ite_false, star_zero, zero_mul,
      mul_zero, add_zero, zero_add]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hu : star u = u := by simp [u, Complex.star_def, Complex.conj_ofReal]
    have hv : star v = v := by simp [v, Complex.star_def, Complex.conj_ofReal]
    simp only [star_add, star_mul', hu, hv]
    ring
  have hG : ∀ x y, Gmat p (red M) x y = u * A 0 x y + v * A 1 x y := by
    intro x y; simp [Gmat, red, A, u, v, c1]
  unfold copyFid
  rw [hsum, frob]
  simp only [hG]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Complex.star_def, Complex.mul_conj']
  norm_cast

end InfoTheory.PaperProofs.QuantumRateDistortionNonadditivity
