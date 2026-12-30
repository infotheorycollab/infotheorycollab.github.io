import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Heralded

/-!
# Tensor powers and the entanglement cost of heralded channels
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

/-! ### Tensor powers -/

section power
variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

/-- Tensor product of a family of matrices. -/
def powMat {n : ℕ} (K : Fin n → Matrix B A ℂ) : Matrix (Fin n → B) (Fin n → A) ℂ :=
  Matrix.of fun y x => ∏ i, K i (y i) (x i)

theorem powMat_mul {n : ℕ} (K : Fin n → Matrix C B ℂ) (L : Fin n → Matrix B A ℂ) :
    powMat K * powMat L = powMat fun i => K i * L i := by
  ext y x
  simp only [powMat, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem powMat_conjTranspose {n : ℕ} (K : Fin n → Matrix B A ℂ) :
    (powMat K)ᴴ = powMat fun i => (K i)ᴴ := by
  ext y x; simp [powMat, Matrix.conjTranspose_apply]

theorem powMat_one {n : ℕ} : powMat (fun _ : Fin n => (1 : Matrix A A ℂ)) = 1 := by
  ext y x
  simp only [powMat, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The `n`-fold tensor power `N^{⊗n}`. -/
def Chan.pow (N : Chan A B) (n : ℕ) : Chan (Fin n → A) (Fin n → B) where
  κ := Fin n → N.κ
  K := fun s => powMat fun i => N.K (s i)
  tp := by
    classical
    simp only [powMat_conjTranspose, powMat_mul]
    rw [← powMat_one, ← N.tp]
    ext y x
    simp only [powMat, Matrix.sum_apply, Matrix.of_apply]
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem EF_reindex_right_le {R B' : Type} [Fintype R] [DecidableEq R] [Fintype B']
    [DecidableEq B'] (e : B' ≃ B) (σ : Matrix (R × B) (R × B) ℂ) (hσ : IsState σ) :
    EF (σ.submatrix (Prod.map id e) (Prod.map id e)) ≤ EF σ := by
  refine le_EF hσ fun m p ψ hp hp1 hψ hσ' => ?_
  refine (EF_le p (fun k => (ψ k).submatrix id e) hp hp1
    (fun k => (hs_submatrix (ψ k) (Equiv.refl R) e).trans (hψ k)) ?_).trans (le_of_eq ?_)
  · rw [hσ']; ext x y; simp [Matrix.sum_apply, proj]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have h1 := ent_submatrix (ψ k) (Equiv.refl R) e
    rw [ent_eq_vN (hψ k), ent_eq_vN ((hs_submatrix (ψ k) (Equiv.refl R) e).trans (hψ k))] at h1
    rw [← h1]; rfl

/-- Relabeling inputs, outputs and Kraus indices does not increase `E_F`. -/
theorem chanEF_relabel_le {A' B' : Type} [Fintype A'] [DecidableEq A'] [Fintype B']
    [DecidableEq B'] (M : Chan A' B') (N : Chan A B) (eA : A' ≃ A) (eB : B' ≃ B) (eκ : M.κ ≃ N.κ)
    (h : ∀ k, M.K k = (N.K (eκ k)).submatrix eB eA) : chanEF M ≤ chanEF N := by
  refine Real.sSup_le ?_ (chanEF_nonneg N)
  rintro r ⟨n, ρ, hρ, rfl⟩
  obtain ⟨X, hX, hX1⟩ := hρ.ensemble
  let ρ' := ∑ j, proj ((X j).submatrix id eA.symm)
  have hρ' : IsState ρ' := isState_sum (by
    rw [← hX1]
    exact Finset.sum_congr rfl fun k _ => hs_submatrix (X k) (Equiv.refl _) eA.symm)
  have e : M.ext ρ = (N.ext ρ').submatrix (Prod.map id eB) (Prod.map id eB) := by
    rw [hX, ext_sum_proj, ext_sum_proj]
    ext x y
    rw [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.sum_apply, Matrix.sum_apply, ← eκ.sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ r b, (X j * (M.K k)ᵀ) r b =
        ((X j).submatrix id eA.symm * (N.K (eκ k))ᵀ) r (eB b) := fun r b => by
      rw [h k, Matrix.mul_apply, Matrix.mul_apply, ← eA.sum_comp]
      simp
    simp only [proj, Matrix.of_apply, h1, Prod.map_fst, Prod.map_snd, id]
  rw [e]
  exact (EF_reindex_right_le eB _ (ext_isState N hρ')).trans (EF_le_chanEF N hρ')

theorem chanEF_pow_succ (N : Chan A B) (n : ℕ) :
    chanEF (N.pow (n + 1)) = chanEF (N.tensor (N.pow n)) := by
  let c : ∀ X : Type, (Fin (n + 1) → X) ≃ X × (Fin n → X) := fun X =>
    (Fin.consEquiv fun _ => X).symm
  have hc : ∀ (X : Type) (f : Fin (n + 1) → X), c X f = (f 0, fun i => f i.succ) := fun X f => rfl
  have hK : ∀ k : Fin (n + 1) → N.κ, (N.pow (n + 1)).K k =
      ((N.tensor (N.pow n)).K (c _ k)).submatrix (c B) (c A) := fun k => by
    ext y x
    simp only [Chan.pow, Chan.tensor, powMat, Matrix.of_apply, Matrix.submatrix_apply, hc,
      Matrix.kroneckerMap_apply]
    exact Fin.prod_univ_succ _
  refine le_antisymm (chanEF_relabel_le _ _ (c A) (c B) (c N.κ) hK)
    (chanEF_relabel_le _ _ (c A).symm (c B).symm (c N.κ).symm fun k => ?_)
  have := (hK ((c N.κ).symm k)).trans
    (congrArg (fun z => ((N.tensor (N.pow n)).K z).submatrix (c B) (c A))
      ((c N.κ).apply_symm_apply k))
  refine Eq.trans ?_ (congrArg (fun Z => Matrix.submatrix Z (c B).symm (c A).symm) this).symm
  ext y x
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply]

theorem chanEF_pow_zero (N : Chan A B) : chanEF (N.pow 0) = 0 := by
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (chanEF_nonneg _)
  rintro r ⟨n, ρ, hρ, rfl⟩
  refine (EF_le_log (ext_isState _ hρ)).trans ?_
  simp [log2]

/-- The (parallel) entanglement cost `E_C(N) = inf_n E_F(N^{⊗n})/n`, the regularized form of
Berta, Brandão, Christandl and Wehner. -/
noncomputable def entCost (N : Chan A B) : ℝ :=
  sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = chanEF (N.pow n) / n}

theorem entCost_of_additive {N : Chan A B} (h : ∀ n : ℕ, chanEF (N.pow n) = n * chanEF N) :
    entCost N = chanEF N := by
  have : {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = chanEF (N.pow n) / n} = {chanEF N} := by
    ext r
    constructor
    · rintro ⟨n, hn, rfl⟩
      have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [h]; exact mul_div_cancel_left₀ _ this
    · rintro rfl
      exact ⟨1, one_pos, by rw [h]; simp⟩
  rw [entCost, this, csInf_singleton]

end power

/-! ### Heralded channels -/

section her
variable {d : ℕ} {D₀ D₁ κ : Type} [Fintype D₀] [DecidableEq D₀] [Fintype D₁] [DecidableEq D₁]
  [Fintype κ]

/-- `K₀` has right singular basis `V` and squared singular values `g`. -/
structure SingVals (K₀ : Matrix D₀ (Fin d) ℂ) (V : Matrix (Fin d) (Fin d) ℂ) (g : Fin d → ℝ) :
    Prop where
  unitary : Vᴴ * V = 1
  gram : K₀ᴴ * K₀ = V * Matrix.diagonal (fun i => (g i : ℂ)) * Vᴴ
  pos : ∀ i, 0 < g i

variable {K₀ : Matrix D₀ (Fin d) ℂ} {V : Matrix (Fin d) (Fin d) ℂ} {g : Fin d → ℝ}
  {b : κ → D₁ → ℂ} {a : κ → Fin d → ℂ} {h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1}

/-- `diag(√g)`. -/
noncomputable def rt (g : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.diagonal fun i => ((Real.sqrt (g i) : ℝ) : ℂ)

theorem rt_gram {g : Fin d → ℝ} (hg : ∀ i, 0 ≤ g i) :
    rt g * (rt g)ᴴ = Matrix.diagonal fun i => (g i : ℂ) := by
  rw [rt, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  simp [← Complex.ofReal_mul, Real.mul_self_sqrt (hg i)]

theorem hs_rt {g : Fin d → ℝ} (hg : ∀ i, 0 ≤ g i) : hs (rt g) = ∑ i, g i := by
  have : (hs (rt g) : ℂ) = ((∑ i, g i : ℝ) : ℂ) := by
    rw [← trace_mul_conjTranspose, rt_gram hg, Matrix.trace_diagonal]; push_cast; rfl
  exact_mod_cast this

theorem coh_ent {R : Type} [Fintype R] [DecidableEq R] (hs' : SingVals K₀ V g)
    (X : Matrix R (Fin d) ℂ) : ent (X * K₀ᵀ) = ent ((X * V.map star) * rt g) := by
  refine ent_gram_eq ?_
  have h1 : K₀ᵀ * K₀ᵀᴴ = V.map star * Matrix.diagonal (fun i => (g i : ℂ)) * (V.map star)ᴴ := by
    have := congrArg Matrix.transpose hs'.gram
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.diagonal_transpose] at this
    have e1 : (K₀ᴴ)ᵀ = K₀ᵀᴴ := rfl
    have e2 : (Vᴴ)ᵀ = V.map star := rfl
    have e3 : Vᵀ = (V.map star)ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [e1, e2, e3] at this
    rw [this, Matrix.mul_assoc]
  calc X * K₀ᵀ * (X * K₀ᵀ)ᴴ = X * (K₀ᵀ * K₀ᵀᴴ) * Xᴴ := by
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    _ = X * (V.map star * (rt g * (rt g)ᴴ) * (V.map star)ᴴ) * Xᴴ := by
        rw [h1, rt_gram fun i => (hs'.pos i).le]
    _ = _ := by simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem conj_unitary (hV : Vᴴ * V = 1) : V.map star * (V.map star)ᴴ = 1 := by
  have h1 : V * Vᴴ = 1 := mul_eq_one_comm.1 hV
  have := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M.map star) h1
  ext i j
  have h2 := congrFun (congrFun this i) j
  simpa [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply, apply_ite] using h2

theorem hs_mul_conj {R : Type} [Fintype R] [DecidableEq R] (hV : Vᴴ * V = 1)
    (X : Matrix R (Fin d) ℂ) : hs (X * V.map star) = hs X := by
  have : (hs (X * V.map star) : ℂ) = hs X := by
    rw [← trace_mul_conjTranspose, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (V.map star), conj_unitary hV, Matrix.one_mul, trace_mul_conjTranspose]
  exact_mod_cast this

theorem coh_bound (hs' : SingVals K₀ V g) {E : ℝ} (hE : ∑ i, kw E (g i) = 1) (R : Type)
    [Fintype R] [DecidableEq R] (X : Matrix R (Fin d) ℂ) : ent (X * K₀ᵀ) ≤ E * hs X := by
  rw [coh_ent hs', ← hs_mul_conj hs'.unitary X]
  exact ent_diag_le hs'.pos hE _

/-- The input weights `p*_i = w* u*_i / g_i`. -/
noncomputable def optP (g : Fin d → ℝ) (E : ℝ) (i : Fin d) : ℝ :=
  (∑ j, kw E (g j) / g j)⁻¹ * (kw E (g i) / g i)

theorem optP_facts (hd : 0 < d) (hg : ∀ i, 0 < g i) (E : ℝ) :
    0 < ∑ j, kw E (g j) / g j ∧ (∀ i, 0 < optP g E i) ∧ ∑ i, optP g E i = 1 := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hS : 0 < ∑ j, kw E (g j) / g j :=
    Finset.sum_pos (fun i _ => div_pos (kw_pos _ _) (hg i)) Finset.univ_nonempty
  exact ⟨hS, fun i => mul_pos (inv_pos.2 hS) (div_pos (kw_pos _ _) (hg i)),
    by simp only [optP]; rw [← Finset.mul_sum, inv_mul_cancel₀ hS.ne']⟩

/-- The optimal pure input `∑ √p*_i |i⟩|v̄_i⟩`-coefficient matrix, in the right singular basis. -/
noncomputable def optX (V : Matrix (Fin d) (Fin d) ℂ) (g : Fin d → ℝ) (E : ℝ) :
    Matrix (Fin d) (Fin d) ℂ := rt (optP g E) * Vᵀ

theorem optX_attains (hd : 0 < d) (hs' : SingVals K₀ V g) {E : ℝ} (hE : ∑ i, kw E (g i) = 1) :
    hs (optX V g E) = 1 ∧ ent (optX V g E * K₀ᵀ) = E := by
  obtain ⟨hS, hp, hp1⟩ := optP_facts hd hs'.pos E
  have hv' : Vᵀ * V.map star = 1 := by
    have := congrArg Matrix.transpose hs'.unitary
    rwa [Matrix.transpose_mul, Matrix.transpose_one] at this
  have e1 : optX V g E * V.map star = rt (optP g E) := by
    rw [optX, Matrix.mul_assoc, hv', Matrix.mul_one]
  constructor
  · rw [← hs_mul_conj hs'.unitary, e1, hs_rt fun i => (hp i).le, hp1]
  · rw [coh_ent hs', e1]
    set w := (∑ j, kw E (g j) / g j)⁻¹
    have hw : 0 < w := inv_pos.2 hS
    have e2 : rt (optP g E) * rt g = rt fun i => w * kw E (g i) := by
      rw [rt, rt, Matrix.diagonal_mul_diagonal, rt]
      congr 1; funext i
      rw [← Complex.ofReal_mul, ← Real.sqrt_mul (hp i).le]
      congr 2
      have := (hs'.pos i).ne'
      have hw1 : (∑ x, kw E (g x) / g x) * w = 1 := mul_inv_cancel₀ hS.ne'
      simp only [optP]; field_simp
      linear_combination (-(kw E (g i))) * hw1
    rw [e2, rt, ent_diagonal fun i => (mul_pos hw (kw_pos _ _)).le, ← Finset.mul_sum, hE, mul_one]
    have h3 : ∀ i, negPLogP (w * kw E (g i) / w) = E * (kw E (g i) / g i) := fun i => by
      rw [mul_div_cancel_left₀ _ hw.ne', negPLogP_eq (kw_pos _ _).le, Real.negMulLog]
      have h4 : Real.log (kw E (g i)) = -(E * Real.log 2 / g i) := by rw [kw, Real.log_exp]
      rw [h4]
      have := (hs'.pos i).ne'; have := log_two_pos''.ne'
      field_simp
    simp only [h3, ← Finset.mul_sum]
    have h5 : w * ∑ i, kw E (g i) / g i = 1 := inv_mul_cancel₀ hS.ne'
    calc _ = E * (w * ∑ i, kw E (g i) / g i) := by ring
      _ = E := by rw [h5, mul_one]

/-- **Theorem 4, part 2.** `E_F` of a heralded channel is the Kraft--Shannon root. -/
theorem her_EF_eq (hd : 0 < d) (hs' : SingVals K₀ V g) {E : ℝ} (hE : ∑ i, kw E (g i) = 1) :
    chanEF (her K₀ b a h) = E := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨h1, h2⟩ := optX_attains hd hs' hE
  refine le_antisymm (her_upper fun n X => coh_bound hs' hE _ X) ?_
  have := her_lower (h := h) h1
  rwa [h2] at this

/-- **Theorem 4, part 1.** Strong additivity with an arbitrary channel. -/
theorem her_tensor (hd : 0 < d) (hs' : SingVals K₀ V g) {A' B' : Type} [Fintype A']
    [DecidableEq A'] [Nonempty A'] [Fintype B'] [DecidableEq B'] (M : Chan A' B') {E : ℝ}
    (hE : ∑ i, kw E (g i) = 1) :
    chanEF ((her K₀ b a h).tensor M) = chanEF (her K₀ b a h) + chanEF M := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨h1, h2⟩ := optX_attains hd hs' hE
  rw [her_EF_eq hd hs' hE]
  refine le_antisymm (tensor_upper (fun R _ _ X => coh_bound hs' hE R X) M) ?_
  have := tensor_lower (h := h) h1 M
  rwa [h2] at this

theorem her_pow (hd : 0 < d) (hs' : SingVals K₀ V g) {E : ℝ} (hE : ∑ i, kw E (g i) = 1) (n : ℕ) :
    chanEF ((her K₀ b a h).pow n) = n * chanEF (her K₀ b a h) := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  induction n with
  | zero => rw [chanEF_pow_zero]; simp
  | succ n ih => rw [chanEF_pow_succ, her_tensor hd hs' _ hE, ih]; push_cast; ring

/-- **Theorem 4, part 2.** The entanglement cost equals the Kraft--Shannon root. -/
theorem her_entCost (hd : 0 < d) (hs' : SingVals K₀ V g) {E : ℝ} (hE : ∑ i, kw E (g i) = 1) :
    entCost (her K₀ b a h) = E := by
  rw [entCost_of_additive (her_pow hd hs' hE), her_EF_eq hd hs' hE]

/-- The normalized maximally entangled input. -/
noncomputable def maxEnt (A : Type) [Fintype A] [DecidableEq A] : Matrix A A ℂ :=
  ((1 / Real.sqrt (Fintype.card A) : ℝ) : ℂ) • 1

theorem hs_maxEnt (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] : hs (maxEnt A) = 1 := by
  have hp : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have h1 : hs (1 : Matrix A A ℂ) = Fintype.card A := by
    simp [hs, Matrix.one_apply, apply_ite]
  rw [maxEnt, hs_smul, h1, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
    Real.sq_sqrt hp.le]
  field_simp

/-- **Theorem 4, part 3.** `E_F` of the Choi state. -/
theorem her_choi (hd : 0 < d) (hs' : SingVals K₀ V g) :
    EF ((her K₀ b a h).ext (proj (maxEnt (Fin d)))) = choiVal g := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hS, -, -, -⟩ := choi_facts hd hs'.pos
  rw [her_EF (hs_maxEnt _), coh_ent hs']
  have hg0 : ∀ i, 0 ≤ g i / d := fun i => (div_pos (hs'.pos i) hd').le
  have e : ent (maxEnt (Fin d) * V.map star * rt g) = ent (rt fun i => g i / d) := by
    have e1 : maxEnt (Fin d) * V.map star * rt g = V.map star * rt fun i => g i / d := by
      rw [maxEnt, Matrix.smul_mul, Matrix.one_mul]
      ext i j
      simp only [rt, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul, Fintype.card_fin]
      rw [Real.sqrt_div (hs'.pos j).le]; push_cast; ring
    rw [e1, ← ent_transpose, ← ent_transpose (rt _)]
    refine ent_gram_eq ?_
    have hv' : (V.map star)ᵀ * (V.map star)ᵀᴴ = 1 := by
      have e2 : (V.map star)ᵀ = Vᴴ := rfl
      rw [e2, Matrix.conjTranspose_conjTranspose, hs'.unitary]
    rw [Matrix.transpose_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (V.map star)ᵀ, hv', Matrix.one_mul]
  rw [e, rt, ent_diagonal hg0, choiVal, ← Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [zw]; field_simp

end her

end InfoTheory.PaperProofs.QubitLocc
