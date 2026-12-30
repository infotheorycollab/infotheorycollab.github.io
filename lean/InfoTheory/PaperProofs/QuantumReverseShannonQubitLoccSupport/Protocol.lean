import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Monotone
import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Criterion

/-!
# The one-way simulator, from every sufficiently entangled pure resource
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

/-! ### One-way protocols indexed by arbitrary finite types -/

section oneway
variable {A D A₀ B₀ : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀]
  {ι κ : Type} [Fintype ι] [Fintype κ]

/-- One measurement by Alice followed by one operation by Bob. -/
noncomputable def oneWay (K : ι → Matrix Unit (A × A₀) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (L : ι → κ → Matrix D B₀ ℂ) (hL : ∀ i, ∑ j, (L i j)ᴴ * L i j = 1) :
    Locc Unit D (A × A₀) B₀ :=
  .alice (Fintype.card ι) (fun _ => Unit) (fun k => K ((Fintype.equivFin ι).symm k))
    (by rw [← hK]; exact (Fintype.equivFin ι).symm.sum_comp fun i => (K i)ᴴ * K i)
    fun k => .bob (Fintype.card κ) (fun _ => D)
      (fun j => L ((Fintype.equivFin ι).symm k) ((Fintype.equivFin κ).symm j))
      (by rw [← hL ((Fintype.equivFin ι).symm k)]
          exact (Fintype.equivFin κ).symm.sum_comp fun j =>
            (L ((Fintype.equivFin ι).symm k) j)ᴴ * L ((Fintype.equivFin ι).symm k) j)
      fun _ => .done

theorem oneWay_isOneWay (K : ι → Matrix Unit (A × A₀) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (L : ι → κ → Matrix D B₀ ℂ) (hL : ∀ i, ∑ j, (L i j)ᴴ * L i j = 1) :
    (oneWay K hK L hL).OneWay :=
  ⟨_, _, _, _, fun k j => L ((Fintype.equivFin ι).symm k) ((Fintype.equivFin κ).symm j), _, rfl⟩

theorem sum_oneWay {β : Type} [AddCommMonoid β] (K : ι → Matrix Unit (A × A₀) ℂ)
    (hK : ∑ i, (K i)ᴴ * K i = 1) (L : ι → κ → Matrix D B₀ ℂ)
    (hL : ∀ i, ∑ j, (L i j)ᴴ * L i j = 1) (Φ : Matrix A₀ B₀ ℂ) (f : Matrix D A ℂ → β) :
    ∑ l, f ((oneWay K hK L hL).eff Φ l) =
      ∑ i, ∑ j, f (Matrix.of fun d a => ∑ a', ∑ b', K i () (a, a') * Φ a' b' * L i j d b') := by
  unfold oneWay
  rw [Locc.sum_leaf_alice]
  rw [← (Fintype.equivFin ι).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Locc.sum_leaf_bob]
  rw [← (Fintype.equivFin κ).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Locc.sum_leaf_done]
  congr 1
  ext d a
  simp only [Locc.eff, Locc.opA, Locc.opB, Matrix.of_apply, Matrix.one_mul]

end oneway

/-! ### A probability vector bounded by `1 - t` is a mixture of vectors `(1-t) e_i + t e_j` -/

theorem coupling {A₀ : Type} [Fintype A₀] [DecidableEq A₀] {lam : A₀ → ℝ} {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (h0 : ∀ i, 0 ≤ lam i) (h1 : ∑ i, lam i = 1)
    (hle : ∀ i, lam i ≤ 1 - t) :
    ∃ q : A₀ → A₀ → ℝ, (∀ i j, 0 ≤ q i j) ∧ (∀ i, t * q i i = 0) ∧ ∑ i, ∑ j, q i j = 1 ∧
      ∀ i, (1 - t) * ∑ j, q i j + t * ∑ j, q j i = lam i := by
  rcases ht0.eq_or_lt with rfl | ht0'
  · refine ⟨fun i j => if i = j then lam i else 0, ?_, by simp, by simpa using h1, by simp⟩
    intro i j; dsimp only; split
    · exact h0 i
    · exact le_rfl
  let I := A₀ × A₀
  let v : I → A₀ → ℝ := fun p i =>
    (1 - t) * (if p.1 = i then 1 else 0) + t * (if p.2 = i then 1 else 0)
  let Λ : (I → ℝ) →ₗ[ℝ] (A₀ → ℝ) :=
    { toFun := fun q i => ∑ p, q p * v p i
      map_add' := fun q r => by funext i; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by funext i; simp [Finset.mul_sum, mul_assoc] }
  have hΛ : Continuous Λ := LinearMap.continuous_of_finiteDimensional Λ
  let F : Set (I → ℝ) := stdSimplex ℝ I ∩ {q | ∀ i, q (i, i) = 0}
  have hFc : IsClosed {q : I → ℝ | ∀ i, q (i, i) = 0} := by
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_apply _) continuous_const
  have hFv : Convex ℝ {q : I → ℝ | ∀ i, q (i, i) = 0} := by
    intro x hx y hy a b _ _ _ i
    simp only [Set.mem_setOf_eq] at hx hy
    simp [hx i, hy i]
  have hK : IsCompact (Λ '' F) := ((isCompact_stdSimplex ℝ I).inter_right hFc).image hΛ
  have hKc : Convex ℝ (Λ '' F) := ((convex_stdSimplex ℝ I).inter hFv).linear_image Λ
  have hmem : lam ∈ Λ '' F := by
    by_contra hnot
    obtain ⟨f, u, hfu, hu⟩ := geometric_hahn_banach_point_closed hKc hK.isClosed hnot
    let y : A₀ → ℝ := fun i => f (Pi.single i 1)
    have hf : ∀ z : A₀ → ℝ, f z = ∑ i, z i * y i := fun z => by
      conv_lhs => rw [pi_eq_sum_univ' z]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
    have hne : (Finset.univ : Finset A₀).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h] at h1; simp at h1
    obtain ⟨i₁, -, hi₁⟩ := Finset.exists_min_image Finset.univ y hne
    have hne2 : (Finset.univ.erase i₁).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i₁)
      rw [h, h1] at this
      have := hle i₁
      simp at *; linarith
    obtain ⟨i₂, hi₂, hmin⟩ := Finset.exists_min_image (Finset.univ.erase i₁) y hne2
    have h12 : i₁ ≠ i₂ := fun h => by simp [h] at hi₂
    let p : I := (i₁, i₂)
    have hv : f (Λ (Pi.single p 1)) = (1 - t) * y i₁ + t * y i₂ := by
      rw [hf]
      have : ∀ i, Λ (Pi.single p 1) i = v p i := fun i => by
        change ∑ p', (Pi.single p (1 : ℝ) : I → ℝ) p' * v p' i = _
        simp [Pi.single_apply]
      simp only [this, v, p, add_mul, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have h2 := hu _ ⟨_, ⟨single_mem_stdSimplex ℝ p, fun i => by
      have : (i, i) ≠ p := fun h => h12 ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
      exact Pi.single_eq_of_ne this 1⟩, rfl⟩
    rw [hv] at h2
    have h3 : lam i₁ * y i₁ + (1 - lam i₁) * y i₂ ≤ f lam := by
      rw [hf, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁)]
      have h4 := Finset.add_sum_erase Finset.univ lam (Finset.mem_univ i₁)
      rw [h1] at h4
      have h5 : 1 - lam i₁ = ∑ x ∈ Finset.univ.erase i₁, lam x := by linarith
      rw [h5, Finset.sum_mul]
      exact add_le_add le_rfl
        (Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hmin x hx) (h0 x))
    have h6 := hi₁ i₂ (Finset.mem_univ _)
    have h7 := hle i₁
    nlinarith [mul_nonneg (sub_nonneg.2 h7) (sub_nonneg.2 h6)]
  obtain ⟨q, ⟨⟨hq0, hq1⟩, hqd⟩, hq⟩ := hmem
  refine ⟨fun i j => q (i, j), fun i j => hq0 _, fun i => by
    change t * q (i, i) = 0; rw [hqd i, mul_zero],
    by rw [← hq1, Fintype.sum_prod_type], fun i => ?_⟩
  have h2 : ∑ p, q p * v p i = lam i := congrFun hq i
  rw [← h2]
  simp only [v, Fintype.sum_prod_type, mul_add, Finset.sum_add_distrib, mul_ite, mul_one,
    mul_zero, Finset.mul_sum]
  congr 1
  · symm
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · symm
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-! ### Bob's correction -/

theorem bob_complete {D B₀ : Type} [Fintype D] [DecidableEq D] [Fintype B₀] [DecidableEq B₀]
    (d₀ : D) {Q : Matrix D (Fin 2) ℂ} {W : Matrix B₀ (Fin 2) ℂ} (hQ : Qᴴ * Q = 1)
    (hW : W * Wᴴ * W = W) : ∃ rest : B₀ → Matrix D B₀ ℂ,
      (Q * Wᴴ)ᴴ * (Q * Wᴴ) + ∑ x, (rest x)ᴴ * rest x = 1 := by
  let C : Matrix B₀ B₀ ℂ := 1 - W * Wᴴ
  have hP : (Q * Wᴴ)ᴴ * (Q * Wᴴ) = W * Wᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul]
  have hC : Cᴴ * C = 1 - W * Wᴴ := by
    have h1 : Cᴴ = C := by simp [C, Matrix.conjTranspose_mul]
    have h2 : W * Wᴴ * (W * Wᴴ) = W * Wᴴ := by rw [← Matrix.mul_assoc, hW]
    rw [h1]; simp only [C]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, h2]; simp
  refine ⟨fun x => Matrix.of fun d b => if d = d₀ then C x b else 0, ?_⟩
  have : ∑ x, (Matrix.of fun d b => if d = d₀ then C x b else 0 : Matrix D B₀ ℂ)ᴴ *
      (Matrix.of fun d b => if d = d₀ then C x b else 0) = Cᴴ * C := by
    ext i j
    simp [Matrix.sum_apply, Matrix.mul_apply, apply_ite]
  rw [this, hP, hC]; abel

/-- A one-way protocol whose designated branches already reproduce `N` simulates `N`: all other
branches have zero amplitude because the total weight is preserved. -/
theorem simulates_of_good {A D A₀ B₀ G Z : Type} [Fintype A] [DecidableEq A] [Fintype D]
    [DecidableEq D] [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀]
    [Fintype G] [Fintype Z] (N : Chan A D)
    (K : G ⊕ Z → Matrix Unit (A × A₀) ℂ) (hK : ∑ i, (K i)ᴴ * K i = 1)
    (L : G ⊕ Z → Option B₀ → Matrix D B₀ ℂ) (hL : ∀ i, ∑ j, (L i j)ᴴ * L i j = 1)
    (Φ : Matrix A₀ B₀ ℂ) (hΦ : hs Φ = 1) (F : G → Matrix D A ℂ)
    (hF : ∀ g d a, ∑ a', ∑ b', K (.inl g) () (a, a') * Φ a' b' * L (.inl g) none d b' = F g d a)
    (hfam : SameFam N.K F) : Simulates (oneWay K hK L hL) (proj Φ) N := by
  rw [Locc.simulates_iff]
  let E : G ⊕ Z → Option B₀ → Matrix D A ℂ := fun i j =>
    Matrix.of fun d a => ∑ a', ∑ b', K i () (a, a') * Φ a' b' * L i j d b'
  have hE : ∀ g, E (.inl g) none = F g := fun g => by ext d a; exact hF g d a
  have h1 := Locc.sum_hs_eff (oneWay K hK L hL) Φ (1 : Matrix A A ℂ)
  rw [sum_oneWay K hK L hL Φ (fun M => hs ((1 : Matrix A A ℂ) * Mᵀ)), hΦ, mul_one] at h1
  change ∑ i, ∑ j, hs ((1 : Matrix A A ℂ) * (E i j)ᵀ) = _ at h1
  have h2 := sum_hs_kraus (hfam.complete N.tp) (1 : Matrix A A ℂ)
  simp only [Matrix.one_mul] at h1 h2
  rw [Fintype.sum_sum_type] at h1
  simp only [Fintype.sum_option, hE] at h1
  rw [Finset.sum_add_distrib, h2] at h1
  have n1 : 0 ≤ ∑ g, ∑ x, hs (E (.inl g) (some x))ᵀ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hs_nonneg _
  have n2 : 0 ≤ ∑ z, (hs (E (.inr z) none)ᵀ + ∑ x, hs (E (.inr z) (some x))ᵀ) :=
    Finset.sum_nonneg fun _ _ => add_nonneg (hs_nonneg _) (Finset.sum_nonneg fun _ _ => hs_nonneg _)
  have z1 : ∑ g, ∑ x, hs (E (.inl g) (some x))ᵀ = 0 := by linarith
  have z2 : ∑ z, (hs (E (.inr z) none)ᵀ + ∑ x, hs (E (.inr z) (some x))ᵀ) = 0 := by linarith
  have p0 : ∀ M : Matrix D A ℂ, hs Mᵀ = 0 → proj Mᵀ = 0 := fun M h => by
    rw [hs_eq_zero h]; ext p q; simp [proj]
  unfold SameFam at *
  rw [sum_oneWay K hK L hL Φ (fun M => proj Mᵀ)]
  change _ = ∑ i, ∑ j, proj (E i j)ᵀ
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_option, hE]
  rw [Finset.sum_add_distrib, hfam]
  have e1 : ∑ g, ∑ x, proj (E (.inl g) (some x))ᵀ = 0 := by
    refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun x _ => p0 _ ?_
    have := (Finset.sum_eq_zero_iff_of_nonneg fun g _ =>
      Finset.sum_nonneg fun x _ => hs_nonneg (E (.inl g) (some x))ᵀ).1 z1 g (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun x _ => hs_nonneg _).1 this x (Finset.mem_univ _)
  have e2 : ∑ z, (proj (E (.inr z) none)ᵀ + ∑ x, proj (E (.inr z) (some x))ᵀ) = 0 := by
    refine Finset.sum_eq_zero fun z _ => ?_
    have h := (Finset.sum_eq_zero_iff_of_nonneg fun z _ => add_nonneg
      (hs_nonneg (E (.inr z) none)ᵀ) (Finset.sum_nonneg fun x _ =>
        hs_nonneg (E (.inr z) (some x))ᵀ)).1 z2 z (Finset.mem_univ _)
    have hx0 : 0 ≤ ∑ x, hs (E (.inr z) (some x))ᵀ := Finset.sum_nonneg fun _ _ => hs_nonneg _
    have hn0 := hs_nonneg (E (.inr z) none)ᵀ
    rw [p0 _ (by linarith), zero_add]
    exact Finset.sum_eq_zero fun x _ => p0 _
      ((Finset.sum_eq_zero_iff_of_nonneg fun x _ => hs_nonneg _).1
        (show ∑ x, hs (E (.inr z) (some x))ᵀ = 0 by linarith) x (Finset.mem_univ _))
  rw [e1, e2, add_zero, add_zero]

/-! ### The simulator -/

variable {D : Type} [Fintype D] [DecidableEq D]

/-- **Achievability.** Every pure resource whose largest squared Schmidt coefficient is at most
`1 - s`, where `s I ∈ C(N)` and `s ≤ 1/2`, simulates `N` exactly by a one-way protocol. -/
theorem exists_simulator (N : Chan (Fin 2) D) {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s ≤ 1 / 2)
    (hmem : ((s : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ effSet N)
    {A₀ B₀ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀]
    (Φ : Matrix A₀ B₀ ℂ) (hΦ : hs Φ = 1) (hlam : lamMax Φ ≤ 1 - s) :
    ∃ P : Locc Unit D (Fin 2 × A₀) B₀, P.OneWay ∧ Simulates P (proj Φ) N := by
  obtain ⟨ι, _, w, hw, hfam, hY⟩ := hmem
  have hY0 : ∑ i, out (w i).2.2.1 = ((1 - s : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have := effSet_complete hw hfam
    rw [← hY] at this
    rw [eq_sub_of_add_eq this]; push_cast; rw [sub_smul, one_smul]
  -- spectral data of the resource
  have hH : (Φ * Φᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self Φ
  obtain ⟨E, hEE, hEE', hYY, hYrow, hEcol⟩ := exists_spectral Φ hH
  let Y : Matrix A₀ B₀ ℂ := Eᴴ * Φ
  obtain ⟨lam, hlam'⟩ : ∃ lam, lam = hH.eigenvalues := ⟨_, rfl⟩
  rw [← hlam'] at hYY hYrow
  change Y * Yᴴ = _ at hYY
  change ∀ i, hv (Y i) = lam i at hYrow
  have hlam0 : ∀ i, 0 ≤ lam i := fun i => by rw [← hYrow]; exact hv_nonneg _
  have hlam1 : ∑ i, lam i = 1 := by
    have h1 : hs Y = hs Φ := by
      have h2 : (hs Y : ℂ) = hs Φ := by
        rw [← trace_conjTranspose_mul]
        simp only [Y]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc E, hEE', Matrix.one_mul, trace_conjTranspose_mul]
      exact_mod_cast h2
    rw [← hΦ, ← h1, hs_eq_sum_row]
    exact Finset.sum_congr rfl fun i _ => (hYrow i).symm
  have hlamle : ∀ i, lam i ≤ 1 - s := fun i => by
    have h1 := hv_vecMul_le Φ (fun x => E x i)
    have h2 : star (fun x => E x i) ᵥ* Φ = Y i := by
      funext b; simp [Y, Matrix.vecMul, dotProduct, Matrix.mul_apply]
    rw [h2, hYrow, hEcol, mul_one] at h1
    exact h1.trans hlam
  obtain ⟨q, hq0, hqd, hq1, hqm⟩ := coupling hs0 hs2 hlam0 hlam1 hlamle
  -- normalized rows
  let ν : A₀ → ℝ := fun i => 1 / Real.sqrt (lam i)
  have hν : ∀ i, ν i * ν i * lam i = if lam i = 0 then 0 else 1 := fun i => by
    split
    · next h => rw [h, mul_zero]
    · next h =>
      have hp : 0 < lam i := lt_of_le_of_ne (hlam0 i) (Ne.symm h)
      have : ν i * ν i = 1 / lam i := by
        simp only [ν]; rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (hlam0 i)]
      rw [this]; field_simp
  let V : A₀ → B₀ → ℂ := fun i b => (ν i : ℂ) * Y i b
  have hVV : ∀ i j, ∑ b, star (V i b) * V j b = if i = j ∧ lam i ≠ 0 then 1 else 0 := by
    intro i j
    have h1 : ∑ b, star (V i b) * V j b = (ν i : ℂ) * ν j * (Y * Yᴴ) j i := by
      simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul', RCLike.star_def,
        Complex.conj_ofReal, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, hYY]
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq]
      have := hν i
      by_cases h : lam i = 0
      · simp [h]
      · simp only [h, if_false] at this
        simp only [h, ne_eq, not_false_eq_true, and_self, if_true]
        exact_mod_cast this
    · rw [Matrix.diagonal_apply_ne _ (Ne.symm hij)]
      simp [hij]
  let sg : Fin 2 → ℂ := fun σ => if σ = 0 then 1 else -1
  have hsg : ∀ σ, star (sg σ) * sg σ = 1 := fun σ => by simp only [sg]; split <;> simp
  have hsg' : ∀ σ, sg σ * sg σ = 1 := fun σ => by simp only [sg]; split <;> simp
  have hsgs : ∀ σ, star (sg σ) = sg σ := fun σ => by simp only [sg]; split <;> simp
  have hsgsum : ∑ σ, sg σ = 0 := by simp [sg, Fin.sum_univ_two]
  let W : A₀ → A₀ → Matrix B₀ (Fin 2) ℂ := fun i j => Matrix.of fun b k =>
    if k = 0 then V i b else if i = j then 0 else V j b
  let ε0 : A₀ → ℂ := fun i => if lam i ≠ 0 then 1 else 0
  let ε1 : A₀ → A₀ → ℂ := fun i j => if i = j then 0 else if lam j ≠ 0 then 1 else 0
  have hWW : ∀ i j, (W i j)ᴴ * W i j = Matrix.diagonal ![ε0 i, ε1 i j] := by
    intro i j
    ext k l
    fin_cases k <;> fin_cases l
    · have := hVV i i
      simpa [Matrix.mul_apply, W, ε0] using this
    · by_cases hij : i = j
      · simp [Matrix.mul_apply, W, hij]
      · have := hVV i j
        simpa [Matrix.mul_apply, W, hij] using this
    · by_cases hij : i = j
      · simp [Matrix.mul_apply, W, hij]
      · have := hVV j i
        simpa [Matrix.mul_apply, W, hij, Ne.symm hij, eq_comm] using this
    · by_cases hij : i = j
      · simp [Matrix.mul_apply, W, hij, ε1]
      · have := hVV j j
        simpa [Matrix.mul_apply, W, hij, ε1] using this
  have hV0 : ∀ i, lam i = 0 → ∀ b, V i b = 0 := fun i h b => by
    simp [V, ν, h]
  have hWp : ∀ i j, W i j * (W i j)ᴴ * W i j = W i j := by
    intro i j
    rw [Matrix.mul_assoc, hWW]
    ext b k
    rw [Matrix.mul_diagonal]
    fin_cases k
    · by_cases h : lam i = 0
      · simp [W, ε0, h, hV0 i h]
      · simp [W, ε0, h]
    · by_cases hij : i = j
      · simp [W, ε1, hij]
      · by_cases h : lam j = 0
        · simp [W, ε1, hij, h, hV0 j h]
        · simp [W, ε1, hij, h]
  let Q : ι → Fin 2 → Matrix D (Fin 2) ℂ := fun k σ => Matrix.of fun d l =>
    if l = 0 then (w k).1 d else sg σ * (w k).2.1 d
  have hQ : ∀ k σ, (Q k σ)ᴴ * Q k σ = 1 := by
    intro k σ
    obtain ⟨h0, h1, h01⟩ := hw k
    have h10 : star (w k).2.1 ⬝ᵥ (w k).1 = 0 := ortho_symm h01
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Q, dotProduct] using h0
    · have : ∑ d, star ((w k).1 d) * (sg σ * (w k).2.1 d) = sg σ * (star (w k).1 ⬝ᵥ (w k).2.1) := by
        simp only [dotProduct, Finset.mul_sum, Pi.star_apply]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h01, mul_zero] at this
      simpa [Matrix.mul_apply, Q] using this
    · have : ∑ d, star (sg σ * (w k).2.1 d) * (w k).1 d =
          star (sg σ) * (star (w k).2.1 ⬝ᵥ (w k).1) := by
        simp only [dotProduct, Finset.mul_sum, Pi.star_apply, star_mul']
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h10, mul_zero] at this
      simpa [Matrix.mul_apply, Q] using this
    · have : ∑ d, star (sg σ * (w k).2.1 d) * (sg σ * (w k).2.1 d) =
          star (sg σ) * sg σ * (star (w k).2.1 ⬝ᵥ (w k).2.1) := by
        simp only [dotProduct, Finset.mul_sum, Pi.star_apply, star_mul']
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [h1, hsg, mul_one] at this
      simpa [Matrix.mul_apply, Q] using this
  obtain ⟨d₀⟩ : Nonempty D := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := N.tp
    have h2 := congrFun (congrFun this 0) 0
    simp [Matrix.sum_apply, Matrix.mul_apply] at h2
  choose rest hrest using fun (i j : A₀) (k : ι) (σ : Fin 2) =>
    bob_complete d₀ (hQ k σ) (hWp i j)
  -- Alice's measurement
  let al : A₀ × A₀ × ι × Fin 2 → Fin 2 × A₀ → ℂ := fun z p =>
    star ((w z.2.2.1).2.2.1 p.1) * ((ν z.1 : ℂ) * star (E p.2 z.1))
  let be : A₀ × A₀ × ι × Fin 2 → Fin 2 × A₀ → ℂ := fun z p =>
    star ((w z.2.2.1).2.2.2 p.1) * ((ν z.2.1 : ℂ) * star (E p.2 z.2.1))
  let K : (A₀ × A₀ × ι × Fin 2) ⊕ (Fin 2 × A₀) → Matrix Unit (Fin 2 × A₀) ℂ := Sum.elim
    (fun z => Matrix.of fun _ p => ((Real.sqrt (q z.1 z.2.1 / 2) : ℝ) : ℂ) *
      (al z p + sg z.2.2.2 * be z p))
    (fun z => Matrix.of fun _ p => if lam z.2 = 0 ∧ p.1 = z.1 then star (E p.2 z.2) else 0)
  have hsq : ∀ i j, (((Real.sqrt (q i j / 2) : ℝ) : ℂ)) * ((Real.sqrt (q i j / 2) : ℝ) : ℂ) =
      (q i j : ℂ) / 2 := fun i j => by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by have := hq0 i j; linarith)]; push_cast; rfl
  have hKc : ∑ z, (K z)ᴴ * K z = 1 := by
    ext p r
    let e : A₀ → ℂ := fun i => E p.2 i * star (E r.2 i)
    let δ : ℂ := if p.1 = r.1 then 1 else 0
    have hou0 : ∑ k, (w k).2.2.1 p.1 * star ((w k).2.2.1 r.1) = ((1 - s : ℝ) : ℂ) * δ := by
      have := congrFun (congrFun hY0 p.1) r.1
      simpa [Matrix.sum_apply, out, Matrix.one_apply, δ] using this
    have hou1 : ∑ k, (w k).2.2.2 p.1 * star ((w k).2.2.2 r.1) = (s : ℂ) * δ := by
      have := congrFun (congrFun hY p.1) r.1
      simpa [Matrix.sum_apply, out, Matrix.one_apply, δ] using this.symm
    have hin : ∑ z : A₀ × A₀ × ι × Fin 2, star (K (.inl z) () p) * K (.inl z) () r =
        δ * ∑ i, (if lam i = 0 then 0 else e i) := by
      have h1 : ∀ i j k, ∑ σ : Fin 2, star (K (.inl (i, j, k, σ)) () p) * K (.inl (i, j, k, σ)) () r =
          (q i j : ℂ) * (((w k).2.2.1 p.1 * star ((w k).2.2.1 r.1)) * ((ν i : ℂ) * ν i * e i) +
            ((w k).2.2.2 p.1 * star ((w k).2.2.2 r.1)) * ((ν j : ℂ) * ν j * e j)) := by
        intro i j k
        simp only [K, Sum.elim_inl, Matrix.of_apply, Fin.sum_univ_two, al, be, sg, e, star_mul',
          star_add, star_star, RCLike.star_def, Complex.conj_ofReal, Complex.conj_conj, map_one,
          map_neg, if_true, one_ne_zero, if_false, one_mul]
        linear_combination 2 * (((w k).2.2.1 p.1 * (starRingEnd ℂ) ((w k).2.2.1 r.1)) *
          ((ν i : ℂ) * ν i * (E p.2 i * (starRingEnd ℂ) (E r.2 i))) +
            ((w k).2.2.2 p.1 * (starRingEnd ℂ) ((w k).2.2.2 r.1)) *
            ((ν j : ℂ) * ν j * (E p.2 j * (starRingEnd ℂ) (E r.2 j)))) * hsq i j
      simp only [Fintype.sum_prod_type]
      have h2 : ∀ i j, ∑ k, ∑ σ : Fin 2,
          star (K (.inl (i, j, k, σ)) () p) * K (.inl (i, j, k, σ)) () r =
          (q i j : ℂ) * (((1 - s : ℝ) : ℂ) * δ * ((ν i : ℂ) * ν i * e i) +
            (s : ℂ) * δ * ((ν j : ℂ) * ν j * e j)) := by
        intro i j
        simp only [h1]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hou0,
          hou1]
      simp only [h2]
      have h3 : ∑ i, ∑ j, (q i j : ℂ) * (((1 - s : ℝ) : ℂ) * δ * ((ν i : ℂ) * ν i * e i) +
            (s : ℂ) * δ * ((ν j : ℂ) * ν j * e j)) =
          ∑ i, δ * (((ν i * ν i * ((1 - s) * ∑ j, q i j + s * ∑ j, q j i) : ℝ) : ℂ) * e i) := by
        have a1 : ∑ i, ∑ j, (q i j : ℂ) * ((s : ℂ) * δ * ((ν j : ℂ) * ν j * e j)) =
            ∑ i, ∑ j, (q j i : ℂ) * ((s : ℂ) * δ * ((ν i : ℂ) * ν i * e i)) := Finset.sum_comm
        simp only [mul_add, Finset.sum_add_distrib]
        rw [a1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        push_cast; ring
      rw [h3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hqm i, hν i]
      split <;> simp
    have hout : ∑ z : Fin 2 × A₀, star (K (.inr z) () p) * K (.inr z) () r =
        δ * ∑ i, (if lam i = 0 then e i else 0) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [K, Sum.elim_inr, Matrix.of_apply, δ, e]
      by_cases h : lam i = 0
      · by_cases hpr : p.1 = r.1
        · simp [h, hpr, apply_ite]
        · have : ∀ c : Fin 2, ¬ (p.1 = c ∧ r.1 = c) := fun c hc => hpr (hc.1.trans hc.2.symm)
          simp only [h, true_and, hpr, if_false, zero_mul]
          refine Finset.sum_eq_zero fun c _ => ?_
          by_cases hpc : p.1 = c
          · have : r.1 ≠ c := fun hc => hpr (hpc.trans hc.symm)
            simp [this]
          · simp [hpc]
      · simp [h]
    have hEe : ∑ i, e i = if p.2 = r.2 then 1 else 0 := by
      have := congrFun (congrFun hEE' p.2) r.2
      simpa [Matrix.mul_apply, Matrix.one_apply, e] using this
    have hL : (∑ z, (K z)ᴴ * K z) p r = ∑ z, star (K z () p) * K z () r := by
      simp [Matrix.sum_apply, Matrix.mul_apply]
    rw [hL, Fintype.sum_sum_type, hin, hout, ← mul_add, ← Finset.sum_add_distrib]
    have : ∀ i, ((if lam i = 0 then 0 else e i) + if lam i = 0 then e i else 0) = e i :=
      fun i => by split <;> simp
    simp only [this, hEe, δ, Matrix.one_apply, Prod.ext_iff]
    by_cases h1 : p.1 = r.1 <;> by_cases h2 : p.2 = r.2 <;> simp [h1, h2]
  obtain ⟨k₀⟩ : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have := congrFun (congrFun hY0 0) 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Matrix.zero_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    have h2 : (1 : ℝ) - s = 0 := by exact_mod_cast this.symm
    linarith
  obtain ⟨rest', hrest'⟩ := bob_complete (B₀ := B₀) d₀ (hQ k₀ 0) (W := 0) (by simp)
  let L : (A₀ × A₀ × ι × Fin 2) ⊕ (Fin 2 × A₀) → Option B₀ → Matrix D B₀ ℂ := Sum.elim
    (fun z o => o.elim (Q z.2.2.1 z.2.2.2 * (W z.1 z.2.1)ᴴ) (rest z.1 z.2.1 z.2.2.1 z.2.2.2))
    (fun _ o => o.elim (Q k₀ 0 * (0 : Matrix B₀ (Fin 2) ℂ)ᴴ) rest')
  have hLc : ∀ z, ∑ j, (L z j)ᴴ * L z j = 1 := by
    rintro (z | z)
    · rw [Fintype.sum_option]; exact hrest _ _ _ _
    · rw [Fintype.sum_option]; exact hrest'
  let F : A₀ × A₀ × ι × Fin 2 → Matrix D (Fin 2) ℂ := fun z =>
    ((Real.sqrt (q z.1 z.2.1 / 2) : ℝ) : ℂ) • op (w z.2.2.1)
  have ha1 : s = 0 → ∀ k a, (w k).2.2.2 a = 0 := fun h k a => by
    have := congrFun (congrFun hY a) a
    rw [h] at this
    simp only [Complex.ofReal_zero, zero_smul, Matrix.zero_apply, Matrix.sum_apply, out,
      Matrix.of_apply, RCLike.star_def, Complex.mul_conj'] at this
    have h2 : ∑ k, ‖(w k).2.2.2 a‖ ^ 2 = 0 := by exact_mod_cast this.symm
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖(w k).2.2.2 a‖).1 h2 k
      (Finset.mem_univ _)
    simpa using this
  have hFgood : ∀ z d a, ∑ x, ∑ b, K (.inl z) () (a, x) * Φ x b * L (.inl z) none d b = F z d a := by
    rintro ⟨i, j, k, σ⟩ d a
    by_cases hqz : q i j = 0
    · simp [K, F, hqz]
    have hqp : 0 < q i j := lt_of_le_of_ne (hq0 i j) (Ne.symm hqz)
    have hli : lam i ≠ 0 := by
      have h1 : q i j ≤ ∑ j, q i j :=
        Finset.single_le_sum (f := fun j => q i j) (fun j _ => hq0 i j) (Finset.mem_univ j)
      have h2 : 0 ≤ ∑ j, q j i := Finset.sum_nonneg fun j _ => hq0 j i
      have h3 := hqm i
      intro h0; rw [h0] at h3
      nlinarith [mul_nonneg hs0 h2]
    have hjs : i = j ∨ lam j = 0 → s = 0 := by
      rintro (h | h)
      · subst h
        exact (mul_eq_zero.1 (hqd i)).resolve_right hqz
      · have h1 : q i j ≤ ∑ i, q i j :=
          Finset.single_le_sum (f := fun i => q i j) (fun i _ => hq0 i j) (Finset.mem_univ i)
        have h2 : 0 ≤ ∑ i, q j i := Finset.sum_nonneg fun i _ => hq0 j i
        have h3 := hqm j
        rw [h] at h3
        have h4 : 0 ≤ (1 - s) * ∑ i, q j i := mul_nonneg (by linarith) h2
        have h5 : s * q i j ≤ 0 := by nlinarith
        exact le_antisymm (by by_contra hc; push Not at hc; nlinarith [mul_pos hc hqp]) hs0
    have hsum : ∀ (i : A₀) (b : B₀), ∑ x, (ν i : ℂ) * star (E x i) * Φ x b = V i b := by
      intro i b
      simp only [V, Y, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, mul_assoc]
    let g : B₀ → ℂ := fun b => W i j b 1
    have hL0 : ∀ b, L (.inl (i, j, k, σ)) none d b =
        (w k).1 d * star (V i b) + sg σ * (w k).2.1 d * star (g b) := fun b => by
      simp [L, Matrix.mul_apply, Fin.sum_univ_two, Q, W, g]
    have hpre : ∀ b, ∑ x, K (.inl (i, j, k, σ)) () (a, x) * Φ x b =
        ((Real.sqrt (q i j / 2) : ℝ) : ℂ) * (star ((w k).2.2.1 a) * V i b +
          sg σ * star ((w k).2.2.2 a) * V j b) := fun b => by
      rw [← hsum i b, ← hsum j b]
      simp only [K, Sum.elim_inl, Matrix.of_apply, al, be, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hgi : ∑ b, star (g b) * V i b = 0 := by
      by_cases hij : i = j
      · simp [g, W, hij]
      · have := hVV j i
        simpa [g, W, hij, Ne.symm hij] using this
    have hgj : (∑ b, star (g b) * V j b) * star ((w k).2.2.2 a) = star ((w k).2.2.2 a) := by
      by_cases hij : i = j
      · rw [ha1 (hjs (Or.inl hij))]; simp
      · by_cases hj : lam j = 0
        · rw [ha1 (hjs (Or.inr hj))]; simp
        · have := hVV j j
          have h2 : ∑ b, star (g b) * V j b = 1 := by simpa [g, W, hij, hj] using this
          rw [h2, one_mul]
    have hij0 : (∑ b, star (V i b) * V j b) * star ((w k).2.2.2 a) = 0 := by
      by_cases hij : i = j
      · rw [ha1 (hjs (Or.inl hij))]; simp
      · rw [hVV i j]; simp [hij]
    have hii : ∑ b, star (V i b) * V i b = 1 := by rw [hVV i i]; simp [hli]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hpre, hL0]
    have e1 : ∑ b, ((Real.sqrt (q i j / 2) : ℝ) : ℂ) * (star ((w k).2.2.1 a) * V i b +
          sg σ * star ((w k).2.2.2 a) * V j b) *
          ((w k).1 d * star (V i b) + sg σ * (w k).2.1 d * star (g b)) =
        ((Real.sqrt (q i j / 2) : ℝ) : ℂ) * ((w k).1 d * star ((w k).2.2.1 a) *
            (∑ b, star (V i b) * V i b) +
          sg σ * (w k).1 d * ((∑ b, star (V i b) * V j b) * star ((w k).2.2.2 a)) +
          sg σ * (w k).2.1 d * star ((w k).2.2.1 a) * (∑ b, star (g b) * V i b) +
          sg σ * sg σ * (w k).2.1 d * ((∑ b, star (g b) * V j b) * star ((w k).2.2.2 a))) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [e1, hii, hij0, hgi, hgj, hsg']
    simp [F, op]
  refine ⟨oneWay K hKc L hLc, oneWay_isOneWay _ _ _ _,
    simulates_of_good N K hKc L hLc Φ hΦ F hFgood ?_⟩
  unfold SameFam at *
  rw [hfam]
  have e1 : ∀ z, proj (F z)ᵀ = ((q z.1 z.2.1 / 2 : ℝ) : ℂ) • proj (op (w z.2.2.1))ᵀ := fun z => by
    simp only [F]
    rw [Matrix.transpose_smul, proj_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Real.sq_sqrt (by have := hq0 z.1 z.2.1; linarith)]
  simp only [e1, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have e2 : ∀ i j, ∑ k, 2 • (((q i j / 2 : ℝ) : ℂ) • proj (op (w k))ᵀ) =
      (q i j : ℂ) • ∑ k, proj (op (w k))ᵀ := fun i j => by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [two_smul, ← add_smul]; congr 1; push_cast; ring
  simp only [e2, ← Finset.sum_smul]
  have : ∑ i, ∑ j, (q i j : ℂ) = 1 := by exact_mod_cast hq1
  rw [this, one_smul]

end InfoTheory.PaperProofs.QubitLocc
