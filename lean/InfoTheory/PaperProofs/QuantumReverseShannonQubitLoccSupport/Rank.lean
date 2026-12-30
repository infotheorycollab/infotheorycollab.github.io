import InfoTheory.PaperProofs.QuantumReverseShannonQubitLoccSupport.Cost
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Zero-error Schmidt-rank cost of heralded channels
-/

open scoped BigOperators Matrix ComplexOrder Kronecker

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

namespace InfoTheory.PaperProofs.QubitLocc

open InfoTheory

/-! ### Teleportation -/

section teleport
variable {A D : Type} [Fintype A] [DecidableEq A] [Nonempty A] [Fintype D] [DecidableEq D]

/-- A maximally entangled state of the input dimension simulates every channel. -/
theorem teleport (N : Chan A D) :
    ∃ P : Locc Unit D (A × A) A, P.OneWay ∧ Simulates P (proj (maxEnt A)) N := by
  classical
  let n := Fintype.card A
  haveI : NeZero n := ⟨Fintype.card_ne_zero⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  let e : A ≃ ZMod n := Fintype.equivOfCardEq (by simp [n, ZMod.card])
  let ζ : AddChar (ZMod n) ℂ := ZMod.stdAddChar
  have hζ : ζ.IsPrimitive := ZMod.isPrimitive_stdAddChar n
  have hnorm : ∀ x, star (ζ x) * ζ x = 1 := fun x => by
    rw [RCLike.star_def, Complex.conj_mul', AddChar.norm_apply]; simp
  have hstar : ∀ x, star (ζ x) = ζ (-x) := fun x => by
    rw [AddChar.map_neg_eq_inv]
    exact eq_inv_of_mul_eq_one_left (hnorm x)
  have hsum : ∀ x, ∑ k, ζ (k * x) = if x = 0 then (n : ℂ) else 0 := fun x => by
    have := AddChar.sum_mulShift (ψ := ζ) x hζ
    rw [this, ZMod.card]; split <;> simp
  let c : ℂ := ((1 / Real.sqrt n : ℝ) : ℂ)
  have hcc : c * c = 1 / (n : ℂ) := by
    simp only [c]
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt hn.le]; push_cast; rfl
  have hcs : star c = c := by simp only [c, RCLike.star_def, Complex.conj_ofReal]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let K : ZMod n × ZMod n → Matrix Unit (A × A) ℂ := fun z => Matrix.of fun _ p =>
    c * ζ (z.2 * e p.1) * (if e p.2 = e p.1 + z.1 then 1 else 0)
  have hK : ∑ z, (K z)ᴴ * K z = 1 := by
    ext ⟨a, a'⟩ ⟨x, x'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, K, Matrix.of_apply,
      Finset.univ_unique, Finset.sum_singleton, Fintype.sum_prod_type]
    have h1 : ∀ m k, star (c * ζ (k * e a) * (if e a' = e a + m then 1 else 0)) *
        (c * ζ (k * e x) * (if e x' = e x + m then 1 else 0)) =
        (1 / (n : ℂ)) * (if e a' = e a + m then 1 else 0) * (if e x' = e x + m then 1 else 0) *
          ζ (k * (e x - e a)) := fun m k => by
      have h2 : ζ (k * (e x - e a)) = star (ζ (k * e a)) * ζ (k * e x) := by
        rw [hstar, ← AddChar.map_add_eq_mul]; congr 1; ring
      rw [h2, ← hcc]
      simp only [star_mul', hcs, apply_ite star, star_one, star_zero]; ring
    simp only [h1, ← Finset.mul_sum, hsum, sub_eq_zero, Matrix.one_apply, Prod.mk.injEq]
    by_cases hax : a = x
    · subst hax
      simp only [if_true, true_and]
      rw [Finset.sum_eq_single (e a' - e a)]
      · have : e a + (e a' - e a) = e a' := by ring
        simp only [this, if_true, mul_one, e.injective.eq_iff, eq_comm (a := x')]
        split <;> simp [hn']
      · intro m _ hm
        have : e a' ≠ e a + m := fun h => hm (by rw [h]; ring)
        simp [this]
      · simp
    · have : e x ≠ e a := fun h => hax (e.injective h).symm
      simp [this, hax]
  let U : ZMod n × ZMod n → Matrix A A ℂ := fun z => Matrix.of fun a x =>
    star (ζ (z.2 * e a)) * (if e x = e a + z.1 then 1 else 0)
  have hU : ∀ z, (U z)ᴴ * U z = 1 := fun z => by
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (e.symm (e x - z.1))]
    · have : e x - z.1 + z.1 = e x := by ring
      simp only [Equiv.apply_symm_apply, this, if_true, mul_one, star_star, e.injective.eq_iff,
        eq_comm (a := y)]
      have h2 := hnorm (z.2 * (e x - z.1))
      rw [mul_comm] at h2
      split
      · simp only [mul_one]; exact h2
      · simp only [mul_zero]
    · intro a _ ha
      have : e x ≠ e a + z.1 := fun h => ha (by rw [h]; simp)
      simp [this]
    · simp
  let L : ZMod n × ZMod n → N.κ → Matrix D A ℂ := fun z i => N.K i * U z
  have hL : ∀ z, ∑ i, (L z i)ᴴ * L z i = 1 := fun z => by
    have : ∀ i, (L z i)ᴴ * L z i = (U z)ᴴ * ((N.K i)ᴴ * N.K i) * U z := fun i => by
      simp only [L, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    simp only [this]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum, N.tp, Matrix.mul_one, hU]
  refine ⟨oneWay K hK L hL, oneWay_isOneWay _ _ _ _, ?_⟩
  rw [Locc.simulates_iff]
  unfold SameFam
  rw [sum_oneWay K hK L hL (maxEnt A) (fun M => proj Mᵀ)]
  have heff : ∀ z i, (Matrix.of fun d a => ∑ a', ∑ b', K z () (a, a') * maxEnt A a' b' * L z i d b' :
      Matrix D A ℂ) = (1 / (n : ℂ)) • N.K i := fun z i => by
    have h1 : ∀ a x, ∑ b', (∑ a', K z () (a, a') * maxEnt A a' b') * U z x b' =
        if x = a then 1 / (n : ℂ) else 0 := fun a x => by
      have h2 : ∀ b', ∑ a', K z () (a, a') * maxEnt A a' b' =
          c * (c * ζ (z.2 * e a) * (if e b' = e a + z.1 then 1 else 0)) := fun b' => by
        rw [Finset.sum_eq_single b']
        · simp only [K, maxEnt, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply_eq,
            smul_eq_mul, mul_one]
          change _ * c = _
          ring
        · intro y _ hy; simp [maxEnt, Matrix.one_apply_ne hy]
        · simp
      simp only [h2, U, Matrix.of_apply]
      rw [Finset.sum_eq_single (e.symm (e a + z.1))]
      · simp only [Equiv.apply_symm_apply, if_true, mul_one, add_left_inj, e.injective.eq_iff,
          eq_comm (a := a)]
        by_cases hxa : x = a
        · subst hxa
          simp only [if_true, mul_one]
          rw [← hcc]
          calc _ = c * c * (star (ζ (z.2 * e x)) * ζ (z.2 * e x)) := by ring
            _ = _ := by rw [hnorm, mul_one]
        · simp [hxa]
      · intro y _ hy
        have : e y ≠ e a + z.1 := fun h => hy (by rw [← h]; simp)
        simp [this]
      · simp
    ext d a
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, L]
    calc _ = ∑ x, N.K i d x * ∑ b', (∑ a', K z () (a, a') * maxEnt A a' b') * U z x b' := by
          simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          refine (Finset.sum_comm.trans ((Finset.sum_congr rfl fun b' _ =>
            Finset.sum_comm).trans Finset.sum_comm)).trans ?_
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
          simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]; ring
  simp only [heff, Matrix.transpose_smul, proj_smul]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, ← Finset.smul_sum]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have : ((n * n : ℕ) : ℂ) * ((‖(1 / (n : ℂ))‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [norm_div, norm_one, Complex.norm_natCast]; push_cast; field_simp
  rw [this, one_smul]

end teleport

/-! ### The Schmidt-rank converse -/

section rank
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]

theorem rank_eff_le {A₀ B₀ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₀] [DecidableEq B₀]
    (P : Locc Unit D (A × A₀) B₀) (Φ : Matrix A₀ B₀ ℂ) (l : P.Leaf) :
    (P.eff Φ l).rank ≤ Φ.rank := by
  let Q : Matrix A₀ A ℂ := Matrix.of fun a' a => P.opA l () (a, a')
  have : P.eff Φ l = P.opB l * (Φᵀ * Q) := by
    ext d a
    simp only [Locc.eff, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Q,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  exact ((Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)).trans
    (Matrix.rank_transpose Φ).le

/-- If a block of every Kraus operator is proportional to `K'`, not always zero, then every exact
simulation needs a resource of Schmidt rank at least the rank of `K'`. -/
theorem rank_converse {D' : Type} [Fintype D'] [DecidableEq D'] {N : Chan A D} (f : D' → D)
    {K' : Matrix D' A ℂ} {c : N.κ → ℂ} (h : ∀ i, (N.K i).submatrix f id = c i • K')
    (hc : ∑ i, ‖c i‖ ^ 2 = 1) {A₀ B₀ : Type} [Fintype A₀] [DecidableEq A₀] [Fintype B₀]
    [DecidableEq B₀] {Φ : Matrix A₀ B₀ ℂ} {P : Locc Unit D (A × A₀) B₀}
    (hP : Simulates P (proj Φ) N) : K'.rank ≤ Φ.rank := by
  by_cases h0 : K' = 0
  · rw [h0, Matrix.rank_zero]; exact Nat.zero_le _
  have hfam := (Locc.simulates_iff P Φ N).1 hP
  have h1 : ∑ l, proj ((P.eff Φ l).submatrix f id)ᵀ = proj K'ᵀ := by
    have e1 : ∑ l, proj ((P.eff Φ l).submatrix f id)ᵀ = ∑ i, proj ((N.K i).submatrix f id)ᵀ := by
      ext x y
      have := congrFun (congrFun hfam (x.1, f x.2)) (y.1, f y.2)
      rw [Matrix.sum_apply, Matrix.sum_apply] at this
      rw [Matrix.sum_apply, Matrix.sum_apply]
      exact this.symm
    rw [e1]
    simp only [h, Matrix.transpose_smul, proj_smul, ← Finset.sum_smul, ← Complex.ofReal_sum, hc,
      Complex.ofReal_one, one_smul]
  obtain ⟨z, hz, hz1⟩ := extremal h1
  have hz1 := hz1 fun h => h0 (by rw [← Matrix.transpose_transpose K', h, Matrix.transpose_zero])
  obtain ⟨l, hl⟩ : ∃ l, z l ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp [hcon] at hz1
  have e2 : K' = ((z l)⁻¹ • (1 : Matrix D' D' ℂ)) * (P.eff Φ l).submatrix f id := by
    have h2 := congrArg Matrix.transpose (hz l)
    rw [Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_transpose] at h2
    rw [h2, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hl, one_smul]
  have e3 : (P.eff Φ l).submatrix f id =
      (Matrix.of fun x d => if f x = d then 1 else 0 : Matrix D' D ℂ) * P.eff Φ l := by
    ext x a; simp [Matrix.mul_apply]
  calc K'.rank ≤ ((P.eff Φ l).submatrix f id).rank := by
        conv_lhs => rw [e2]
        exact Matrix.rank_mul_le_right _ _
    _ ≤ (P.eff Φ l).rank := by rw [e3]; exact Matrix.rank_mul_le_right _ _
    _ ≤ Φ.rank := rank_eff_le P Φ l

/-- Least Schmidt rank of a pure resource that simulates `N` exactly by LOCC. -/
noncomputable def minRank (N : Chan A D) : ℕ :=
  sInf {k : ℕ | ∃ (A₀ B₀ : Type) (_ : Fintype A₀) (_ : DecidableEq A₀) (_ : Fintype B₀)
    (_ : DecidableEq B₀) (Φ : Matrix A₀ B₀ ℂ), hs Φ = 1 ∧ Φ.rank = k ∧
    ∃ P : Locc Unit D (A × A₀) B₀, Simulates P (proj Φ) N}

/-- Zero-error Schmidt-rank cost per use, `inf_n (1/n) log₂ minRank(N^{⊗n})`. -/
noncomputable def rankCost (N : Chan A D) : ℝ :=
  sInf {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = log2 (minRank (N.pow n)) / n}

end rank

section her
variable {d : ℕ} {D₀ D₁ κ : Type} [Fintype D₀] [DecidableEq D₀] [Fintype D₁] [DecidableEq D₁]
  [Fintype κ] {K₀ : Matrix D₀ (Fin d) ℂ} {V : Matrix (Fin d) (Fin d) ℂ} {g : Fin d → ℝ}
  {b : κ → D₁ → ℂ} {a : κ → Fin d → ℂ} {h : ∑ i, (herK K₀ b a i)ᴴ * herK K₀ b a i = 1}

theorem rank_powMat (hs' : SingVals K₀ V g) (n : ℕ) :
    (powMat fun _ : Fin n => K₀).rank = d ^ n := by
  let G := K₀ᴴ * K₀
  have hG : ∃ H, H * G = 1 := by
    refine ⟨V * Matrix.diagonal (fun i => ((g i)⁻¹ : ℂ)) * Vᴴ, ?_⟩
    simp only [G]
    rw [hs'.gram]
    calc _ = V * (Matrix.diagonal (fun i => ((g i)⁻¹ : ℂ)) * (Vᴴ * V) *
          Matrix.diagonal (fun i => (g i : ℂ))) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * Vᴴ := by
          rw [hs'.unitary, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          have : (fun i => ((g i)⁻¹ : ℂ) * (g i : ℂ)) = fun _ => 1 := funext fun i =>
            inv_mul_cancel₀ (by exact_mod_cast (hs'.pos i).ne')
          rw [this, Matrix.diagonal_one, Matrix.mul_one]
      _ = 1 := mul_eq_one_comm.1 hs'.unitary
  obtain ⟨H, hH⟩ := hG
  have h1 : powMat (fun _ : Fin n => H) * ((powMat fun _ : Fin n => K₀)ᴴ *
      powMat fun _ : Fin n => K₀) = 1 := by
    rw [powMat_conjTranspose, powMat_mul, powMat_mul, ← powMat_one]
    congr 1; funext _; exact hH
  have hu : IsUnit ((powMat fun _ : Fin n => K₀)ᴴ * powMat fun _ : Fin n => K₀) :=
    IsUnit.of_mul_eq_one_right _ h1
  rw [← Matrix.rank_conjTranspose_mul_self, Matrix.rank_of_isUnit _ hu]
  simp

/-- **Theorem 5, part 1.** `n` uses of a heralded channel need Schmidt rank exactly `d^n`. -/
theorem her_minRank (hd : 0 < d) (hs' : SingVals K₀ V g) (n : ℕ) :
    minRank ((her K₀ b a h).pow n) = d ^ n := by
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  classical
  refine le_antisymm (Nat.sInf_le ?_) ?_
  · obtain ⟨P, -, hP⟩ := teleport ((her K₀ b a h).pow n)
    refine ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance, maxEnt (Fin n → Fin d),
      hs_maxEnt _, ?_, P, hP⟩
    have hp : (0 : ℝ) < Fintype.card (Fin n → Fin d) := by exact_mod_cast Fintype.card_pos
    have hu : IsUnit (maxEnt (Fin n → Fin d)) := by
      have hc : ((1 / Real.sqrt (Fintype.card (Fin n → Fin d)) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (one_div_pos.2 (Real.sqrt_pos.2 hp)).ne'
      refine IsUnit.of_mul_eq_one_right
        (((1 / Real.sqrt (Fintype.card (Fin n → Fin d)) : ℝ) : ℂ)⁻¹ • 1) ?_
      rw [maxEnt, Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [Matrix.rank_of_isUnit _ hu]; simp
  · obtain ⟨P, -, hP⟩ := teleport ((her K₀ b a h).pow n)
    refine le_csInf ⟨_, _, _, inferInstance, inferInstance, inferInstance, inferInstance,
      maxEnt (Fin n → Fin d), hs_maxEnt _, rfl, P, hP⟩ ?_
    rintro k ⟨A₀, B₀, _, _, _, _, Φ, -, rfl, P, hP⟩
    rw [← rank_powMat hs' n]
    let c : (Fin n → Option κ) → ℂ := fun s => if s = fun _ => none then 1 else 0
    refine rank_converse (N := (her K₀ b a h).pow n) (fun y i => Sum.inl (y i)) (c := c)
      (fun s => ?_) ?_ hP
    · ext y x
      change ∏ i, herK K₀ b a (s i) (Sum.inl (y i)) (x i) =
        c s * ∏ i, K₀ (y i) (x i)
      by_cases hs1 : s = fun _ => none
      · rw [show c s = 1 from if_pos hs1, one_mul, hs1]; rfl
      · rw [show c s = 0 from if_neg hs1, zero_mul]
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hs1
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        obtain ⟨μ, hμ⟩ := Option.ne_none_iff_exists'.1 hi
        rw [hμ]; rfl
    · change ∑ s : Fin n → Option κ, ‖c s‖ ^ 2 = 1
      simp [c, apply_ite]

/-- **Theorem 5, part 1.** The zero-error Schmidt-rank cost is `log₂ d`. -/
theorem her_rankCost (hd : 0 < d) (hs' : SingVals K₀ V g) :
    rankCost (her K₀ b a h) = log2 d := by
  have : {r : ℝ | ∃ n : ℕ, 0 < n ∧ r = log2 (minRank ((her K₀ b a h).pow n)) / n} =
      {log2 (d : ℝ)} := by
    have hv : ∀ n : ℕ, 0 < n → log2 (minRank ((her K₀ b a h).pow n)) / n = log2 d := fun n hn => by
      have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [her_minRank hd hs']; push_cast
      rw [log2, log2, Real.log_pow]; field_simp
    ext r
    constructor
    · rintro ⟨n, hn, rfl⟩; exact hv n hn
    · rintro rfl; exact ⟨1, one_pos, (hv 1 one_pos).symm⟩
  rw [rankCost, this, csInf_singleton]

end her

end InfoTheory.PaperProofs.QubitLocc
