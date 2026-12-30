import InfoTheory.PaperProofs.LdpIndependenceInteractivitySupport.FiniteCompression
import Mathlib.GroupTheory.Perm.Fin

/-!
# Uniform-Marginal Subsquare Permutation Converse (Lemma 2) and Regimes (i)–(ii)

Formalizes:
- Lemma 2: Exact permutation second-moment identity on `[l] × [l]` (`2 ≤ l ≤ k`) and
  consequent SI sample-complexity lower bound `n ≥ 2 / (9 (e^ε - 1)² ‖D‖_F²)`.
- Regime (i) (`α ≤ 1/6`, all `k ≥ 2`): even-subsquare sign perturbation giving
  `4 α² / k² ≤ R(k, α) ≤ 81 α² / k²` and `n_SI ≥ 2 k² / (729 (e - 1)² ε² α²)`.
- Regime (ii) (universal diagonal converse): `n_SI ≥ 2 k / (9 (e - 1)² ε²)` for all feasible `(k, α)`.
-/

namespace InfoTheory.PaperProofs.LdpIndependenceInteractivity

open scoped BigOperators
open InfoTheory

/-! ### Extending Permutations on `Fin l` to `Fin k` -/

/-- Extend a permutation `π` on `Fin l` to `Fin k` (fixing indices `≥ l`) when `l ≤ k`. -/
def extPerm {l k : ℕ} (hl : l ≤ k) (π : Equiv.Perm (Fin l)) : Equiv.Perm (Fin k) where
  toFun i := if h : i.1 < l then ⟨(π ⟨i.1, h⟩).1, lt_of_lt_of_le (π ⟨i.1, h⟩).2 hl⟩ else i
  invFun i := if h : i.1 < l then ⟨(π.symm ⟨i.1, h⟩).1, lt_of_lt_of_le (π.symm ⟨i.1, h⟩).2 hl⟩ else i
  left_inv i := by
    by_cases h : i.1 < l
    · simp only [h, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
      have hlt : (π ⟨i.1, h⟩).1 < l := (π ⟨i.1, h⟩).2
      simp [hlt]
    · simp [h]
  right_inv i := by
    by_cases h : i.1 < l
    · simp only [h, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
      have hlt : (π.symm ⟨i.1, h⟩).1 < l := (π.symm ⟨i.1, h⟩).2
      simp [hlt]
    · simp [h]

/-- Permuted joint distribution `P_{π, σ}(i, j) = P(π(i), σ(j))`. -/
def permJointDist {k : ℕ} (P : ProbDist (Fin k × Fin k))
    (π σ : Equiv.Perm (Fin k)) : ProbDist (Fin k × Fin k) where
  pmf := fun x => P.pmf (π x.1, σ x.2)
  nonneg := fun x => P.nonneg (π x.1, σ x.2)
  sum_one := by
    have heq := Equiv.sum_comp (Equiv.prodCongr π σ) P.pmf
    have h1 : ∑ x : Fin k × Fin k, P.pmf (π x.1, σ x.2) =
        ∑ x : Fin k × Fin k, P.pmf ((Equiv.prodCongr π σ) x) :=
      Finset.sum_congr rfl fun ⟨_, _⟩ _ => rfl
    rw [h1, heq, P.sum_one]

lemma permJointDist_alternative {k : ℕ} {α : ℝ} {P : ProbDist (Fin k × Fin k)}
    (hP : AlternativeK k α P) (π σ : Equiv.Perm (Fin k)) :
    AlternativeK k α (permJointDist P π σ) := by
  intro a b
  let a' : ProbDist (Fin k) := a.map π
  let b' : ProbDist (Fin k) := b.map σ
  have ha' (i : Fin k) : a'.pmf (π i) = a.pmf i := by
    classical
    unfold a' ProbDist.map; dsimp only
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hne; simp [π.injective.ne hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hb' (j : Fin k) : b'.pmf (σ j) = b.pmf j := by
    classical
    unfold b' ProbDist.map; dsimp only
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hne; simp [σ.injective.ne hne]
    · intro h; exact absurd (Finset.mem_univ j) h
  have htv : tvDistance (permJointDist P π σ) (a.prod b) = tvDistance P (a'.prod b') := by
    unfold tvDistance
    congr 1
    rw [← Equiv.sum_comp (Equiv.prodCongr π σ) (fun x => |P.pmf x - (a'.prod b').pmf x|)]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ => ?_
    simp only [Equiv.prodCongr_apply, Prod.map_apply, permJointDist, ProbDist.prod, ha', hb']
  rw [htv]
  exact hP a' b'

/-! ### Exact Second-Moment Identity over Permutations of `Fin l` -/

/-- Number of permutations `σ ∈ S_l` mapping `b ↦ x` is `(l - 1)!`. -/
private lemma card_perm_apply_eq {l : ℕ} (hl : 1 ≤ l) (b x : Fin l) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => σ b = x)).card = Nat.factorial (l - 1) := by
  classical
  -- Bijection with {τ ∈ S_l | τ b = b} via left multiplication by swap x b, then Equiv.Perm.decomposeFin
  let swap_xb : Equiv.Perm (Fin l) := Equiv.swap b x
  have hbij : (Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => σ b = x)).card =
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin l) => τ b = b)).card := by
    refine Finset.card_bij (fun σ _ => swap_xb * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      simp [swap_xb, hσ]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      refine ⟨swap_xb * τ, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        simp [swap_xb, hτ]
      · simp [swap_xb, ← mul_assoc]
  rw [hbij]
  -- Now map {τ | τ b = b} bijectively to Equiv.Perm {y : Fin l // y ≠ b}
  have hcard_sub : Fintype.card { y : Fin l // y ≠ b } = l - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hcard_perm : Fintype.card (Equiv.Perm { y : Fin l // y ≠ b }) = Nat.factorial (l - 1) := by
    rw [Fintype.card_perm, hcard_sub]
  rw [← hcard_perm, ← Finset.card_univ]
  refine Finset.card_bij
    (fun τ hτ =>
      { toFun := fun y => ⟨τ y.1, fun h => y.2 (τ.injective (h.trans (Finset.mem_filter.mp hτ).2.symm))⟩
        invFun := fun y => ⟨τ.symm y.1, fun h => y.2 (by
          have h1 := (Finset.mem_filter.mp hτ).2
          have h2 := congrArg τ h
          simp only [Equiv.apply_symm_apply] at h2
          exact h2.trans h1)⟩
        left_inv := fun y => Subtype.ext (τ.symm_apply_apply y.1)
        right_inv := fun y => Subtype.ext (τ.apply_symm_apply y.1) }) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro τ₁ hτ₁ τ₂ hτ₂ h
    apply Equiv.ext; intro y
    by_cases hy : y = b
    · subst hy; exact (Finset.mem_filter.mp hτ₁).2.trans (Finset.mem_filter.mp hτ₂).2.symm
    · exact congrArg Subtype.val (Equiv.congr_fun h ⟨y, hy⟩)
  · intro e _
    refine ⟨{ toFun := fun y => if h : y = b then b else (e ⟨y, h⟩).1
              invFun := fun y => if h : y = b then b else (e.symm ⟨y, h⟩).1
              left_inv := fun y => by
                by_cases h : y = b
                · simp [h]
                · simp only [h, ↓reduceDIte, (e ⟨y, h⟩).2, Subtype.eta, Equiv.symm_apply_apply]
              right_inv := fun y => by
                by_cases h : y = b
                · simp [h]
                · simp only [h, ↓reduceDIte, (e.symm ⟨y, h⟩).2, Subtype.eta, Equiv.apply_symm_apply] },
      by simp, ?_⟩
    ext ⟨y, hy⟩
    simp [hy]

/-- Number of permutations `σ ∈ S_l` mapping distinct `b ≠ b'` to distinct `x ≠ y` is `(l - 2)!`. -/
private lemma card_perm_apply_pair_eq {l : ℕ} (hl : 2 ≤ l) {b b' x y : Fin l}
    (hbb' : b ≠ b') (hxy : x ≠ y) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => σ b = x ∧ σ b' = y)).card =
      Nat.factorial (l - 2) := by
  classical
  -- Fix one permutation τ₀ with τ₀ b = x and τ₀ b' = y
  let τ₁ : Equiv.Perm (Fin l) := Equiv.swap b x
  let τ₂ : Equiv.Perm (Fin l) := Equiv.swap (τ₁ b') y
  have hτ₁b : τ₁ b = x := Equiv.swap_apply_left b x
  have hτ₁b'_ne : τ₁ b' ≠ x := fun h => hbb'.symm (τ₁.injective (h.trans hτ₁b.symm))
  let τ₀ : Equiv.Perm (Fin l) := τ₂ * τ₁
  have hτ₀b : τ₀ b = x := by
    simp only [τ₀, Equiv.Perm.mul_apply, hτ₁b, τ₂]
    exact Equiv.swap_apply_of_ne_of_ne hτ₁b'_ne.symm hxy
  have hτ₀b' : τ₀ b' = y := by
    simp only [τ₀, Equiv.Perm.mul_apply, τ₂]
    exact Equiv.swap_apply_left _ _
  -- Bijection with {τ | τ b = b ∧ τ b' = b'} via left-multiplying by τ₀⁻¹
  have hbij : (Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => σ b = x ∧ σ b' = y)).card =
      (Finset.univ.filter (fun τ : Equiv.Perm (Fin l) => τ b = b ∧ τ b' = b')).card := by
    refine Finset.card_bij (fun σ _ => τ₀⁻¹ * σ) ?_ ?_ ?_
    · intro σ hσ
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
      exact ⟨by rw [h1, ← hτ₀b]; exact τ₀.symm_apply_apply b,
             by rw [h2, ← hτ₀b']; exact τ₀.symm_apply_apply b'⟩
    · intro σ₁ _ σ₂ _ h; exact mul_left_cancel h
    · intro τ hτ
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hτ).2
      refine ⟨τ₀ * τ, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, h1, h2, hτ₀b, hτ₀b',
        and_self]
  rw [hbij]
  -- Bijection with Equiv.Perm {z : Fin l // z ≠ b ∧ z ≠ b'}
  have hcard_sub : Fintype.card { z : Fin l // z ≠ b ∧ z ≠ b' } = l - 2 := by
    have heq : (Finset.univ.filter (fun z : Fin l => z ≠ b ∧ z ≠ b')) =
        Finset.univ \ {b, b'} := by
      ext z; simp [Finset.mem_sdiff]
    rw [Fintype.card_subtype, heq, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_univ, Fintype.card_fin, Finset.card_pair hbb']
  have hcard_perm : Fintype.card (Equiv.Perm { z : Fin l // z ≠ b ∧ z ≠ b' }) =
      Nat.factorial (l - 2) := by
    rw [Fintype.card_perm, hcard_sub]
  rw [← hcard_perm, ← Finset.card_univ]
  refine Finset.card_bij
    (fun τ hτ =>
      { toFun := fun z => ⟨τ z.1,
          ⟨fun h => z.2.1 (τ.injective (h.trans (Finset.mem_filter.mp hτ).2.1.symm)),
           fun h => z.2.2 (τ.injective (h.trans (Finset.mem_filter.mp hτ).2.2.symm))⟩⟩
        invFun := fun z => ⟨τ.symm z.1,
          ⟨fun h => z.2.1 (by
            have h1 := (Finset.mem_filter.mp hτ).2.1
            have h2 := congrArg τ h; simp only [Equiv.apply_symm_apply] at h2; exact h2.trans h1),
           fun h => z.2.2 (by
            have h1 := (Finset.mem_filter.mp hτ).2.2
            have h2 := congrArg τ h; simp only [Equiv.apply_symm_apply] at h2; exact h2.trans h1)⟩⟩
        left_inv := fun z => Subtype.ext (τ.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (τ.apply_symm_apply z.1) }) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro τ₁ hτ₁ τ₂ hτ₂ h
    apply Equiv.ext; intro z
    by_cases hz1 : z = b
    · subst hz1; exact (Finset.mem_filter.mp hτ₁).2.1.trans (Finset.mem_filter.mp hτ₂).2.1.symm
    · by_cases hz2 : z = b'
      · subst hz2; exact (Finset.mem_filter.mp hτ₁).2.2.trans (Finset.mem_filter.mp hτ₂).2.2.symm
      · exact congrArg Subtype.val (Equiv.congr_fun h ⟨z, hz1, hz2⟩)
  · intro e _
    refine ⟨{ toFun := fun z => if h : z ≠ b ∧ z ≠ b' then (e ⟨z, h⟩).1 else z
              invFun := fun z => if h : z ≠ b ∧ z ≠ b' then (e.symm ⟨z, h⟩).1 else z
              left_inv := fun z => by
                dsimp only
                by_cases h : z ≠ b ∧ z ≠ b'
                · rw [dif_pos h, dif_pos (e ⟨z, h⟩).2]; simp
                · rw [dif_neg h, dif_neg h]
              right_inv := fun z => by
                dsimp only
                by_cases h : z ≠ b ∧ z ≠ b'
                · rw [dif_pos h, dif_pos (e.symm ⟨z, h⟩).2]; simp
                · rw [dif_neg h, dif_neg h] },
      by simp, ?_⟩
    apply Equiv.ext; intro ⟨z, hz⟩
    apply Subtype.ext; simp [hz]

/-- Zero-sum permutation covariance identity on `Fin l` (`l ≥ 2`):
    `∑_{σ ∈ S_l} u(σ b) v(σ b') = l! * ((∑ x, u x * v x) / (l - 1)) * (δ_{b, b'} - 1 / l)`. -/
lemma sum_perm_zero_sum {l : ℕ} (hl : 2 ≤ l) (u v : Fin l → ℝ)
    (hu : ∑ x : Fin l, u x = 0) (hv : ∑ x : Fin l, v x = 0) (b b' : Fin l) :
    ∑ σ : Equiv.Perm (Fin l), u (σ b) * v (σ b') =
      (Nat.factorial l : ℝ) * ((∑ x : Fin l, u x * v x) / ((l : ℝ) - 1)) *
        ((if b = b' then (1 : ℝ) else 0) - 1 / (l : ℝ)) := by
  classical
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hl1 : (l : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
    linarith
  by_cases hbb' : b = b'
  · subst hbb'
    have hsum : ∑ σ : Equiv.Perm (Fin l), u (σ b) * v (σ b) =
        (Nat.factorial (l - 1) : ℝ) * ∑ x : Fin l, u x * v x := by
      have hpart : ∑ σ : Equiv.Perm (Fin l), u (σ b) * v (σ b) =
          ∑ x : Fin l, ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => σ b = x),
            u (σ b) * v (σ b) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin l) => σ b)
          (fun _ _ => Finset.mem_univ _)]
      rw [hpart, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => σ b = x),
            u (σ b) * v (σ b) =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => σ b = x), u x * v x :=
        Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
      rw [hconst, Finset.sum_const, card_perm_apply_eq (by omega), nsmul_eq_mul]
    rw [hsum, if_pos rfl]
    have hfac : (Nat.factorial l : ℝ) = (l : ℝ) * (Nat.factorial (l - 1) : ℝ) := by
      have : Nat.factorial l = l * Nat.factorial (l - 1) := by
        conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.factorial_succ]
        rw [show (l - 1) + 1 = l by omega]
      exact_mod_cast this
    rw [hfac]
    field_simp [hl0, hl1]
  · have hsum : ∑ σ : Equiv.Perm (Fin l), u (σ b) * v (σ b') =
        (Nat.factorial (l - 2) : ℝ) * ∑ x : Fin l, ∑ y ∈ Finset.univ.erase x, u x * v y := by
      have hpart : ∑ σ : Equiv.Perm (Fin l), u (σ b) * v (σ b') =
          ∑ p : Fin l × Fin l,
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => (σ b, σ b') = p),
              u (σ b) * v (σ b') := by
        rw [← Finset.sum_fiberwise_of_maps_to
          (g := fun σ : Equiv.Perm (Fin l) => (σ b, σ b')) (fun _ _ => Finset.mem_univ _)]
      rw [hpart, Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
      have hdiag : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => (σ b, σ b') = (x, x)),
            u (σ b) * v (σ b') = 0 := by
        refine Finset.sum_eq_zero fun σ hσ => ?_
        have hp := (Finset.mem_filter.mp hσ).2
        have h1 : σ b = x := congrArg Prod.fst hp
        have h2 : σ b' = x := congrArg Prod.snd hp
        exact absurd (σ.injective (h1.trans h2.symm)) hbb'
      rw [hdiag, zero_add, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
      have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => (σ b, σ b') = (x, y)) =
          Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => σ b = x ∧ σ b' = y) := by
        ext σ; simp [Prod.ext_iff]
      rw [hfilt]
      have hconst : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => σ b = x ∧ σ b' = y),
            u (σ b) * v (σ b') =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin l) => σ b = x ∧ σ b' = y),
            u x * v y :=
        Finset.sum_congr rfl fun σ hσ => by
          obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
          rw [h1, h2]
      rw [hconst, Finset.sum_const, card_perm_apply_pair_eq hl hbb' hxy, nsmul_eq_mul]
    have hoff : ∑ x : Fin l, ∑ y ∈ Finset.univ.erase x, u x * v y = -∑ x : Fin l, u x * v x := by
      have hrow (x : Fin l) : ∑ y ∈ Finset.univ.erase x, u x * v y = -(u x * v x) := by
        have h1 := Finset.add_sum_erase Finset.univ (fun y : Fin l => u x * v y) (Finset.mem_univ x)
        have h2 : ∑ y : Fin l, u x * v y = 0 := by rw [← Finset.mul_sum, hv, mul_zero]
        linarith
      simp_rw [hrow, Finset.sum_neg_distrib]
    rw [hsum, hoff, if_neg hbb']
    have hfac : (Nat.factorial l : ℝ) = (l : ℝ) * ((l : ℝ) - 1) * (Nat.factorial (l - 2) : ℝ) := by
      have hnat : Nat.factorial l = l * (l - 1) * Nat.factorial (l - 2) := by
        have h1 : Nat.factorial l = l * Nat.factorial (l - 1) := by
          conv_lhs => rw [show l = (l - 1) + 1 by omega, Nat.factorial_succ]
          rw [show (l - 1) + 1 = l by omega]
        have h2 : Nat.factorial (l - 1) = (l - 1) * Nat.factorial (l - 2) := by
          conv_lhs => rw [show l - 1 = (l - 2) + 1 by omega, Nat.factorial_succ]
          rw [show (l - 2) + 1 = l - 1 by omega]
        rw [h1, h2, mul_assoc]
      have hcast : (Nat.factorial l : ℝ) = ((l * (l - 1) * Nat.factorial (l - 2) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one] at hcast
      exact hcast
    rw [hfac]
    field_simp [hl0, hl1]
    ring

/-- Doubly centered restriction `f̃` of `f : Fin k × Fin k → ℝ` to `Fin l × Fin l`. -/
noncomputable def doublyCenter {l k : ℕ} (hl : l ≤ k) (f : Fin k × Fin k → ℝ)
    (a b : Fin l) : ℝ :=
  let emb : Fin l → Fin k := fun i => ⟨i.1, lt_of_lt_of_le i.2 hl⟩
  f (emb a, emb b) - (1 / (l : ℝ)) * (∑ b' : Fin l, f (emb a, emb b')) -
    (1 / (l : ℝ)) * (∑ a' : Fin l, f (emb a', emb b)) +
    (1 / ((l : ℝ) ^ 2)) * ∑ a' : Fin l, ∑ b' : Fin l, f (emb a', emb b')

lemma doublyCenter_row_sum {l k : ℕ} (hl2 : 1 ≤ l) (hl : l ≤ k) (f : Fin k × Fin k → ℝ) (a : Fin l) :
    ∑ b : Fin l, doublyCenter hl f a b = 0 := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold doublyCenter
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  field_simp [hl0]; ring

lemma doublyCenter_col_sum {l k : ℕ} (hl2 : 1 ≤ l) (hl : l ≤ k) (f : Fin k × Fin k → ℝ) (b : Fin l) :
    ∑ a : Fin l, doublyCenter hl f a b = 0 := by
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold doublyCenter
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  field_simp [hl0]; ring

/-- Orthogonal projection bound: if `f ∈ [0, 1]`, then `‖f̃‖_F² ≤ l² / 4`. -/
lemma doublyCenter_frobenius_le {l k : ℕ} (hl1 : 1 ≤ l) (hl : l ≤ k)
    (f : Fin k × Fin k → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ∑ a : Fin l, ∑ b : Fin l, (doublyCenter hl f a b) ^ 2 ≤ (l : ℝ) ^ 2 / 4 := by
  let emb : Fin l → Fin k := fun i => ⟨i.1, lt_of_lt_of_le i.2 hl⟩
  let g : Fin l → Fin l → ℝ := fun a b => f (emb a, emb b) - 1 / 2
  let r : Fin l → Fin l → ℝ := fun a b => g a b - doublyCenter hl f a b
  -- Notice r a b = rowAvg_g a + colAvg_g b - totAvg_g, so r is orthogonal to doublyCenter!
  have horth : ∑ a : Fin l, ∑ b : Fin l, doublyCenter hl f a b * r a b = 0 := by
    have hr_form (a b : Fin l) : r a b =
        ((1 / (l : ℝ)) * ∑ b' : Fin l, f (emb a, emb b')) +
        ((1 / (l : ℝ)) * ∑ a' : Fin l, f (emb a', emb b)) -
        ((1 / (l : ℝ) ^ 2) * ∑ a' : Fin l, ∑ b' : Fin l, f (emb a', emb b')) - 1 / 2 := by
      dsimp [r, g, doublyCenter]; ring
    simp_rw [hr_form, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ a : Fin l, ∑ b : Fin l,
        doublyCenter hl f a b * ((1 / (l : ℝ)) * ∑ b' : Fin l, f (emb a, emb b')) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_mul, doublyCenter_row_sum hl1 hl f a, zero_mul]
    have h2 : ∑ a : Fin l, ∑ b : Fin l,
        doublyCenter hl f a b * ((1 / (l : ℝ)) * ∑ a' : Fin l, f (emb a', emb b)) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.sum_mul, doublyCenter_col_sum hl1 hl f b, zero_mul]
    have h3 : ∑ a : Fin l, ∑ b : Fin l,
        doublyCenter hl f a b * ((1 / (l : ℝ) ^ 2) * ∑ a' : Fin l, ∑ b' : Fin l, f (emb a', emb b')) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_mul, doublyCenter_row_sum hl1 hl f a, zero_mul]
    have h4 : ∑ a : Fin l, ∑ b : Fin l, doublyCenter hl f a b * (1 / 2 : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_mul, doublyCenter_row_sum hl1 hl f a, zero_mul]
    linarith
  have hpyth : ∑ a : Fin l, ∑ b : Fin l, (g a b) ^ 2 =
      (∑ a : Fin l, ∑ b : Fin l, (doublyCenter hl f a b) ^ 2) +
        ∑ a : Fin l, ∑ b : Fin l, (r a b) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have hrew : ∀ a : Fin l, (∑ b : Fin l, (doublyCenter hl f a b) ^ 2) +
          ∑ b : Fin l, (r a b) ^ 2 =
        ∑ b : Fin l, ((doublyCenter hl f a b) ^ 2 + (r a b) ^ 2) := fun a =>
      (Finset.sum_add_distrib).symm
    simp_rw [hrew]
    have hsq (a b : Fin l) : (g a b) ^ 2 =
        (doublyCenter hl f a b) ^ 2 + (r a b) ^ 2 + 2 * (doublyCenter hl f a b * r a b) := by
      dsimp [r]; ring
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  have hr_nn : 0 ≤ ∑ a : Fin l, ∑ b : Fin l, (r a b) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hg_le : ∑ a : Fin l, ∑ b : Fin l, (g a b) ^ 2 ≤ (l : ℝ) ^ 2 / 4 := by
    calc ∑ a : Fin l, ∑ b : Fin l, (g a b) ^ 2
        ≤ ∑ _a : Fin l, ∑ _b : Fin l, (1 / 4 : ℝ) := by
          refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
          have h0 := (hf (emb a, emb b)).1
          have h1 := (hf (emb a, emb b)).2
          dsimp [g]; nlinarith
      _ = (l : ℝ) ^ 2 / 4 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- Uniform-marginal subsquare predicate: `P` is supported on `[l] × [l]` with uniform marginals
    `1 / l` on `[l]` and `0` elsewhere. -/
def IsUniformSubsquare {k : ℕ} (l : ℕ) (P : ProbDist (Fin k × Fin k)) : Prop :=
  (∀ i j : Fin k, (l ≤ i.1 ∨ l ≤ j.1) → P.pmf (i, j) = 0) ∧
  (∀ i : Fin k, P.fst.pmf i = if i.1 < l then 1 / (l : ℝ) else 0) ∧
  (∀ j : Fin k, P.snd.pmf j = if j.1 < l then 1 / (l : ℝ) else 0)

/-- **Lemma 2, Part 1 (Exact Permutation Second-Moment Identity)**:
    For any `P` supported on `[l] × [l]` (`2 ≤ l ≤ k`) with uniform marginals `1 / l` on `[l]`,
    and any `f : Fin k × Fin k → ℝ`,
    `E_{π, σ} [⟨D_{π, σ}, f⟩²] = ‖D‖_F² ‖f̃‖_F² / (l - 1)²`. -/
theorem subsquare_perm_second_moment {k l : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k)
    (P : ProbDist (Fin k × Fin k)) (hsub : IsUniformSubsquare l P)
    (f : Fin k × Fin k → ℝ) :
    (1 / ((Nat.factorial l : ℝ) ^ 2)) *
      ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
        (∑ x : Fin k × Fin k, covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x * f x) ^ 2 =
      frobeniusSqK P * (∑ a : Fin l, ∑ b : Fin l, (doublyCenter hlk f a b) ^ 2) / ((l : ℝ) - 1) ^ 2 := by
  let emb : Fin l → Fin k := fun i => ⟨i.1, lt_of_lt_of_le i.2 hlk⟩
  let D : Fin l → Fin l → ℝ := fun a b => covMatrix P (emb a, emb b)
  let ft : Fin l → Fin l → ℝ := doublyCenter hlk f
  have hl1 : 1 ≤ l := by omega
  -- Zero row and column sums of D on Fin l × Fin l
  have hD_zero_out : ∀ i j : Fin k, (l ≤ i.1 ∨ l ≤ j.1) → covMatrix P (i, j) = 0 := by
    intro i j hij
    unfold covMatrix
    simp only [ProbDist.prod]
    rw [hsub.1 i j hij, hsub.2.1 i, hsub.2.2 j]
    rcases hij with hi | hj
    · simp [show ¬ i.1 < l by omega]
    · simp [show ¬ j.1 < l by omega]
  have hD_row (a : Fin l) : ∑ b : Fin l, D a b = 0 := by
    have hfull : ∑ j : Fin k, covMatrix P (emb a, j) = 0 := by
      unfold covMatrix
      simp only [ProbDist.prod, Finset.sum_sub_distrib, ← Finset.mul_sum, P.snd.sum_one, mul_one]
      exact sub_self (P.fst.pmf (emb a))
    rw [← hfull]
    have hfilt : ∑ j : Fin k, covMatrix P (emb a, j) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.1 < l), covMatrix P (emb a, j) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.1 < l)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < l), covMatrix P (emb a, j) = 0 :=
        Finset.sum_eq_zero fun j hj => hD_zero_out _ j (Or.inr (Nat.le_of_not_lt (Finset.mem_filter.mp hj).2))
      linarith
    rw [hfilt]
    refine Finset.sum_nbij emb ?_ ?_ ?_ ?_
    · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
    · intro b₁ _ b₂ _ h; exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
    · intro j hj
      exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro b _; rfl
  have hD_col (b : Fin l) : ∑ a : Fin l, D a b = 0 := by
    have hfull : ∑ i : Fin k, covMatrix P (i, emb b) = 0 := by
      unfold covMatrix
      simp only [ProbDist.prod, Finset.sum_sub_distrib, ← Finset.sum_mul, P.fst.sum_one, one_mul]
      exact sub_self (P.snd.pmf (emb b))
    rw [← hfull]
    have hfilt : ∑ i : Fin k, covMatrix P (i, emb b) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < l), covMatrix P (i, emb b) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.1 < l)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < l), covMatrix P (i, emb b) = 0 :=
        Finset.sum_eq_zero fun i hi => hD_zero_out i _ (Or.inl (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2))
      linarith
    rw [hfilt]
    refine Finset.sum_nbij emb ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
    · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
    · intro i hi
      exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro a _; rfl
  -- Marginals of permJointDist P (extPerm π) (extPerm σ) equal those of P
  have hperm_cov (π σ : Equiv.Perm (Fin l)) (i j : Fin k) :
      covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) (i, j) =
        covMatrix P (extPerm hlk π i, extPerm hlk σ j) := by
    have hfst : (permJointDist P (extPerm hlk π) (extPerm hlk σ)).fst.pmf i =
        P.fst.pmf (extPerm hlk π i) := by
      unfold ProbDist.fst permJointDist; dsimp only
      exact Equiv.sum_comp (extPerm hlk σ) (fun y => P.pmf (extPerm hlk π i, y))
    have hsnd : (permJointDist P (extPerm hlk π) (extPerm hlk σ)).snd.pmf j =
        P.snd.pmf (extPerm hlk σ j) := by
      unfold ProbDist.snd permJointDist; dsimp only
      exact Equiv.sum_comp (extPerm hlk π) (fun x => P.pmf (x, extPerm hlk σ j))
    unfold covMatrix
    change P.pmf (extPerm hlk π i, extPerm hlk σ j) -
        (permJointDist P (extPerm hlk π) (extPerm hlk σ)).fst.pmf i *
          (permJointDist P (extPerm hlk π) (extPerm hlk σ)).snd.pmf j =
      P.pmf (extPerm hlk π i, extPerm hlk σ j) - P.fst.pmf (extPerm hlk π i) * P.snd.pmf (extPerm hlk σ j)
    rw [hfst, hsnd]
  -- Inner product ⟨D_{π, σ}, f⟩ = ∑ a b : Fin l, D (π a) (σ b) * ft a b
  have hinner (π σ : Equiv.Perm (Fin l)) :
      ∑ x : Fin k × Fin k, covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x * f x =
        ∑ a : Fin l, ∑ b : Fin l, D (π a) (σ b) * ft a b := by
    rw [Fintype.sum_prod_type]
    have hrestrict :
        ∑ i : Fin k, ∑ j : Fin k,
            covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) (i, j) * f (i, j) =
          ∑ a : Fin l, ∑ b : Fin l, D (π a) (σ b) * f (emb a, emb b) := by
      have h1 : ∀ i : Fin k,
          ∑ j : Fin k, covMatrix P (extPerm hlk π i, extPerm hlk σ j) * f (i, j) =
            ∑ b : Fin l, covMatrix P (extPerm hlk π i, emb (σ b)) * f (i, emb b) := by
        intro i
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.1 < l)]
        have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < l),
            covMatrix P (extPerm hlk π i, extPerm hlk σ j) * f (i, j) = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hge : l ≤ j.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hj).2
            have hext : extPerm hlk σ j = j := by simp [extPerm, show ¬ j.1 < l by omega]
            rw [hext, hD_zero_out _ j (Or.inr hge), zero_mul]
        rw [h0, add_zero]
        symm
        refine Finset.sum_nbij emb ?_ ?_ ?_ ?_
        · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
        · intro b₁ _ b₂ _ h; exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
        · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
        · intro b _; simp [extPerm, emb, b.2]
      simp_rw [hperm_cov, h1]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.1 < l)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < l),
          ∑ b : Fin l, covMatrix P (extPerm hlk π i, emb (σ b)) * f (i, emb b) = 0 :=
        Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun b _ => by
          have hge : l ≤ i.1 := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
          have hext : extPerm hlk π i = i := by simp [extPerm, show ¬ i.1 < l by omega]
          rw [hext, hD_zero_out i _ (Or.inl hge), zero_mul]
      rw [h0, add_zero]
      symm
      refine Finset.sum_nbij emb ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
      · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
      · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro a _; refine Finset.sum_congr rfl fun b _ => by simp [extPerm, emb, D, a.2]
    rw [hrestrict]
    -- Replacing f (emb a, emb b) by ft a b preserves the inner product since row/col sums of D vanish
    have hdiff : ∑ a : Fin l, ∑ b : Fin l, D (π a) (σ b) * (f (emb a, emb b) - ft a b) = 0 := by
      have hform (a b : Fin l) : f (emb a, emb b) - ft a b =
          ((1 / (l : ℝ)) * ∑ b' : Fin l, f (emb a, emb b')) +
          ((1 / (l : ℝ)) * ∑ a' : Fin l, f (emb a', emb b)) -
          ((1 / (l : ℝ) ^ 2) * ∑ a' : Fin l, ∑ b' : Fin l, f (emb a', emb b')) := by
        dsimp [ft, doublyCenter]; ring
      simp_rw [hform, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have h1 : ∑ a : Fin l, ∑ b : Fin l,
          D (π a) (σ b) * ((1 / (l : ℝ)) * ∑ b' : Fin l, f (emb a, emb b')) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.sum_mul, Equiv.sum_comp σ (fun y => D (π a) y), hD_row (π a), zero_mul]
      have h2 : ∑ a : Fin l, ∑ b : Fin l,
          D (π a) (σ b) * ((1 / (l : ℝ)) * ∑ a' : Fin l, f (emb a', emb b)) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [← Finset.sum_mul, Equiv.sum_comp π (fun x => D x (σ b)), hD_col (σ b), zero_mul]
      have h3 : ∑ a : Fin l, ∑ b : Fin l,
          D (π a) (σ b) * ((1 / (l : ℝ) ^ 2) * ∑ a' : Fin l, ∑ b' : Fin l, f (emb a', emb b')) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        rw [← Finset.sum_mul, Equiv.sum_comp σ (fun y => D (π a) y), hD_row (π a), zero_mul]
      linarith
    have hsub : (∑ a : Fin l, ∑ b : Fin l, D (π a) (σ b) * f (emb a, emb b)) -
        (∑ a : Fin l, ∑ b : Fin l, D (π a) (σ b) * ft a b) =
        ∑ a : Fin l, ∑ b : Fin l, D (π a) (σ b) * (f (emb a, emb b) - ft a b) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => by ring
    linarith
  -- Frobenius norm of P equals ∑ a b : Fin l, (D a b)^2
  have hfrob : frobeniusSqK P = ∑ a : Fin l, ∑ b : Fin l, (D a b) ^ 2 := by
    unfold frobeniusSqK
    rw [Fintype.sum_prod_type]
    have h1 : ∀ i : Fin k, ∑ j : Fin k, (covMatrix P (i, j)) ^ 2 =
        ∑ b : Fin l, (covMatrix P (i, emb b)) ^ 2 := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.1 < l)]
      have h0 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ j.1 < l), (covMatrix P (i, j)) ^ 2 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          rw [hD_zero_out i j (Or.inr (Nat.le_of_not_lt (Finset.mem_filter.mp hj).2))]; ring
      rw [h0, add_zero]
      symm
      refine Finset.sum_nbij emb ?_ ?_ ?_ ?_
      · intro b _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
      · intro b₁ _ b₂ _ h; exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
      · intro j hj; exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro b _; rfl
    simp_rw [h1]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k => i.1 < l)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => ¬ i.1 < l),
        ∑ b : Fin l, (covMatrix P (i, emb b)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun b _ => by
        rw [hD_zero_out i _ (Or.inl (Nat.le_of_not_lt (Finset.mem_filter.mp hi).2))]; ring
    rw [h0, add_zero]
    symm
    refine Finset.sum_nbij emb ?_ ?_ ?_ ?_
    · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
    · intro a₁ _ a₂ _ h; exact Fin.ext (by simpa [emb] using congrArg Fin.val h)
    · intro i hi; exact ⟨⟨i.1, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro a _; rfl
  -- Now expand the square and sum over σ, then π!
  simp_rw [hinner]
  have hinner_σ (π : Equiv.Perm (Fin l)) :
      ∑ σ : Equiv.Perm (Fin l), (∑ a : Fin l, ∑ b : Fin l, D (π a) (σ b) * ft a b) ^ 2 =
        (Nat.factorial l : ℝ) / ((l : ℝ) - 1) *
          ∑ a : Fin l, ∑ a' : Fin l,
            (∑ b : Fin l, ft a b * ft a' b) * (∑ j : Fin l, D (π a) j * D (π a') j) := by
    have hsq (σ : Equiv.Perm (Fin l)) :
        (∑ a : Fin l, ∑ b : Fin l, D (π a) (σ b) * ft a b) ^ 2 =
          ∑ a : Fin l, ∑ a' : Fin l, ∑ b : Fin l, ∑ b' : Fin l,
            ft a b * ft a' b' * (D (π a) (σ b) * D (π a') (σ b')) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    have hswap1 : ∀ a : Fin l,
        ∑ σ : Equiv.Perm (Fin l), ∑ a' : Fin l, ∑ b : Fin l, ∑ b' : Fin l,
            ft a b * ft a' b' * (D (π a) (σ b) * D (π a') (σ b')) =
          ∑ a' : Fin l, ∑ b : Fin l, ∑ b' : Fin l,
            ft a b * ft a' b' * ∑ σ : Equiv.Perm (Fin l), D (π a) (σ b) * D (π a') (σ b') := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => (Finset.mul_sum ..).symm
    simp_rw [hswap1]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a' _ => ?_
    have hsum_bb' :
        ∑ b : Fin l, ∑ b' : Fin l,
            ft a b * ft a' b' * ∑ σ : Equiv.Perm (Fin l), D (π a) (σ b) * D (π a') (σ b') =
          (Nat.factorial l : ℝ) / ((l : ℝ) - 1) *
            (∑ b : Fin l, ft a b * ft a' b) * (∑ j : Fin l, D (π a) j * D (π a') j) := by
      have hterm (b b' : Fin l) :
          ft a b * ft a' b' * ∑ σ : Equiv.Perm (Fin l), D (π a) (σ b) * D (π a') (σ b') =
            (Nat.factorial l : ℝ) / ((l : ℝ) - 1) * (∑ j : Fin l, D (π a) j * D (π a') j) *
              (ft a b * ft a' b' * ((if b = b' then (1 : ℝ) else 0) - 1 / (l : ℝ))) := by
        rw [sum_perm_zero_sum hl2 (D (π a)) (D (π a')) (hD_row (π a)) (hD_row (π a')) b b']
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hft_sum : ∑ b : Fin l, ∑ b' : Fin l,
            ft a b * ft a' b' * ((if b = b' then (1 : ℝ) else 0) - 1 / (l : ℝ)) =
          ∑ b : Fin l, ft a b * ft a' b := by
        refine Finset.sum_congr rfl fun b _ => ?_
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ b' : Fin l, ft a b * ft a' b' * (if b = b' then (1 : ℝ) else 0) =
            ft a b * ft a' b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ b) h
        have h2 : ∑ b' : Fin l, ft a b * ft a' b' * (1 / (l : ℝ)) = 0 := by
          have : ∑ b' : Fin l, ft a b * ft a' b' * (1 / (l : ℝ)) =
              (ft a b * (1 / (l : ℝ))) * ∑ b' : Fin l, ft a' b' := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ => by ring
          rw [this, doublyCenter_row_sum hl1 hlk f a', mul_zero]
        linarith
      rw [hft_sum]; ring
    rw [hsum_bb']; ring
  simp_rw [hinner_σ, ← Finset.mul_sum]
  -- Now sum over π
  have hsum_π :
      ∑ π : Equiv.Perm (Fin l), ∑ a : Fin l, ∑ a' : Fin l,
          (∑ b : Fin l, ft a b * ft a' b) * (∑ j : Fin l, D (π a) j * D (π a') j) =
        (Nat.factorial l : ℝ) / ((l : ℝ) - 1) *
          (∑ a : Fin l, ∑ b : Fin l, (ft a b) ^ 2) * (∑ i : Fin l, ∑ j : Fin l, (D i j) ^ 2) := by
    rw [Finset.sum_comm]
    have hswap2 : ∀ a : Fin l,
        ∑ π : Equiv.Perm (Fin l), ∑ a' : Fin l,
            (∑ b : Fin l, ft a b * ft a' b) * (∑ j : Fin l, D (π a) j * D (π a') j) =
          ∑ a' : Fin l, (∑ b : Fin l, ft a b * ft a' b) *
            ∑ j : Fin l, ∑ π : Equiv.Perm (Fin l), D (π a) j * D (π a') j := by
      intro a
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a' _ => ?_
      rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [hswap2]
    have hinner_j (a a' : Fin l) :
        ∑ j : Fin l, ∑ π : Equiv.Perm (Fin l), D (π a) j * D (π a') j =
          (Nat.factorial l : ℝ) / ((l : ℝ) - 1) * (∑ i : Fin l, ∑ j : Fin l, (D i j) ^ 2) *
            ((if a = a' then (1 : ℝ) else 0) - 1 / (l : ℝ)) := by
      have hterm (j : Fin l) :
          ∑ π : Equiv.Perm (Fin l), D (π a) j * D (π a') j =
            (Nat.factorial l : ℝ) / ((l : ℝ) - 1) * (∑ i : Fin l, (D i j) ^ 2) *
              ((if a = a' then (1 : ℝ) else 0) - 1 / (l : ℝ)) := by
        rw [sum_perm_zero_sum hl2 (fun i => D i j) (fun i => D i j) (hD_col j) (hD_col j) a a']
        simp_rw [← sq]; ring
      simp_rw [hterm]
      rw [← Finset.sum_mul]
      have hswap : ∑ j : Fin l, (Nat.factorial l : ℝ) / ((l : ℝ) - 1) * ∑ i : Fin l, (D i j) ^ 2 =
          (Nat.factorial l : ℝ) / ((l : ℝ) - 1) * ∑ i : Fin l, ∑ j : Fin l, (D i j) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
      rw [hswap]
    simp_rw [hinner_j]
    have hfact : ∑ a : Fin l, ∑ a' : Fin l,
          (∑ b : Fin l, ft a b * ft a' b) *
            ((Nat.factorial l : ℝ) / ((l : ℝ) - 1) * (∑ i : Fin l, ∑ j : Fin l, (D i j) ^ 2) *
              ((if a = a' then (1 : ℝ) else 0) - 1 / (l : ℝ))) =
        (Nat.factorial l : ℝ) / ((l : ℝ) - 1) * (∑ i : Fin l, ∑ j : Fin l, (D i j) ^ 2) *
          ∑ a : Fin l, ∑ a' : Fin l,
            (∑ b : Fin l, ft a b * ft a' b) * ((if a = a' then (1 : ℝ) else 0) - 1 / (l : ℝ)) := by
      let c : ℝ := (Nat.factorial l : ℝ) / ((l : ℝ) - 1) * ∑ i : Fin l, ∑ j : Fin l, (D i j) ^ 2
      change ∑ a : Fin l, ∑ a' : Fin l,
          (∑ b : Fin l, ft a b * ft a' b) * (c * ((if a = a' then (1 : ℝ) else 0) - 1 / (l : ℝ))) =
        c * ∑ a : Fin l, ∑ a' : Fin l,
          (∑ b : Fin l, ft a b * ft a' b) * ((if a = a' then (1 : ℝ) else 0) - 1 / (l : ℝ))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => by ring
    rw [hfact]
    have hft_col : ∑ a : Fin l, ∑ a' : Fin l,
          (∑ b : Fin l, ft a b * ft a' b) * ((if a = a' then (1 : ℝ) else 0) - 1 / (l : ℝ)) =
        ∑ a : Fin l, ∑ b : Fin l, (ft a b) ^ 2 := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      have h1 : ∑ a' : Fin l, (∑ b : Fin l, ft a b * ft a' b) * (if a = a' then (1 : ℝ) else 0) =
          ∑ b : Fin l, (ft a b) ^ 2 := by
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, mul_one]; refine Finset.sum_congr rfl fun b _ => by ring
        · intro a' _ hne; simp [hne.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
      have h2 : ∑ a' : Fin l, (∑ b : Fin l, ft a b * ft a' b) * (1 / (l : ℝ)) = 0 := by
        rw [← Finset.sum_mul, Finset.sum_comm]
        have : ∑ b : Fin l, ∑ a' : Fin l, ft a b * ft a' b = 0 :=
          Finset.sum_eq_zero fun b _ => by
            rw [← Finset.mul_sum, doublyCenter_col_sum hl1 hlk f b, mul_zero]
        rw [this, zero_mul]
      linarith
    rw [hft_col]; ring
  rw [hsum_π, hfrob]
  have hfac_ne : (Nat.factorial l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
  have hl1_ne : (l : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    linarith
  field_simp [hfac_ne, hl1_ne]
  dsimp only [ft]
  ring

/-- **Lemma 2, Part 2 (Uniform-Marginal Subsquare SI Converse)**:
    If `P ∈ ℱ(k, α)` is supported on `[l] × [l]` (`2 ≤ l ≤ k`) with uniform marginals `1 / l`,
    then every SI `ε`-LDP protocol with `n` users solving independence testing at distance `α`
    satisfies `2 / (9 (e^ε - 1)² ‖D(P)‖_F²) ≤ n` (for all `ε > 0`), and when `ε ∈ (0, 1]`,
    `2 / (9 (e - 1)² ε² ‖D(P)‖_F²) ≤ n`. -/
theorem subsquare_si_converse {k l n : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k) {α ε : ℝ} (hε : 0 < ε)
    {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z)
    (hsol : SolvesIndependenceTesting proto α)
    (P : ProbDist (Fin k × Fin k)) (hP : AlternativeK k α P) (hsub : IsUniformSubsquare l P)
    (hfrob_pos : 0 < frobeniusSqK P) :
    2 / (9 * (Real.exp ε - 1) ^ 2 * frobeniusSqK P) ≤ (n : ℝ) := by
  have hk : 0 < k := by omega
  have hfac_pos : (0 : ℝ) < (Nat.factorial l : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  -- For every π, σ : Equiv.Perm (Fin l), apply Lemma 1 with N = P.fst ⊗ P.snd and P_{π, σ}
  have hstep_le (π σ : Equiv.Perm (Fin l)) :
      (2 / 9 : ℝ) ≤ (Real.exp ε - 1) ^ 2 *
        ∑ t : Fin n, ∑ uh : U × (Fin t.1 → Z),
          (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
            ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
              (∑ x : Fin k × Fin k,
                covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                  normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 := by
    have h1 := reverse_kl_chain_rule hk hε proto hsol P.fst P.snd
      (permJointDist P (extPerm hlk π) (extPerm hlk σ))
      (permJointDist_alternative hP (extPerm hlk π) (extPerm hlk σ))
    -- Note: (permJointDist P (extPerm π) (extPerm σ)).fst = P.fst and .snd = P.snd!
    have hfst_eq : (permJointDist P (extPerm hlk π) (extPerm hlk σ)).fst = P.fst := by
      have hpmf : ∀ i : Fin k, (permJointDist P (extPerm hlk π) (extPerm hlk σ)).fst.pmf i = P.fst.pmf i := by
        intro i
        have hsum := Equiv.sum_comp (extPerm hlk σ) (fun y => P.pmf (extPerm hlk π i, y))
        change ∑ y : Fin k, P.pmf (extPerm hlk π i, extPerm hlk σ y) = P.fst.pmf i
        rw [hsum]
        have h1' : (∑ y : Fin k, P.pmf (extPerm hlk π i, y)) = P.fst.pmf (extPerm hlk π i) := rfl
        rw [h1', hsub.2.1 (extPerm hlk π i), hsub.2.1 i]
        by_cases hi : i.1 < l
        · have hlt : (extPerm hlk π i).1 < l := by simp [extPerm, hi]
          simp [hi, hlt]
        · have hge : ¬ (extPerm hlk π i).1 < l := by simp [extPerm, hi]
          simp [hi, hge]
      cases h1 : (permJointDist P (extPerm hlk π) (extPerm hlk σ)).fst
      cases h2 : P.fst
      simp only [ProbDist.mk.injEq]
      funext i; have := hpmf i; rw [h1, h2] at this; exact this
    have hsnd_eq : (permJointDist P (extPerm hlk π) (extPerm hlk σ)).snd = P.snd := by
      have hpmf : ∀ j : Fin k, (permJointDist P (extPerm hlk π) (extPerm hlk σ)).snd.pmf j = P.snd.pmf j := by
        intro j
        have hsum := Equiv.sum_comp (extPerm hlk π) (fun x => P.pmf (x, extPerm hlk σ j))
        change ∑ x : Fin k, P.pmf (extPerm hlk π x, extPerm hlk σ j) = P.snd.pmf j
        rw [hsum]
        have h1' : (∑ x : Fin k, P.pmf (x, extPerm hlk σ j)) = P.snd.pmf (extPerm hlk σ j) := rfl
        rw [h1', hsub.2.2 (extPerm hlk σ j), hsub.2.2 j]
        by_cases hj : j.1 < l
        · have hlt : (extPerm hlk σ j).1 < l := by simp [extPerm, hj]
          simp [hj, hlt]
        · have hge : ¬ (extPerm hlk σ j).1 < l := by simp [extPerm, hj]
          simp [hj, hge]
      cases h1 : (permJointDist P (extPerm hlk π) (extPerm hlk σ)).snd
      cases h2 : P.snd
      simp only [ProbDist.mk.injEq]
      funext j; have := hpmf j; rw [h1, h2] at this; exact this
    have hcov_eq (x : Fin k × Fin k) :
        (permJointDist P (extPerm hlk π) (extPerm hlk σ)).pmf x - (P.fst.prod P.snd).pmf x =
          covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x := by
      unfold covMatrix; rw [hfst_eq, hsnd_eq]
    simpa only [hcov_eq] using h1
  -- Average over all (π, σ) ∈ S_l × S_l
  have havg : (2 / 9 : ℝ) ≤ (Real.exp ε - 1) ^ 2 *
      ∑ t : Fin n, ∑ uh : U × (Fin t.1 → Z),
        (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
          ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
            ((1 / ((Nat.factorial l : ℝ) ^ 2)) *
              ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
                (∑ x : Fin k × Fin k,
                  covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                    normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2) := by
    have hsum_all : ((Nat.factorial l : ℝ) ^ 2) * (2 / 9 : ℝ) ≤
        ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
          ((Real.exp ε - 1) ^ 2 *
            ∑ t : Fin n, ∑ uh : U × (Fin t.1 → Z),
              (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
                ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                  (∑ x : Fin k × Fin k,
                    covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                      normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2) := by
      calc ((Nat.factorial l : ℝ) ^ 2) * (2 / 9 : ℝ)
          = ∑ _π : Equiv.Perm (Fin l), ∑ _σ : Equiv.Perm (Fin l), (2 / 9 : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum fun π _ => Finset.sum_le_sum fun σ _ => hstep_le π σ
    have hmul := mul_le_mul_of_nonneg_left hsum_all (show (0 : ℝ) ≤ 1 / (Nat.factorial l : ℝ) ^ 2 by positivity)
    have hlhs : 1 / (Nat.factorial l : ℝ) ^ 2 * ((Nat.factorial l : ℝ) ^ 2 * (2 / 9 : ℝ)) = 2 / 9 := by
      field_simp [hfac_pos.ne']
    rw [hlhs] at hmul
    refine hmul.trans_eq ?_
    -- Commute sums over (π, σ) inward
    simp_rw [← Finset.mul_sum]
    rw [← mul_assoc, mul_comm (1 / (Nat.factorial l : ℝ) ^ 2), mul_assoc]
    congr 1
    have hcomm_t :
        ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l), ∑ t : Fin n,
            ∑ uh : U × (Fin t.1 → Z),
              (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
                ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                  (∑ x : Fin k × Fin k,
                    covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                      normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 =
          ∑ t : Fin n, ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
            ∑ uh : U × (Fin t.1 → Z),
              (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
                ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                  (∑ x : Fin k × Fin k,
                    covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                      normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 := by
      calc _ = ∑ π : Equiv.Perm (Fin l), ∑ t : Fin n, ∑ σ : Equiv.Perm (Fin l), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [hcomm_t]
    have hcomm1 : ∀ t : Fin n,
        (1 / (Nat.factorial l : ℝ) ^ 2) *
          ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
            ∑ uh : U × (Fin t.1 → Z),
              (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
                ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                  (∑ x : Fin k × Fin k,
                    covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                      normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 =
          ∑ uh : U × (Fin t.1 → Z),
            (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
              ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                ((1 / (Nat.factorial l : ℝ) ^ 2) *
                  ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
                    (∑ x : Fin k × Fin k,
                      covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                        normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2) := by
      intro t
      have hs1 : ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
            ∑ uh : U × (Fin t.1 → Z),
              (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
                ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                  (∑ x : Fin k × Fin k,
                    covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                      normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 =
          ∑ uh : U × (Fin t.1 → Z),
            (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
              ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
                  (∑ x : Fin k × Fin k,
                    covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                      normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 := by
        calc _ = ∑ π : Equiv.Perm (Fin l), ∑ uh : U × (Fin t.1 → Z), ∑ σ : Equiv.Perm (Fin l),
                (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
                  ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                    (∑ x : Fin k × Fin k,
                      covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                        normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ uh : U × (Fin t.1 → Z), ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
                (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
                  ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                    (∑ x : Fin k × Fin k,
                      covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                        normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun uh _ => ?_
              simp_rw [← Finset.mul_sum]
              congr 1
              calc _ = ∑ π : Equiv.Perm (Fin l), ∑ z : Z, ∑ σ : Equiv.Perm (Fin l),
                      channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                        (∑ x : Fin k × Fin k,
                          covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                            normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ z : Z, ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
                      channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                        (∑ x : Fin k × Fin k,
                          covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                            normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun z _ => by simp_rw [← Finset.mul_sum]
      rw [hs1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun uh _ => ?_
      rw [← mul_assoc, mul_comm (1 / (Nat.factorial l : ℝ) ^ 2), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by ring
    calc (1 / (Nat.factorial l : ℝ) ^ 2) *
          ∑ t : Fin n, ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
            ∑ uh : U × (Fin t.1 → Z),
              (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
                ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                  (∑ x : Fin k × Fin k,
                    covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                      normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2
        = ∑ t : Fin n, (1 / (Nat.factorial l : ℝ) ^ 2) *
            ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
              ∑ uh : U × (Fin t.1 → Z),
                (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
                  ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                    (∑ x : Fin k × Fin k,
                      covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                        normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 := Finset.mul_sum ..
      _ = _ := Finset.sum_congr rfl fun t _ => hcomm1 t
  -- Bound each inner expectation by frobeniusSqK P
  have hinner_bound (t : Fin n) (uh : U × (Fin t.1 → Z)) (z : Z) :
      (1 / ((Nat.factorial l : ℝ) ^ 2)) *
        ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
          (∑ x : Fin k × Fin k,
            covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
              normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2 ≤ frobeniusSqK P := by
    rw [subsquare_perm_second_moment hl2 hlk P hsub]
    have hproj := doublyCenter_frobenius_le (by omega) hlk
      (normQuery hk ε (proto.channel t uh.1 uh.2) z)
      (fun x => normQuery_mem_Icc hk hε (proto.channel t uh.1 uh.2) (proto.isLDP t uh.1 uh.2) z x)
    have hlR : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl2
    have hden_pos : (0 : ℝ) < ((l : ℝ) - 1) ^ 2 := by nlinarith
    have hratio : (l : ℝ) ^ 2 / 4 / ((l : ℝ) - 1) ^ 2 ≤ 1 := by
      rw [div_le_one hden_pos]; nlinarith
    calc frobeniusSqK P * (∑ a : Fin l, ∑ b : Fin l,
            (doublyCenter hlk (normQuery hk ε (proto.channel t uh.1 uh.2) z) a b) ^ 2) /
            ((l : ℝ) - 1) ^ 2
        ≤ frobeniusSqK P * ((l : ℝ) ^ 2 / 4) / ((l : ℝ) - 1) ^ 2 := by
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hproj hfrob_pos.le) hden_pos.le
      _ = frobeniusSqK P * ((l : ℝ) ^ 2 / 4 / ((l : ℝ) - 1) ^ 2) := by ring
      _ ≤ frobeniusSqK P * 1 := mul_le_mul_of_nonneg_left hratio hfrob_pos.le
      _ = frobeniusSqK P := mul_one _
  have hfinal : (2 / 9 : ℝ) ≤ (Real.exp ε - 1) ^ 2 * ((n : ℝ) * frobeniusSqK P) := by
    refine havg.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    calc ∑ t : Fin n, ∑ uh : U × (Fin t.1 → Z),
            (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh *
              ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z *
                ((1 / ((Nat.factorial l : ℝ) ^ 2)) *
                  ∑ π : Equiv.Perm (Fin l), ∑ σ : Equiv.Perm (Fin l),
                    (∑ x : Fin k × Fin k,
                      covMatrix (permJointDist P (extPerm hlk π) (extPerm hlk σ)) x *
                        normQuery hk ε (proto.channel t uh.1 uh.2) z x) ^ 2)
        ≤ ∑ t : Fin n, ∑ uh : U × (Fin t.1 → Z),
            (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh * frobeniusSqK P := by
          refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun uh _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ ((prefixDist proto _ t.1 t.2.le).nonneg uh)
          calc ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z * _
              ≤ ∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z * frobeniusSqK P :=
                Finset.sum_le_sum fun z _ =>
                  mul_le_mul_of_nonneg_left (hinner_bound t uh z) (channelMinWeight_nonneg hk _ z)
            _ = (∑ z : Z, channelMinWeight hk (proto.channel t uh.1 uh.2) z) * frobeniusSqK P :=
                (Finset.sum_mul ..).symm
            _ ≤ 1 * frobeniusSqK P :=
                mul_le_mul_of_nonneg_right (sum_channelMinWeight_le_one hk _) hfrob_pos.le
            _ = frobeniusSqK P := one_mul _
      _ = (n : ℝ) * frobeniusSqK P := by
          have h1 (t : Fin n) : ∑ uh : U × (Fin t.1 → Z),
              (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).pmf uh * frobeniusSqK P =
              frobeniusSqK P := by
            rw [← Finset.sum_mul, (prefixDist proto (P.fst.prod P.snd) t.1 t.2.le).sum_one, one_mul]
          simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Elementary inequality `e^ε - 1 ≤ (e - 1) ε` for `ε ∈ (0, 1]`. -/
lemma exp_sub_one_le_e_sub_one_mul {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    Real.exp ε - 1 ≤ (Real.exp 1 - 1) * ε := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - ε by linarith) hε0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  linarith

/-- Corollary of Lemma 2 for `ε ∈ (0, 1]`: `2 / (9 (e - 1)² ε² ‖D(P)‖_F²) ≤ n`. -/
theorem subsquare_si_converse_small_eps {k l n : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k)
    {α ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z)
    (hsol : SolvesIndependenceTesting proto α)
    (P : ProbDist (Fin k × Fin k)) (hP : AlternativeK k α P) (hsub : IsUniformSubsquare l P)
    (hfrob_pos : 0 < frobeniusSqK P) :
    2 / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * frobeniusSqK P) ≤ (n : ℝ) := by
  have h1 := subsquare_si_converse hl2 hlk hε0 proto hsol P hP hsub hfrob_pos
  have hexp_pos : 0 < Real.exp ε - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hε0)
  have he_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  have hle : (Real.exp ε - 1) ^ 2 ≤ ((Real.exp 1 - 1) * ε) ^ 2 :=
    pow_le_pow_left₀ hexp_pos.le (exp_sub_one_le_e_sub_one_mul hε0.le hε1) 2
  have hden : 9 * (Real.exp ε - 1) ^ 2 * frobeniusSqK P ≤
      9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * frobeniusSqK P := by
    have : ((Real.exp 1 - 1) * ε) ^ 2 = (Real.exp 1 - 1) ^ 2 * ε ^ 2 := by ring
    nlinarith
  have hdiv : 2 / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * frobeniusSqK P) ≤
      2 / (9 * (Real.exp ε - 1) ^ 2 * frobeniusSqK P) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  exact hdiv.trans h1

/-- Universal diagonal SI converse (eq. `universal-diag-lb`):
    For every `k ≥ 2`, feasible `α`, and `ε ∈ (0, 1]`, any SI protocol needs
    `2 k / (9 (e - 1)² ε²) ≤ n`. -/
theorem universal_diag_si_converse {k n : ℕ} (hk : 2 ≤ k) {α ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {U Z : Type} [Fintype U] [Fintype Z]
    (proto : PublicCoinSIProtocol k n ε U Z)
    (hsol : SolvesIndependenceTesting proto α)
    (hdiag_alt : AlternativeK k α (uniformDiag k (by omega))) :
    2 * (k : ℝ) / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) ≤ (n : ℝ) := by
  have hkpos : 0 < k := by omega
  have hsub : IsUniformSubsquare k (uniformDiag k hkpos) := by
    refine ⟨fun i j hij => ?_, fun i => ?_, fun j => ?_⟩
    · rcases hij with hi | hj <;> omega
    · rw [uniformDiag, diagDist_fst]
      simp only [ProbDist.uniform, Fintype.card_fin, i.2, ↓reduceIte]
    · rw [uniformDiag, diagDist_snd]
      simp only [ProbDist.uniform, Fintype.card_fin, j.2, ↓reduceIte]
  have hfrob : frobeniusSqK (uniformDiag k hkpos) = 1 / (k : ℝ) - 1 / (k : ℝ) ^ 2 :=
    frobeniusSqK_uniformDiag k hkpos
  have hfrob_pos : 0 < frobeniusSqK (uniformDiag k hkpos) := by
    rw [hfrob]
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have : 1 / (k : ℝ) ^ 2 < 1 / (k : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  have hlb := subsquare_si_converse_small_eps hk le_rfl hε0 hε1 proto hsol
    (uniformDiag k hkpos) hdiag_alt hsub hfrob_pos
  have hfrob_lt : frobeniusSqK (uniformDiag k hkpos) ≤ 1 / (k : ℝ) := by
    rw [hfrob]; linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 by positivity]
  have he_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr one_pos)
  have hstep : 2 * (k : ℝ) / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) ≤
      2 / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * frobeniusSqK (uniformDiag k hkpos)) := by
    have hkR : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hkpos
    have hrew : 2 * (k : ℝ) / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) =
        2 / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * (1 / (k : ℝ))) := by
      field_simp [hkR.ne', he_pos.ne', hε0.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hfrob_lt (by positivity))
  exact hstep.trans hlb

/-- **Lemma 2 (General Alphabet Form)**: Uniform-marginal subsquare SI converse for any
    general public-coin SI `ε`-LDP protocol (arbitrary public randomness `U`, countable
    message alphabet `Z`), obtained via Remark 1 (`finite_alphabet_compression`). -/
theorem subsquare_si_converse_general {k l n : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k) {α ε : ℝ} (hε : 0 < ε)
    {U Z : Type} [MeasurableSpace U] [Countable Z]
    (proto : GeneralPublicCoinSIProtocol k n ε U Z)
    (hsol : GeneralSolvesIndependenceTesting proto α)
    (P : ProbDist (Fin k × Fin k)) (hP : AlternativeK k α P) (hsub : IsUniformSubsquare l P)
    (hfrob_pos : 0 < frobeniusSqK P) :
    2 / (9 * (Real.exp ε - 1) ^ 2 * frobeniusSqK P) ≤ (n : ℝ) := by
  obtain ⟨mU, _, proto', heq⟩ := finite_alphabet_compression (by omega : 0 < k) hε.le proto
  have hsol' : SolvesIndependenceTesting proto' α :=
    ⟨fun a b => by rw [heq]; exact hsol.1 a b, fun Q hQ => by rw [heq]; exact hsol.2 Q hQ⟩
  exact subsquare_si_converse hl2 hlk hε proto' hsol' P hP hsub hfrob_pos

/-- Corollary of Lemma 2 for `ε ∈ (0, 1]` over general `(U, Z)`. -/
theorem subsquare_si_converse_small_eps_general {k l n : ℕ} (hl2 : 2 ≤ l) (hlk : l ≤ k)
    {α ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {U Z : Type} [MeasurableSpace U] [Countable Z]
    (proto : GeneralPublicCoinSIProtocol k n ε U Z)
    (hsol : GeneralSolvesIndependenceTesting proto α)
    (P : ProbDist (Fin k × Fin k)) (hP : AlternativeK k α P) (hsub : IsUniformSubsquare l P)
    (hfrob_pos : 0 < frobeniusSqK P) :
    2 / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2 * frobeniusSqK P) ≤ (n : ℝ) := by
  obtain ⟨mU, _, proto', heq⟩ := finite_alphabet_compression (by omega : 0 < k) hε0.le proto
  have hsol' : SolvesIndependenceTesting proto' α :=
    ⟨fun a b => by rw [heq]; exact hsol.1 a b, fun Q hQ => by rw [heq]; exact hsol.2 Q hQ⟩
  exact subsquare_si_converse_small_eps hl2 hlk hε0 hε1 proto' hsol' P hP hsub hfrob_pos

/-- Universal diagonal SI converse over general `(U, Z)`. -/
theorem universal_diag_si_converse_general {k n : ℕ} (hk : 2 ≤ k) {α ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {U Z : Type} [MeasurableSpace U] [Countable Z]
    (proto : GeneralPublicCoinSIProtocol k n ε U Z)
    (hsol : GeneralSolvesIndependenceTesting proto α)
    (hdiag_alt : AlternativeK k α (uniformDiag k (by omega))) :
    2 * (k : ℝ) / (9 * (Real.exp 1 - 1) ^ 2 * ε ^ 2) ≤ (n : ℝ) := by
  obtain ⟨mU, _, proto', heq⟩ := finite_alphabet_compression (by omega : 0 < k) hε0.le proto
  have hsol' : SolvesIndependenceTesting proto' α :=
    ⟨fun a b => by rw [heq]; exact hsol.1 a b, fun Q hQ => by rw [heq]; exact hsol.2 Q hQ⟩
  exact universal_diag_si_converse hk hε0 hε1 proto' hsol' hdiag_alt

end InfoTheory.PaperProofs.LdpIndependenceInteractivity

