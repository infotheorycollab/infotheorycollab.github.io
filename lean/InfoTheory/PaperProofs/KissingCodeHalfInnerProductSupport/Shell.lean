import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.Defs
import Mathlib.Algebra.Order.Chebyshev

/-!
# Shell inequalities (Lemmas 1, 2, 3)

Everything is stated in an arbitrary finite-dimensional real inner product space `E` with
`d = finrank ℝ E`; for `E = ℝ^d` this is the setting of the paper.
-/

open scoped RealInnerProductSpace
open Finset

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem sum4_comm {α ι : Type*} (X : Finset α) (I : Finset ι) (F : α → α → ι → ι → ℝ) :
    ∑ x ∈ X, ∑ y ∈ X, ∑ i ∈ I, ∑ j ∈ I, F x y i j =
      ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ X, ∑ y ∈ X, F x y i j :=
  calc ∑ x ∈ X, ∑ y ∈ X, ∑ i ∈ I, ∑ j ∈ I, F x y i j
      = ∑ x ∈ X, ∑ i ∈ I, ∑ y ∈ X, ∑ j ∈ I, F x y i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ x ∈ X, ∑ y ∈ X, ∑ j ∈ I, F x y i j := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ x ∈ X, ∑ j ∈ I, ∑ y ∈ X, F x y i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ X, ∑ y ∈ X, F x y i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem inner_expand [FiniteDimensional ℝ E] (x y : E) :
    ⟪x, y⟫ = ∑ i, ⟪x, stdOrthonormalBasis ℝ E i⟫ * ⟪y, stdOrthonormalBasis ℝ E i⟫ :=
  ((stdOrthonormalBasis ℝ E).sum_inner_mul_inner x y).symm.trans
    (Finset.sum_congr rfl fun i _ => by rw [real_inner_comm (stdOrthonormalBasis ℝ E i) y])

theorem inner_sq_expand [FiniteDimensional ℝ E] (x y : E) :
    ⟪x, y⟫ ^ 2 = ∑ i, ∑ j,
      (⟪x, stdOrthonormalBasis ℝ E i⟫ * ⟪x, stdOrthonormalBasis ℝ E j⟫) *
        (⟪y, stdOrthonormalBasis ℝ E i⟫ * ⟪y, stdOrthonormalBasis ℝ E j⟫) := by
  rw [inner_expand x y, sq, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Frame-potential inequality (2): `(∑ ⟪x,x⟫)² ≤ d ∑_{x,y} ⟪x,y⟫²`. -/
theorem frame_potential [FiniteDimensional ℝ E] {α : Type*} (X : Finset α) (f : α → E) :
    (∑ a ∈ X, ⟪f a, f a⟫) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * ∑ a ∈ X, ∑ c ∈ X, ⟪f a, f c⟫ ^ 2 := by
  set b := stdOrthonormalBasis ℝ E
  have h1 : ∑ a ∈ X, ∑ c ∈ X, ⟪f a, f c⟫ ^ 2 =
      ∑ i, ∑ j, (∑ a ∈ X, ⟪f a, b i⟫ * ⟪f a, b j⟫) ^ 2 := by
    calc ∑ a ∈ X, ∑ c ∈ X, ⟪f a, f c⟫ ^ 2
        = ∑ a ∈ X, ∑ c ∈ X, ∑ i, ∑ j,
            (⟪f a, b i⟫ * ⟪f a, b j⟫) * (⟪f c, b i⟫ * ⟪f c, b j⟫) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => inner_sq_expand _ _
      _ = ∑ i, ∑ j, ∑ a ∈ X, ∑ c ∈ X,
            (⟪f a, b i⟫ * ⟪f a, b j⟫) * (⟪f c, b i⟫ * ⟪f c, b j⟫) := sum4_comm _ _ _
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [sq, Finset.sum_mul_sum]
  have h2 : ∑ i, (∑ a ∈ X, ⟪f a, b i⟫ * ⟪f a, b i⟫) ^ 2 ≤
      ∑ i, ∑ j, (∑ a ∈ X, ⟪f a, b i⟫ * ⟪f a, b j⟫) ^ 2 :=
    Finset.sum_le_sum fun i _ =>
      Finset.single_le_sum (f := fun j => (∑ a ∈ X, ⟪f a, b i⟫ * ⟪f a, b j⟫) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin (Module.finrank ℝ E))))
    (f := fun i => ∑ a ∈ X, ⟪f a, b i⟫ * ⟪f a, b i⟫)
  rw [Finset.card_univ, Fintype.card_fin] at h3
  have h4 : ∑ i, ∑ a ∈ X, ⟪f a, b i⟫ * ⟪f a, b i⟫ = ∑ a ∈ X, ⟪f a, f a⟫ := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => (inner_expand (f a) (f a)).symm
  rw [h4] at h3
  rw [h1]
  calc _ ≤ _ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

/-- Cubic positivity: `∑_{x,y} ⟪x,y⟫³ ≥ 0` (the cubic tensor sum is a squared norm). -/
theorem cubic_nonneg [FiniteDimensional ℝ E] {α : Type*} (X : Finset α) (f : α → E) :
    0 ≤ ∑ a ∈ X, ∑ c ∈ X, ⟪f a, f c⟫ ^ 3 := by
  set b := stdOrthonormalBasis ℝ E
  set g : α → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a i j => ⟪f a, b i⟫ * ⟪f a, b j⟫ with hg
  have h1 : ∑ a ∈ X, ∑ c ∈ X, ⟪f a, f c⟫ ^ 3 =
      ∑ i, ∑ j, ⟪∑ a ∈ X, g a i j • f a, ∑ c ∈ X, g c i j • f c⟫ := by
    calc ∑ a ∈ X, ∑ c ∈ X, ⟪f a, f c⟫ ^ 3
        = ∑ a ∈ X, ∑ c ∈ X, ∑ i, ∑ j, g a i j * g c i j * ⟪f a, f c⟫ := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => ?_
          rw [pow_succ, inner_sq_expand (f a) (f c), Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
      _ = ∑ i, ∑ j, ∑ a ∈ X, ∑ c ∈ X, g a i j * g c i j * ⟪f a, f c⟫ := sum4_comm _ _ _
      _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [inner_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [real_inner_smul_left, real_inner_smul_right]; ring
  rw [h1]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => real_inner_self_nonneg

theorem sum_inner_nonneg {α : Type*} (X : Finset α) (f : α → E) :
    0 ≤ ∑ a ∈ X, ∑ c ∈ X, ⟪f a, f c⟫ := by
  have : ∑ a ∈ X, ∑ c ∈ X, ⟪f a, f c⟫ = ⟪∑ a ∈ X, f a, ∑ c ∈ X, f c⟫ := by
    rw [sum_inner]; exact Finset.sum_congr rfl fun a _ => (inner_sum _ _ _).symm
  rw [this]; exact real_inner_self_nonneg

theorem ip_self_of_norm {x : E} (h : ‖x‖ = 1) : ⟪x, x⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, h]; norm_num

/-- **Lemma 1 (degree-two shell inequality).** Let `x₁,…,x_m` be unit vectors in a
`d`-dimensional real inner product space with `⟪x_i,x_j⟫ ∈ [-1,0] ∪ {s}` for `i ≠ j`, `s ≥ 0`,
and suppose every `x_i` has at most `Δ` indices `j ≠ i` with `⟪x_i,x_j⟫ = s`. Then
`m ≤ d (2 + s(1+s)Δ)`. -/
theorem deg2_shell [FiniteDimensional ℝ E] {m : ℕ} (x : Fin m → E) {s : ℝ} (hs : 0 ≤ s)
    (Δ : ℕ) (hunit : ∀ i, ‖x i‖ = 1) (hL : ∀ i j, i ≠ j → ⟪x i, x j⟫ ∈ Lob s)
    (hdeg : ∀ i, (Finset.univ.filter fun j => j ≠ i ∧ ⟪x i, x j⟫ = s).card ≤ Δ) :
    (m : ℝ) ≤ Module.finrank ℝ E * (2 + s * (1 + s) * Δ) := by
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ)
  set c : ℝ := 2 + s * (1 + s) * Δ
  have hc : 0 ≤ c := by positivity
  have hd : 0 ≤ d := Nat.cast_nonneg _
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm; simp only [Nat.cast_zero]; positivity
  have hfp := frame_potential (Finset.univ : Finset (Fin m)) x
  have hdiag : ∑ a : Fin m, ⟪x a, x a⟫ = m := by
    rw [Finset.sum_congr rfl fun a _ => ip_self_of_norm (hunit a)]; simp
  rw [hdiag] at hfp
  have hlin := sum_inner_nonneg (Finset.univ : Finset (Fin m)) x
  have hrow : ∀ i, ∑ j, (⟪x i, x j⟫ ^ 2 + ⟪x i, x j⟫) ≤ c := by
    intro i
    have hpt : ∀ j, ⟪x i, x j⟫ ^ 2 + ⟪x i, x j⟫ ≤ (if j = i then 2 else 0) +
        (if j ≠ i ∧ ⟪x i, x j⟫ = s then s * (1 + s) else 0) := by
      intro j
      by_cases hji : j = i
      · subst hji; rw [ip_self_of_norm (hunit j)]; simp; norm_num
      · rw [if_neg hji, zero_add]
        by_cases hts : ⟪x i, x j⟫ = s
        · rw [if_pos ⟨hji, hts⟩, hts]; nlinarith
        · rw [if_neg (fun h => hts h.2)]
          rcases hL i j (Ne.symm hji) with ⟨h1, h2⟩ | h
          · nlinarith
          · exact absurd h hts
    calc ∑ j, (⟪x i, x j⟫ ^ 2 + ⟪x i, x j⟫)
        ≤ ∑ j, ((if j = i then (2 : ℝ) else 0) +
            (if j ≠ i ∧ ⟪x i, x j⟫ = s then s * (1 + s) else 0)) :=
          Finset.sum_le_sum fun j _ => hpt j
      _ = 2 + s * (1 + s) *
            (Finset.univ.filter fun j => j ≠ i ∧ ⟪x i, x j⟫ = s).card := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
            Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ c := by
          have := hdeg i
          have : ((Finset.univ.filter fun j => j ≠ i ∧ ⟪x i, x j⟫ = s).card : ℝ) ≤ Δ := by
            exact_mod_cast this
          have hss : 0 ≤ s * (1 + s) := by positivity
          simp only [c]; nlinarith
  have htot : ∑ a : Fin m, ∑ b : Fin m, ⟪x a, x b⟫ ^ 2 ≤ m * c := by
    have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have hsplit : ∑ i : Fin m, ∑ j, (⟪x i, x j⟫ ^ 2 + ⟪x i, x j⟫) =
        ∑ a : Fin m, ∑ b : Fin m, ⟪x a, x b⟫ ^ 2 + ∑ a : Fin m, ∑ b : Fin m, ⟪x a, x b⟫ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    linarith
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have : (m : ℝ) * m ≤ (m : ℝ) * (d * c) := by
    nlinarith [mul_le_mul_of_nonneg_left htot hd]
  exact le_of_mul_le_mul_left this hmpos

/-! ### Lemma 2: shell projection -/

/-- The shell projection `π_{x,s}(y) = (y - s x)/√(1-s²)`. -/
noncomputable def shellProj (s : ℝ) (x y : E) : E := (Real.sqrt (1 - s ^ 2))⁻¹ • (y - s • x)

theorem shellProj_inner {s : ℝ} {x y z : E} (hs : s ^ 2 < 1) (hx : ⟪x, x⟫ = 1)
    (hy : ⟪x, y⟫ = s) (hz : ⟪x, z⟫ = s) :
    ⟪shellProj s x y, shellProj s x z⟫ = (⟪y, z⟫ - s ^ 2) / (1 - s ^ 2) := by
  have hpos : 0 < 1 - s ^ 2 := by linarith
  have hsq : (Real.sqrt (1 - s ^ 2))⁻¹ * (Real.sqrt (1 - s ^ 2))⁻¹ = (1 - s ^ 2)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hpos.le]
  have hcore : ⟪y - s • x, z - s • x⟫ = ⟪y, z⟫ - s ^ 2 := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm x y, hy, hz, hx]; ring
  unfold shellProj
  rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, hsq, hcore, div_eq_inv_mul]

/-- **Lemma 2 (shell projection).** For a unit vector `x`, `s ∈ [0,1)` and unit vectors `y, z`
with `⟪x,y⟫ = ⟪x,z⟫ = s`: (1) `π(y)` is a unit vector orthogonal to `x`, and `π` is injective;
(2) `⟪π y, π z⟫ = (⟪y,z⟫ - s²)/(1-s²)`; (3) if `⟪y,z⟫ ≤ 0` then
`⟪π y, π z⟫ ≤ -s²/(1-s²)`, and if `⟪y,z⟫ = s` then `⟪π y, π z⟫ = s/(1+s)`. -/
theorem shell_projection {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) {x : E} (hx : ‖x‖ = 1) :
    (∀ y : E, ‖y‖ = 1 → ⟪x, y⟫ = s → ‖shellProj s x y‖ = 1 ∧ ⟪shellProj s x y, x⟫ = 0) ∧
    Function.Injective (shellProj s x) ∧
    (∀ y z : E, ⟪x, y⟫ = s → ⟪x, z⟫ = s →
      ⟪shellProj s x y, shellProj s x z⟫ = (⟪y, z⟫ - s ^ 2) / (1 - s ^ 2)) ∧
    (∀ y z : E, ⟪x, y⟫ = s → ⟪x, z⟫ = s → ⟪y, z⟫ ≤ 0 →
      ⟪shellProj s x y, shellProj s x z⟫ ≤ -(s ^ 2 / (1 - s ^ 2))) ∧
    (∀ y z : E, ⟪x, y⟫ = s → ⟪x, z⟫ = s → ⟪y, z⟫ = s →
      ⟪shellProj s x y, shellProj s x z⟫ = s / (1 + s)) := by
  have hx1 : ⟪x, x⟫ = 1 := ip_self_of_norm hx
  have hs2 : s ^ 2 < 1 := by nlinarith
  have hpos : 0 < 1 - s ^ 2 := by linarith
  refine ⟨fun y hy hxy => ⟨?_, ?_⟩, ?_, fun y z hy hz => shellProj_inner hs2 hx1 hy hz,
    fun y z hy hz hyz => ?_, fun y z hy hz hyz => ?_⟩
  · have h := shellProj_inner hs2 hx1 hxy hxy
    rw [ip_self_of_norm hy, div_self hpos.ne'] at h
    have : ‖shellProj s x y‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq]; exact h
    have hn := norm_nonneg (shellProj s x y)
    nlinarith
  · unfold shellProj
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hx1, real_inner_comm, hxy]
    ring
  · intro y z h
    unfold shellProj at h
    have hne : (Real.sqrt (1 - s ^ 2))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpos).ne'
    exact sub_left_injective (smul_right_injective E hne h)
  · rw [shellProj_inner hs2 hx1 hy hz, div_le_iff₀ hpos]
    have : -(s ^ 2 / (1 - s ^ 2)) * (1 - s ^ 2) = -s ^ 2 := by field_simp
    rw [this]; linarith
  · rw [shellProj_inner hs2 hx1 hy hz, hyz]
    have h1 : (1 + s) ≠ 0 := by linarith
    field_simp
    ring

/-! ### Lemma 3: cubic shell inequality -/

/-- The cubic `F_s(t) = t(t+s)²/(2s)`. -/
noncomputable def Fs (s t : ℝ) : ℝ := t * (t + s) ^ 2 / (2 * s)

/-- **Lemma 3 (cubic shell inequality), exact form (7).** For a finite `[-1,0] ∪ {s}`-code `C`
(`0 < s < 1`) in a `d`-dimensional space with `m` points and `U` unpaired points,
`m² ≤ d (2m + 2s² ∑_x |N_s(x)| + (1-s)²/(2s) U)`. -/
theorem cubic_shell [FiniteDimensional ℝ E] [DecidableEq E] {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {C : Finset E} (hC : IsSphCode (Lob s) C) :
    (C.card : ℝ) ^ 2 ≤ Module.finrank ℝ E *
      (2 * C.card + 2 * s ^ 2 * ∑ x ∈ C, ((shell s C x).card : ℝ) +
        (1 - s) ^ 2 / (2 * s) * unpaired C) := by
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hfp := frame_potential C id
  have hdiag : ∑ a ∈ C, ⟪id a, id a⟫ = C.card := by
    simp only [id]; rw [Finset.sum_congr rfl fun a ha => hC.ip_self ha]; simp
  rw [hdiag] at hfp
  have hcub := cubic_nonneg C id
  have hlin := sum_inner_nonneg C id
  simp only [id] at hfp hcub hlin
  -- lower bound: `∑ ⟪⟫² ≤ ∑ F_s(⟪⟫)`
  have hlow : ∑ a ∈ C, ∑ c ∈ C, ⟪a, c⟫ ^ 2 ≤ ∑ a ∈ C, ∑ c ∈ C, Fs s ⟪a, c⟫ := by
    have hF : ∀ t : ℝ, Fs s t = t ^ 3 / (2 * s) + t ^ 2 + s / 2 * t := fun t => by
      unfold Fs; field_simp; ring
    have : ∑ a ∈ C, ∑ c ∈ C, Fs s ⟪a, c⟫ = (∑ a ∈ C, ∑ c ∈ C, ⟪a, c⟫ ^ 3) / (2 * s) +
        ∑ a ∈ C, ∑ c ∈ C, ⟪a, c⟫ ^ 2 + s / 2 * ∑ a ∈ C, ∑ c ∈ C, ⟪a, c⟫ := by
      simp only [hF, Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
    rw [this]
    have : 0 ≤ (∑ a ∈ C, ∑ c ∈ C, ⟪a, c⟫ ^ 3) / (2 * s) := by positivity
    have : 0 ≤ s / 2 * ∑ a ∈ C, ∑ c ∈ C, ⟪a, c⟫ := by positivity
    linarith
  -- upper bound, row by row
  have hrow : ∀ x ∈ C, ∑ y ∈ C, Fs s ⟪x, y⟫ ≤ Fs s 1 + Fs s s * (shell s C x).card +
      (if -x ∈ C then Fs s (-1) else 0) := by
    intro x hx
    have hx1 := hC.ip_self hx
    have hpt : ∀ y ∈ C, Fs s ⟪x, y⟫ ≤ (if y = x then Fs s 1 else 0) +
        (if ⟪x, y⟫ = s then Fs s s else 0) + (if y = -x then Fs s (-1) else 0) := by
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        have hne : y ≠ -y := by
          intro h
          have : ⟪y, y⟫ = -⟪y, y⟫ := by nth_rewrite 2 [h]; rw [inner_neg_right]
          rw [hx1] at this; norm_num at this
        rw [if_pos rfl, if_neg (by rw [hx1]; exact (ne_of_lt hs1).symm), if_neg hne, hx1]
        simp
      rw [if_neg hyx, zero_add]
      by_cases hneg : y = -x
      · subst hneg
        have : ⟪x, -x⟫ = -1 := by rw [inner_neg_right, hx1]
        rw [this, if_neg (by linarith), if_pos rfl, zero_add]
      rw [if_neg hneg, add_zero]
      by_cases hts : ⟪x, y⟫ = s
      · rw [if_pos hts, hts]
      rw [if_neg hts]
      rcases hC.2 x hx y hy (Ne.symm hyx) with ⟨h1, h2⟩ | h
      · unfold Fs
        have : ⟪x, y⟫ * (⟪x, y⟫ + s) ^ 2 ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg _)
        exact div_nonpos_of_nonpos_of_nonneg this (by positivity)
      · exact absurd h hts
    calc ∑ y ∈ C, Fs s ⟪x, y⟫
        ≤ ∑ y ∈ C, ((if y = x then Fs s 1 else 0) +
            (if ⟪x, y⟫ = s then Fs s s else 0) + (if y = -x then Fs s (-1) else 0)) :=
          Finset.sum_le_sum hpt
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hx,
            Finset.sum_ite_eq', Finset.sum_ite, Finset.sum_const_zero, add_zero,
            Finset.sum_const, nsmul_eq_mul, shell]
          ring
  have htot := Finset.sum_le_sum hrow
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul] at htot
  have hU : ((C.filter fun x => -x ∈ C).card : ℝ) = C.card - unpaired C := by
    unfold unpaired
    have := Finset.card_filter_add_card_filter_not (s := C) (fun x => -x ∈ C)
    rw [← this]; push_cast; ring
  rw [hU] at htot
  have hF1 : Fs s 1 = (1 + s) ^ 2 / (2 * s) := by unfold Fs; ring
  have hFs : Fs s s = 2 * s ^ 2 := by unfold Fs; field_simp; ring
  have hFm : Fs s (-1) = -((1 - s) ^ 2 / (2 * s)) := by unfold Fs; field_simp; ring
  rw [hF1, hFs, hFm] at htot
  have key : (1 + s) ^ 2 / (2 * s) * C.card + 2 * s ^ 2 * ∑ x ∈ C, ((shell s C x).card : ℝ) +
      (C.card - unpaired C) * -((1 - s) ^ 2 / (2 * s)) =
      2 * C.card + 2 * s ^ 2 * ∑ x ∈ C, ((shell s C x).card : ℝ) +
        (1 - s) ^ 2 / (2 * s) * unpaired C := by
    field_simp; ring
  calc (C.card : ℝ) ^ 2 ≤ d * ∑ a ∈ C, ∑ c ∈ C, ⟪a, c⟫ ^ 2 := hfp
    _ ≤ d * ∑ a ∈ C, ∑ c ∈ C, Fs s ⟪a, c⟫ := mul_le_mul_of_nonneg_left hlow hd
    _ ≤ d * _ := mul_le_mul_of_nonneg_left htot hd
    _ = _ := by rw [← key]; ring

/-- **Lemma 3, consequences (8).** If every `s`-shell has at most `Δ` points then
`m ≤ d((1+s)²/(2s) + 2s²Δ)`, and `m ≤ d(2 + 2s²Δ)` if `C` is antipodal. -/
theorem cubic_shell_bound [FiniteDimensional ℝ E] [DecidableEq E] {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {C : Finset E} (hC : IsSphCode (Lob s) C) (Δ : ℕ)
    (hΔ : ∀ x ∈ C, (shell s C x).card ≤ Δ) :
    (C.card : ℝ) ≤ Module.finrank ℝ E * ((1 + s) ^ 2 / (2 * s) + 2 * s ^ 2 * Δ) ∧
      (unpaired C = 0 → (C.card : ℝ) ≤ Module.finrank ℝ E * (2 + 2 * s ^ 2 * Δ)) := by
  have hmain := cubic_shell hs0 hs1 hC
  set d : ℝ := ((Module.finrank ℝ E : ℕ) : ℝ)
  set m : ℝ := ((C.card : ℕ) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hsum : ∑ x ∈ C, ((shell s C x).card : ℝ) ≤ m * Δ := by
    have := Finset.sum_le_sum fun x hx => (Nat.cast_le (α := ℝ)).2 (hΔ x hx)
    rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
  have hUle : (unpaired C : ℝ) ≤ m := by
    have := Finset.card_filter_le C (fun x => -x ∉ C)
    simp only [m]; unfold unpaired; exact_mod_cast this
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hc1 : 0 ≤ (1 - s) ^ 2 / (2 * s) := by positivity
  have hs2 : 0 ≤ 2 * s ^ 2 := by positivity
  rcases hm0.eq_or_lt with h0 | hpos
  · refine ⟨?_, fun _ => ?_⟩ <;> rw [← h0] <;> positivity
  constructor
  · have h1 : 2 * m + 2 * s ^ 2 * ∑ x ∈ C, ((shell s C x).card : ℝ) +
        (1 - s) ^ 2 / (2 * s) * unpaired C ≤ m * ((1 + s) ^ 2 / (2 * s) + 2 * s ^ 2 * Δ) := by
      have e : (1 + s) ^ 2 / (2 * s) = 2 + (1 - s) ^ 2 / (2 * s) := by field_simp; ring
      rw [e]
      nlinarith [mul_le_mul_of_nonneg_left hsum hs2, mul_le_mul_of_nonneg_left hUle hc1]
    have : m * m ≤ m * (d * ((1 + s) ^ 2 / (2 * s) + 2 * s ^ 2 * Δ)) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hd]
    exact le_of_mul_le_mul_left this hpos
  · intro hU
    rw [hU, Nat.cast_zero, mul_zero, add_zero] at hmain
    have h1 : 2 * m + 2 * s ^ 2 * ∑ x ∈ C, ((shell s C x).card : ℝ) ≤ m * (2 + 2 * s ^ 2 * Δ) := by
      nlinarith [mul_le_mul_of_nonneg_left hsum hs2]
    have : m * m ≤ m * (d * (2 + 2 * s ^ 2 * Δ)) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 hd]
    exact le_of_mul_le_mul_left this hpos

/-- **Equation (10)** (`s = 1/2`): with `K = 4(d-2)` and `D = ∑_x (K - |N(x)|)`,
`m² ≤ d ((2d-2) m + (U - 2D)/4)`. -/
theorem cubic_half [FiniteDimensional ℝ E] [DecidableEq E] {C : Finset E}
    (hC : IsSphCode (Lob (1 / 2)) C) :
    (C.card : ℝ) ^ 2 ≤ Module.finrank ℝ E *
      ((2 * Module.finrank ℝ E - 2) * C.card +
        (unpaired C - 2 * ∑ x ∈ C, (4 * ((Module.finrank ℝ E : ℝ) - 2) -
          (shell (1 / 2) C x).card)) / 4) := by
  have h := cubic_shell (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hC
  have e : 2 * (C.card : ℝ) + 2 * (1 / 2) ^ 2 * ∑ x ∈ C, ((shell (1 / 2) C x).card : ℝ) +
      (1 - 1 / 2) ^ 2 / (2 * (1 / 2)) * unpaired C =
      (2 * Module.finrank ℝ E - 2) * C.card +
        (unpaired C - 2 * ∑ x ∈ C, (4 * ((Module.finrank ℝ E : ℝ) - 2) -
          (shell (1 / 2) C x).card)) / 4 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
  rw [e] at h; exact h

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
