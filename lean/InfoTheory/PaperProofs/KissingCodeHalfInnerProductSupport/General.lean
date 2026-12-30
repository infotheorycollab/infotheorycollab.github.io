import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.LowDim
import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.CitedInputs

/-!
# Theorem 4(2) and 4(3): general obtuse-plus-acute codes

Both parts combine this paper's shell inequalities with results of [BDKS18], which enter as the
explicit hypotheses `BDKS_Thm31` and `BDKS_Thm14` (see `CitedInputs`).
-/

open scoped RealInnerProductSpace
open Finset Module

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tt_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ t * (1 + t) :=
  mul_nonneg ht.le (by linarith)

/-- Lemma 3 (8) with a real degree bound `Δ ≥ 0`. -/
theorem cubic_shell_bound_real [FiniteDimensional ℝ E] [DecidableEq E] {s : ℝ} (hs0 : 0 < s)
    (hs1 : s < 1) {C : Finset E} (hC : IsSphCode (Lob s) C) {Δ : ℝ} (hΔ0 : 0 ≤ Δ)
    (hΔ : ∀ x ∈ C, ((shell s C x).card : ℝ) ≤ Δ) :
    (C.card : ℝ) ≤ finrank ℝ E * ((1 + s) ^ 2 / (2 * s) + 2 * s ^ 2 * Δ) := by
  have hmain := cubic_shell hs0 hs1 hC
  set d : ℝ := ((finrank ℝ E : ℕ) : ℝ)
  set m : ℝ := ((C.card : ℕ) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hsum : ∑ x ∈ C, ((shell s C x).card : ℝ) ≤ m * Δ := by
    have := Finset.sum_le_sum hΔ
    rw [Finset.sum_const, nsmul_eq_mul] at this; exact this
  have hUle : (unpaired C : ℝ) ≤ m := by
    have := Finset.card_filter_le C (fun x => -x ∉ C)
    simp only [m]; unfold unpaired; exact_mod_cast this
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hc1 : 0 ≤ (1 - s) ^ 2 / (2 * s) := by positivity
  have hs2 : 0 ≤ 2 * s ^ 2 := by positivity
  rcases hm0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  have h1 : 2 * m + 2 * s ^ 2 * ∑ x ∈ C, ((shell s C x).card : ℝ) +
      (1 - s) ^ 2 / (2 * s) * unpaired C ≤ m * ((1 + s) ^ 2 / (2 * s) + 2 * s ^ 2 * Δ) := by
    have e : (1 + s) ^ 2 / (2 * s) = 2 + (1 - s) ^ 2 / (2 * s) := by field_simp; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hsum hs2, mul_le_mul_of_nonneg_left hUle hc1]
  have : m * m ≤ m * (d * ((1 + s) ^ 2 / (2 * s) + 2 * s ^ 2 * Δ)) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 hd]
  exact le_of_mul_le_mul_left this hpos

/-- A spherical code inside a subspace `W` of dimension `n` is isometric to one in `ℝ^n`. -/
theorem code_transfer [FiniteDimensional ℝ E] [DecidableEq E] {L : Set ℝ} {S : Finset E}
    (W : Submodule ℝ E) (hSW : ∀ v ∈ S, v ∈ W) (hS : IsSphCode L S) {n : ℕ}
    (hn : finrank ℝ W = n) :
    ∃ V : Finset (EuclideanSpace ℝ (Fin n)), IsSphCode L V ∧ V.card = S.card := by
  classical
  let b := (stdOrthonormalBasis ℝ W).reindex (finCongr hn)
  refine ⟨(S.subtype (· ∈ W)).image b.repr, ⟨?_, ?_⟩, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [LinearIsometryEquiv.norm_map]
    exact hS.1 _ (Finset.mem_subtype.1 hu)
  · intro v hv w hw hvw
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.1 hw
    rw [LinearIsometryEquiv.inner_map_map, Submodule.coe_inner]
    exact hS.2 _ (Finset.mem_subtype.1 hu) _ (Finset.mem_subtype.1 hu')
      (fun h => hvw (by rw [Subtype.ext h]))
  · rw [Finset.card_image_of_injective _ b.repr.injective, Finset.card_subtype,
      Finset.filter_true_of_mem hSW]

/-- The projected `s`-shell is a spherical code in `ℝ^{d-1}` whose inner products are the images
`(t - s²)/(1 - s²) ≥ -1` of the original ones. -/
theorem proj_shell [DecidableEq E] [FiniteDimensional ℝ E] {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1)
    {L : Set ℝ} {C : Finset E} (hC : IsSphCode L C) {x : E} (hx : x ∈ C) (L' : Set ℝ)
    (hL' : ∀ t ∈ L, -1 ≤ (t - s ^ 2) / (1 - s ^ 2) → (t - s ^ 2) / (1 - s ^ 2) ∈ L') :
    ∃ V : Finset (EuclideanSpace ℝ (Fin (finrank ℝ E - 1))), IsSphCode L' V ∧
      V.card = (shell s C x).card := by
  obtain ⟨hunit, hinj, hip, -, -⟩ := shell_projection hs0 hs1 (hC.1 x hx)
  set S := (shell s C x).image (shellProj s x)
  have hSW : ∀ v ∈ S, v ∈ (ℝ ∙ x)ᗮ := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact (hunit y (hC.1 y (mem_shell.1 hy).1) (mem_shell.1 hy).2).2
  have hS : IsSphCode L' S := by
    constructor
    · intro v hv
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      exact (hunit y (hC.1 y (mem_shell.1 hy).1) (mem_shell.1 hy).2).1
    · intro v hv w hw hvw
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
      have hyz : y ≠ z := fun h => hvw (by rw [h])
      have hu1 := (hunit y (hC.1 y (mem_shell.1 hy).1) (mem_shell.1 hy).2).1
      have hu2 := (hunit z (hC.1 z (mem_shell.1 hz).1) (mem_shell.1 hz).2).1
      have hcs := abs_real_inner_le_norm (shellProj s x y) (shellProj s x z)
      rw [hu1, hu2, mul_one, hip y z (mem_shell.1 hy).2 (mem_shell.1 hz).2] at hcs
      rw [hip y z (mem_shell.1 hy).2 (mem_shell.1 hz).2]
      exact hL' _ (hC.2 y (mem_shell.1 hy).1 z (mem_shell.1 hz).1 hyz)
        (neg_le_of_abs_le hcs)
  obtain ⟨V, hV, hVc⟩ := code_transfer _ hSW hS (finrank_orth_x (hC.ne_zero hx))
  exact ⟨V, hV, by rw [hVc, Finset.card_image_of_injective _ hinj]⟩

/-- **Theorem 4(2) (general single-acute regime).** Assuming [BDKS18, Thm. 3.1]: for every fixed
`s ∈ (0, 1/√2]`, `N(d; [-1,0] ∪ {s}) ≤ (4s + o(1)) d²`. -/
theorem general_acute (hB : BDKS_Thm31) {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / Real.sqrt 2)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∀ C : Finset (EuclideanSpace ℝ (Fin d)),
      IsSphCode (Lob s) C → (C.card : ℝ) ≤ (4 * s + ε) * (d : ℝ) ^ 2 := by
  have hs2 : s ^ 2 ≤ 1 / 2 := by
    have h := mul_le_mul hs hs hs0.le (by positivity)
    have e : 1 / Real.sqrt 2 * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
    rw [e] at h; nlinarith
  have hs1 : s < 1 := by nlinarith
  have hq : 0 < 1 - s ^ 2 := by nlinarith
  set α := s / (1 + s) with hα
  set β := s ^ 2 / (1 - s ^ 2) with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β ≤ 1 := by rw [hβ, div_le_one hq]; linarith
  have hα0 : 0 ≤ α := by positivity
  have hα1 : -1 ≤ α := by linarith
  have hα2 : α < 1 := by rw [hα, div_lt_one (by linarith)]; linarith
  have hratio : max (α / β) 0 = (1 - s) / s := by
    have e : α / β = (1 - s) / s := by
      rw [hα, hβ]; field_simp; ring
    rw [e]; exact max_eq_left (div_nonneg (by linarith) hs0.le)
  set ε1 := ε / (4 * s ^ 2) with hε1
  have hε1p : 0 < ε1 := by positivity
  obtain ⟨n₀, hn₀⟩ := hB α β hβ0 hβ1 hα1 hα2 ε1 hε1p
  set K : ℕ := ⌈(1 + s) ^ 2 / (s * ε)⌉₊
  refine ⟨n₀ + K + 1, fun d hd C hC => ?_⟩
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  set Δ : ℝ := (2 * (1 + max (α / β) 0) + ε1) * ((d : ℝ) - 1)
  have hΔ0 : 0 ≤ Δ := by
    apply mul_nonneg _ (by linarith)
    have := le_max_right (α / β) 0; positivity
  have hshell : ∀ x ∈ C, ((shell s C x).card : ℝ) ≤ Δ := by
    intro x hx
    obtain ⟨V, hV, hVc⟩ := proj_shell hs0.le hs1 hC hx (Set.Icc (-1) (-β) ∪ {α}) (by
      intro t ht h1
      rcases ht with ⟨ht1, ht2⟩ | ht
      · left
        refine ⟨h1, ?_⟩
        rw [hβ, div_le_iff₀ hq]
        have : -(s ^ 2 / (1 - s ^ 2)) * (1 - s ^ 2) = -s ^ 2 := by field_simp
        rw [this]; linarith
      · right
        rw [Set.mem_singleton_iff.1 ht, Set.mem_singleton_iff, hα]
        have h1s : (1 + s) ≠ 0 := by linarith
        have h2s : (1 - s ^ 2) ≠ 0 := hq.ne'
        rw [div_eq_div_iff h2s h1s]; ring)
    have hb := hn₀ (finrank ℝ (EuclideanSpace ℝ (Fin d)) - 1) (by rw [hfin]; omega) V hV
    rw [hVc] at hb
    rw [hfin, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hb
    exact hb
  have hcub := cubic_shell_bound_real hs0 hs1 hC hΔ0 hshell
  rw [hfin] at hcub
  have hK : (1 + s) ^ 2 / (s * ε) ≤ d := by
    have h1 := Nat.le_ceil ((1 + s) ^ 2 / (s * ε))
    have h2 : (K : ℝ) ≤ d := by exact_mod_cast (show K ≤ d by omega)
    linarith
  have hK' : (1 + s) ^ 2 ≤ s * ε * d := by
    have := (div_le_iff₀ (by positivity : 0 < s * ε)).1 hK; linarith
  have hfirst : (1 + s) ^ 2 / (2 * s) ≤ ε / 2 * d := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have e2 : 2 * s ^ 2 * (2 * (1 + max (α / β) 0) + ε1) = 4 * s + ε / 2 := by
    rw [hratio, hε1]; field_simp; ring
  have hd0 : (0 : ℝ) ≤ d := by linarith
  calc (C.card : ℝ) ≤ d * ((1 + s) ^ 2 / (2 * s) + 2 * s ^ 2 * Δ) := hcub
    _ = d * ((1 + s) ^ 2 / (2 * s)) + (4 * s + ε / 2) * (d * ((d : ℝ) - 1)) := by
        simp only [Δ]; rw [← e2]; ring
    _ ≤ d * (ε / 2 * d) + (4 * s + ε / 2) * (d * d) := by
        have a1 := mul_le_mul_of_nonneg_left hfirst hd0
        have a2 : (4 * s + ε / 2) * (d * ((d : ℝ) - 1)) ≤ (4 * s + ε / 2) * (d * d) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        linarith
    _ = (4 * s + ε) * (d : ℝ) ^ 2 := by ring

/-- Equation (5): the degree-two inequality for several acute values `S₊ ⊂ (0,1)`. -/
theorem deg2_multi [DecidableEq E] [FiniteDimensional ℝ E] (Sp : Finset ℝ)
    (hSp : ∀ t ∈ Sp, 0 < t ∧ t < 1) {C : Finset E} (hC : IsSphCode (Set.Icc (-1) 0 ∪ ↑Sp) C)
    (Δ : ℝ → ℝ) (hΔ0 : ∀ t ∈ Sp, 0 ≤ Δ t)
    (hΔ : ∀ t ∈ Sp, ∀ x ∈ C, ((shell t C x).card : ℝ) ≤ Δ t) :
    (C.card : ℝ) ≤ finrank ℝ E * (2 + ∑ t ∈ Sp, t * (1 + t) * Δ t) := by
  set d : ℝ := ((finrank ℝ E : ℕ) : ℝ)
  set c : ℝ := 2 + ∑ t ∈ Sp, t * (1 + t) * Δ t
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hc : 0 ≤ c := by
    have : 0 ≤ ∑ t ∈ Sp, t * (1 + t) * Δ t := Finset.sum_nonneg fun t ht => by
      exact mul_nonneg (tt_nonneg (hSp t ht).1) (hΔ0 t ht)
    simp only [c]; linarith
  rcases C.eq_empty_or_nonempty with hCe | hCn
  · rw [hCe, Finset.card_empty, Nat.cast_zero]; positivity
  have hm : (0 : ℝ) < C.card := by exact_mod_cast Finset.card_pos.2 hCn
  have hfp := frame_potential C id
  have hdiag : ∑ a ∈ C, ⟪id a, id a⟫ = C.card := by
    simp only [id]; rw [Finset.sum_congr rfl fun a ha => hC.ip_self ha]; simp
  rw [hdiag] at hfp
  have hlin := sum_inner_nonneg C id
  simp only [id] at hfp hlin
  have hrow : ∀ x ∈ C, ∑ y ∈ C, (⟪x, y⟫ ^ 2 + ⟪x, y⟫) ≤ c := by
    intro x hx
    have hx1 := hC.ip_self hx
    have hpt : ∀ y ∈ C, ⟪x, y⟫ ^ 2 + ⟪x, y⟫ ≤ (if y = x then 2 else 0) +
        ∑ t ∈ Sp, (if ⟪x, y⟫ = t then t * (1 + t) else 0) := by
      intro y hy
      rw [Finset.sum_ite_eq]
      by_cases hyx : y = x
      · subst hyx
        rw [hx1, if_pos rfl, if_neg (fun h => by have := (hSp 1 h).2; linarith)]
        norm_num
      · rw [if_neg hyx, zero_add]
        by_cases hS : ⟪x, y⟫ ∈ Sp
        · rw [if_pos hS]; exact le_of_eq (by ring)
        · rw [if_neg hS]
          rcases hC.2 x hx y hy (Ne.symm hyx) with ⟨h1, h2⟩ | h
          · nlinarith
          · exact absurd h hS
    calc ∑ y ∈ C, (⟪x, y⟫ ^ 2 + ⟪x, y⟫)
        ≤ ∑ y ∈ C, ((if y = x then (2 : ℝ) else 0) +
            ∑ t ∈ Sp, (if ⟪x, y⟫ = t then t * (1 + t) else 0)) := Finset.sum_le_sum hpt
      _ = 2 + ∑ t ∈ Sp, t * (1 + t) * (shell t C x).card := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos hx, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
            shell, mul_comm]
      _ ≤ c := by
          simp only [c]
          have := Finset.sum_le_sum fun t (ht : t ∈ Sp) =>
            mul_le_mul_of_nonneg_left (hΔ t ht x hx)
              (tt_nonneg (hSp t ht).1)
          linarith
  have htot : ∑ a ∈ C, ∑ b ∈ C, ⟪a, b⟫ ^ 2 ≤ C.card * c := by
    have := Finset.sum_le_sum hrow
    rw [Finset.sum_const, nsmul_eq_mul] at this
    have hsplit : ∑ i ∈ C, ∑ j ∈ C, (⟪i, j⟫ ^ 2 + ⟪i, j⟫) =
        ∑ a ∈ C, ∑ b ∈ C, ⟪a, b⟫ ^ 2 + ∑ a ∈ C, ∑ b ∈ C, ⟪a, b⟫ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
    linarith
  have : (C.card : ℝ) * C.card ≤ (C.card : ℝ) * (d * c) := by
    nlinarith [mul_le_mul_of_nonneg_left htot hd]
  exact le_of_mul_le_mul_left this hm

/-- **Theorem 4(3) (multiple fixed acute angles).** Assuming [BDKS18, Thm. 1.4]: for every
nonempty finite `S₊ ⊂ (0,1)` with `r = |S₊|`, `N(d; [-1,0] ∪ S₊) = O(d^{r+1})`. -/
theorem multi_acute (hB : BDKS_Thm14) (Sp : Finset ℝ) (hSp : ∀ t ∈ Sp, 0 < t ∧ t < 1) :
    ∃ c : ℝ, ∀ d : ℕ, ∀ C : Finset (EuclideanSpace ℝ (Fin d)),
      IsSphCode (Set.Icc (-1) 0 ∪ ↑Sp) C → (C.card : ℝ) ≤ c * (d : ℝ) ^ (Sp.card + 1) := by
  classical
  set r := Sp.card
  have hc : ∀ s : ℝ, ∃ c : ℝ, s ∈ Sp → ∀ (n : ℕ) (T : Finset ℝ), T.card ≤ r →
      (∀ a ∈ T, -1 ≤ a ∧ a < 1) →
      ∀ C : Finset (EuclideanSpace ℝ (Fin n)),
        IsSphCode (Set.Icc (-1) (-(min 1 (s ^ 2 / (1 - s ^ 2)))) ∪ ↑T) C →
        (C.card : ℝ) ≤ c * (n : ℝ) ^ r := by
    intro s
    by_cases hs : s ∈ Sp
    · have h1 := hSp s hs
      have hq : 0 < 1 - s ^ 2 := by nlinarith
      obtain ⟨c, hc⟩ := hB (min 1 (s ^ 2 / (1 - s ^ 2))) r
        (lt_min one_pos (by have := h1.1; positivity)) (min_le_left _ _)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose cs hcs using hc
  set K := ∑ s ∈ Sp, s * (1 + s) * |cs s|
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun s hs =>
    mul_nonneg (tt_nonneg (hSp s hs).1) (abs_nonneg _)
  refine ⟨2 + K, fun d C hC => ?_⟩
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  set Δ : ℝ → ℝ := fun s => |cs s| * (((d - 1 : ℕ) : ℝ)) ^ r
  have hshell : ∀ s ∈ Sp, ∀ x ∈ C, ((shell s C x).card : ℝ) ≤ Δ s := by
    intro s hs x hx
    have h1 := hSp s hs
    have hq : 0 < 1 - s ^ 2 := by nlinarith
    set τ : ℝ → ℝ := fun t => (t - s ^ 2) / (1 - s ^ 2)
    set T := (Sp.image τ).filter (fun a => -1 ≤ a)
    obtain ⟨V, hV, hVc⟩ := proj_shell h1.1.le h1.2 hC hx
      (Set.Icc (-1) (-(min 1 (s ^ 2 / (1 - s ^ 2)))) ∪ ↑T) (by
        intro t ht hlow
        rcases ht with ⟨ht1, ht2⟩ | ht
        · left
          refine ⟨hlow, ?_⟩
          have hm := min_le_right 1 (s ^ 2 / (1 - s ^ 2))
          have : (t - s ^ 2) / (1 - s ^ 2) ≤ -(s ^ 2 / (1 - s ^ 2)) := by
            rw [div_le_iff₀ hq]
            have : -(s ^ 2 / (1 - s ^ 2)) * (1 - s ^ 2) = -s ^ 2 := by field_simp
            rw [this]; linarith
          linarith
        · right
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
          exact ⟨⟨t, ht, rfl⟩, hlow⟩)
    have hTc : T.card ≤ r := (Finset.card_filter_le _ _).trans Finset.card_image_le
    have hTr : ∀ a ∈ T, -1 ≤ a ∧ a < 1 := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_image] at ha
      obtain ⟨⟨t, ht, rfl⟩, hlow⟩ := ha
      refine ⟨hlow, ?_⟩
      show (t - s ^ 2) / (1 - s ^ 2) < 1
      rw [div_lt_one hq]; linarith [(hSp t ht).2]
    have hb := hcs s hs _ T hTc hTr V hV
    rw [hVc, hfin] at hb
    calc ((shell s C x).card : ℝ) ≤ cs s * (((d - 1 : ℕ) : ℝ)) ^ r := hb
      _ ≤ Δ s := by
        simp only [Δ]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hm := deg2_multi Sp hSp hC Δ (fun s _ => by simp only [Δ]; positivity) hshell
  rw [hfin] at hm
  have hdd : (((d - 1 : ℕ) : ℝ)) ^ r ≤ (d : ℝ) ^ r := by
    apply pow_le_pow_left₀ (Nat.cast_nonneg _)
    exact_mod_cast Nat.sub_le d 1
  have hsum : ∑ t ∈ Sp, t * (1 + t) * Δ t ≤ K * (d : ℝ) ^ r := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun s hs => ?_
    have := hSp s hs
    simp only [Δ]
    have : 0 ≤ s * (1 + s) * |cs s| := mul_nonneg (tt_nonneg (hSp s hs).1) (abs_nonneg _)
    calc s * (1 + s) * (|cs s| * (((d - 1 : ℕ) : ℝ)) ^ r)
        = s * (1 + s) * |cs s| * (((d - 1 : ℕ) : ℝ)) ^ r := by ring
      _ ≤ s * (1 + s) * |cs s| * (d : ℝ) ^ r := mul_le_mul_of_nonneg_left hdd this
  rcases Nat.eq_zero_or_pos d with h0 | hpos
  · subst h0
    have : C = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have := finrank_pos_of_unit (hC.ne_zero hx)
      rw [hfin] at this; omega
    rw [this]; simp
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hpos
  have hdpow : (d : ℝ) ≤ (d : ℝ) ^ (r + 1) := le_self_pow₀ hd1 (by omega)
  have hd0 : (0 : ℝ) ≤ d := by linarith
  calc (C.card : ℝ) ≤ d * (2 + ∑ t ∈ Sp, t * (1 + t) * Δ t) := hm
    _ ≤ d * (2 + K * (d : ℝ) ^ r) := by gcongr
    _ = 2 * d + K * (d : ℝ) ^ (r + 1) := by ring
    _ ≤ 2 * (d : ℝ) ^ (r + 1) + K * (d : ℝ) ^ (r + 1) := by gcongr
    _ = (2 + K) * (d : ℝ) ^ (r + 1) := by ring

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
