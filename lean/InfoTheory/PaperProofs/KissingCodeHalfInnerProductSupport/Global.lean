import InfoTheory.PaperProofs.KissingCodeHalfInnerProductSupport.ShellBasis

/-!
# Lemma 5 (missing-antipode charging) and Theorem 2 (exact maximum and uniqueness of `D_d`)
-/

open scoped RealInnerProductSpace
open Finset Module

namespace InfoTheory.PaperProofs.KissingCodeHalfInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem shell_symm [DecidableEq E] {s : ℝ} {C : Finset E} {x y : E} (hx : x ∈ C)
    (hy : y ∈ shell s C x) : x ∈ shell s C y := by
  rw [mem_shell] at hy ⊢; exact ⟨hx, by rw [real_inner_comm]; exact hy.2⟩

theorem card_pairs [DecidableEq E] (S C : Finset E) :
    ((S ×ˢ C).filter (fun p : E × E => ⟪p.1, p.2⟫ = 1 / 2)).card =
      ∑ x ∈ S, (shell (1 / 2) C x).card := by
  rw [Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [shell, Finset.card_filter]

/-- **Lemma 5, combinatorial core.** If all contact degrees are at most `K ≥ 1` and full vertices
satisfy the closure `y ∈ N(x) ⇒ x - y ∈ N(x)`, then `U ≤ 2D`, with equality iff every vertex is
full and paired. -/
theorem charging_abstract [DecidableEq E] {C : Finset E} (K : ℕ) (hK : 1 ≤ K)
    (hle : ∀ x ∈ C, (shell (1 / 2) C x).card ≤ K)
    (hclos : ∀ x ∈ C, (shell (1 / 2) C x).card = K →
      ∀ y ∈ shell (1 / 2) C x, x - y ∈ shell (1 / 2) C x) :
    unpaired C ≤ 2 * ∑ x ∈ C, (K - (shell (1 / 2) C x).card) ∧
      (unpaired C = 2 * ∑ x ∈ C, (K - (shell (1 / 2) C x).card) ↔
        ∀ x ∈ C, (shell (1 / 2) C x).card = K ∧ -x ∈ C) := by
  set D := ∑ x ∈ C, (K - (shell (1 / 2) C x).card) with hD
  set P' := C.filter (fun x => -x ∉ C) with hP'
  set A := P'.filter (fun x => (shell (1 / 2) C x).card = K) with hA
  set Bu := P'.filter (fun x => ¬(shell (1 / 2) C x).card = K) with hBu
  set nf := C.filter (fun x => ¬(shell (1 / 2) C x).card = K) with hnf
  set Bp := nf.filter (fun x => -x ∈ C) with hBp
  have hU : unpaired C = A.card + Bu.card := by
    unfold unpaired; exact (Finset.card_filter_add_card_filter_not _).symm
  have hnfc : nf.card = Bu.card + Bp.card := by
    have h := Finset.card_filter_add_card_filter_not (s := nf) (fun x => -x ∈ C)
    have e : nf.filter (fun x => ¬(-x ∈ C)) = Bu := by
      ext x; simp only [hnf, hBu, hP', Finset.mem_filter]; tauto
    rw [e, ← hBp] at h; omega
  have hDnf : nf.card ≤ D := by
    rw [hnf, Finset.card_filter]
    exact Finset.sum_le_sum fun x hx => by
      split_ifs with h
      · have := hle x hx; omega
      · have := hle x hx; omega
  -- the double count
  set Pr := (A ×ˢ C).filter (fun p : E × E => ⟪p.1, p.2⟫ = 1 / 2) with hPr
  have hPrc : Pr.card = K * A.card := by
    rw [hPr, card_pairs, Finset.sum_congr rfl fun x hx => (Finset.mem_filter.1 hx).2,
      Finset.sum_const, smul_eq_mul, mul_comm]
  set Pr2 := Pr.filter (fun p => (shell (1 / 2) C p.2).card = K)
  set Pr1 := Pr.filter (fun p => ¬(shell (1 / 2) C p.2).card = K)
  have hPrs : Pr2.card + Pr1.card = Pr.card := Finset.card_filter_add_card_filter_not _
  set T1 := (nf ×ˢ C).filter (fun p : E × E => ⟪p.1, p.2⟫ = 1 / 2)
  set T2 := (Bp ×ˢ C).filter (fun p : E × E => ⟪p.1, p.2⟫ = 1 / 2)
  have hT1 : T1.card ≤ (K - 1) * nf.card := by
    rw [card_pairs]
    calc ∑ x ∈ nf, (shell (1 / 2) C x).card ≤ ∑ x ∈ nf, (K - 1) :=
          Finset.sum_le_sum fun x hx => by
            have h := Finset.mem_filter.1 hx
            have := hle x h.1; omega
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hT2 : T2.card ≤ (K - 1) * Bp.card := by
    rw [card_pairs]
    calc ∑ x ∈ Bp, (shell (1 / 2) C x).card ≤ ∑ x ∈ Bp, (K - 1) :=
          Finset.sum_le_sum fun x hx => by
            have h := Finset.mem_filter.1 (Finset.mem_filter.1 hx).1
            have := hle x h.1; omega
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have memPr : ∀ p ∈ Pr, p.1 ∈ C ∧ -p.1 ∉ C ∧ (shell (1 / 2) C p.1).card = K ∧ p.2 ∈ C ∧
      ⟪p.1, p.2⟫ = 1 / 2 := by
    intro p hp
    simp only [hPr, hA, hP', Finset.mem_filter, Finset.mem_product] at hp
    exact ⟨hp.1.1.1.1, hp.1.1.1.2, hp.1.1.2, hp.1.2, hp.2⟩
  have h1 : Pr1.card ≤ T1.card := by
    refine Finset.card_le_card_of_injOn Prod.swap (fun p hp => ?_) (fun p _ q _ h => ?_)
    · have hp' := Finset.mem_filter.1 hp
      obtain ⟨hx, -, -, hy, hxy⟩ := memPr p hp'.1
      simp only [T1, hnf, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap]
      exact ⟨⟨⟨hy, hp'.2⟩, hx⟩, by rw [real_inner_comm]; exact hxy⟩
    · exact Prod.swap_injective h
  have h2 : Pr2.card ≤ T2.card := by
    refine Finset.card_le_card_of_injOn (fun p : E × E => (p.2 - p.1, p.2)) (fun p hp => ?_)
      (fun p _ q _ h => ?_)
    · have hp' := Finset.mem_filter.1 hp
      obtain ⟨hx, hxu, hxf, hy, hxy⟩ := memPr p hp'.1
      have hyN : p.2 ∈ shell (1 / 2) C p.1 := mem_shell.2 ⟨hy, hxy⟩
      have hxN : p.1 ∈ shell (1 / 2) C p.2 := shell_symm hx hyN
      have hzN : p.2 - p.1 ∈ shell (1 / 2) C p.2 := hclos p.2 hy hp'.2 p.1 hxN
      have hz : p.2 - p.1 ∈ C := (mem_shell.1 hzN).1
      have hmz : -(p.2 - p.1) ∈ C := by
        rw [neg_sub]; exact (mem_shell.1 (hclos p.1 hx hxf p.2 hyN)).1
      have hnfz : ¬(shell (1 / 2) C (p.2 - p.1)).card = K := by
        intro hf
        have hyz : p.2 ∈ shell (1 / 2) C (p.2 - p.1) := shell_symm hy hzN
        have := (mem_shell.1 (hclos _ hz hf p.2 hyz)).1
        rw [sub_sub_cancel_left] at this
        exact hxu this
      simp only [T2, hBp, hnf, Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨⟨⟨hz, hnfz⟩, hmz⟩, hy⟩, ?_⟩
      rw [real_inner_comm]; exact (mem_shell.1 hzN).2
    · simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact Prod.ext (sub_right_injective h1) h2
  have hmain : K * A.card ≤ (K - 1) * (nf.card + Bp.card) := by
    rw [mul_add]; omega
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hmain
  set a := A.card
  set t := Bu.card + 2 * Bp.card
  have hmain' : (k + 1) * a ≤ k * t := by
    have : nf.card + Bp.card = t := by omega
    rw [this] at hmain; exact hmain
  have hat : a ≤ t := by
    have : (k + 1) * a ≤ (k + 1) * t := hmain'.trans (Nat.mul_le_mul_right _ (Nat.le_succ k))
    exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos k)
  refine ⟨by omega, ⟨fun heq => ?_, fun hall => ?_⟩⟩
  · have hta : t ≤ a := by omega
    have : (k + 1) * t ≤ k * t := (Nat.mul_le_mul_left _ hta).trans hmain'
    have ht0 : t = 0 := by nlinarith
    have hD0 : D = 0 := by omega
    have hU0 : unpaired C = 0 := by omega
    intro x hx
    constructor
    · have := (Finset.sum_eq_zero_iff.1 hD0) x hx
      have := hle x hx; omega
    · by_contra hneg
      unfold unpaired at hU0
      rw [Finset.card_eq_zero] at hU0
      have : x ∈ C.filter (fun x => -x ∉ C) := Finset.mem_filter.2 ⟨hx, hneg⟩
      rw [hU0] at this; simp at this
  · have hD0 : D = 0 := Finset.sum_eq_zero fun x hx => by rw [(hall x hx).1]; simp
    have hU0 : unpaired C = 0 := by
      unfold unpaired
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hx; exact not_not.2 (hall x hx).2
    rw [hD0, hU0]

/-- **Lemma 5 (missing-antipode charging inequality).** For `d ≥ 17` and a finite
`[-1,0] ∪ {1/2}`-code, `U ≤ 2D` where `D = ∑_x (4(d-2) - |N(x)|)`, with equality iff every
vertex is full (`|N(x)| = 4(d-2)`) and paired. -/
theorem charging [DecidableEq E] [FiniteDimensional ℝ E] (hd : 17 ≤ finrank ℝ E)
    {C : Finset E} (hC : IsSphCode (Lob (1 / 2)) C) :
    unpaired C ≤ 2 * ∑ x ∈ C, (4 * (finrank ℝ E - 2) - (shell (1 / 2) C x).card) ∧
      (unpaired C = 2 * ∑ x ∈ C, (4 * (finrank ℝ E - 2) - (shell (1 / 2) C x).card) ↔
        ∀ x ∈ C, (shell (1 / 2) C x).card = 4 * (finrank ℝ E - 2) ∧ -x ∈ C) :=
  charging_abstract _ (by omega) (fun x hx => (shell_full_local hd hC hx).1)
    (fun x hx hf y hy => shell_closure hd hC hx hf hy)

theorem two_inner_int [DecidableEq E] {C : Finset E} (hC : IsSphCode (Lob (1 / 2)) C)
    (hanti : ∀ x ∈ C, -x ∈ C) : ∀ z ∈ C, ∀ w ∈ C, ∃ t : ℤ, 2 * ⟪z, w⟫ = t := by
  intro z hz w hw
  by_cases h1 : z = w
  · subst h1; exact ⟨2, by rw [hC.ip_self hz]; norm_num⟩
  by_cases h2 : z = -w
  · subst h2; exact ⟨-2, by rw [inner_neg_left, hC.ip_self hw]; norm_num⟩
  have a := hC.2 z hz w hw h1
  have b := hC.2 z hz (-w) (hanti w hw) h2
  rw [inner_neg_right] at b
  rcases a with ⟨a1, a2⟩ | a <;> rcases b with ⟨b1, b2⟩ | b
  · exact ⟨0, by push_cast; linarith⟩
  · rw [Set.mem_singleton_iff] at b; exact ⟨-1, by push_cast; linarith⟩
  · rw [Set.mem_singleton_iff] at a; exact ⟨1, by rw [a]; norm_num⟩
  · rw [Set.mem_singleton_iff] at a b; exfalso; linarith

/-- **Theorem 2 (exact maximum size and uniqueness of `D_d`).** In a real inner product space of
dimension `d ≥ 17`, every finite `[-1,0] ∪ {1/2}`-spherical code has at most `2d(d-1)` points,
with equality iff it is `Φ(D_d)` written in some orthonormal basis. -/
theorem global_max [DecidableEq E] [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E = n)
    (hd : 17 ≤ n) {C : Finset E} (hC : IsSphCode (Lob (1 / 2)) C) :
    C.card ≤ 2 * n * (n - 1) ∧
      (C.card = 2 * n * (n - 1) ↔ ∃ e : OrthonormalBasis (Fin n) ℝ E, C = PhiB e) := by
  have hd' : 17 ≤ finrank ℝ E := by rw [hn]; exact hd
  obtain ⟨hch, hceq⟩ := charging hd' hC
  have hcub := cubic_half hC
  rw [hn] at hcub hch hceq
  have hle : ∀ x ∈ C, (shell (1 / 2) C x).card ≤ 4 * (n - 2) := by
    intro x hx; have := (shell_full_local hd' hC hx).1; rwa [hn] at this
  set D := ∑ x ∈ C, (4 * (n - 2) - (shell (1 / 2) C x).card) with hD
  have hDR : ∑ x ∈ C, (4 * ((n : ℝ) - 2) - ((shell (1 / 2) C x).card : ℝ)) = (D : ℝ) := by
    rw [hD, Nat.cast_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Nat.cast_sub (hle x hx), Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n)]
    norm_num
  rw [hDR] at hcub
  have hUD : (unpaired C : ℝ) ≤ 2 * D := by exact_mod_cast hch
  set m : ℝ := ((C.card : ℕ) : ℝ) with hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 ≤ m := Nat.cast_nonneg _
  have hcast : ((2 * n * (n - 1) : ℕ) : ℝ) = n * (2 * n - 2) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
  have hbound : m ≤ n * (2 * n - 2) := by
    rcases hm0.eq_or_lt with h0 | hpos
    · rw [← h0]; nlinarith
    · have : m * m ≤ m * (n * (2 * n - 2)) := by
        have h4 : ((unpaired C : ℝ) - 2 * D) / 4 ≤ 0 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h4 hn0.le]
      exact le_of_mul_le_mul_left this hpos
  have hcardle : C.card ≤ 2 * n * (n - 1) := by
    have : (C.card : ℝ) ≤ ((2 * n * (n - 1) : ℕ) : ℝ) := by rw [hcast]; exact hbound
    exact_mod_cast this
  refine ⟨hcardle, ⟨fun heq => ?_, fun ⟨e, he⟩ => by rw [he, card_PhiB]⟩⟩
  -- equality: every vertex full and paired
  have hmeq : m = n * (2 * n - 2) := by rw [hm, heq, hcast]
  have hU2D : unpaired C = 2 * D := by
    have h4 : 0 ≤ ((unpaired C : ℝ) - 2 * D) / 4 := by
      rw [hmeq] at hcub
      have : (n : ℝ) * (((unpaired C : ℝ) - 2 * D) / 4) ≥ 0 := by nlinarith
      exact nonneg_of_mul_nonneg_right (by linarith) hn0
    have : (unpaired C : ℝ) = 2 * D := by linarith
    exact_mod_cast this
  have hall := hceq.1 hU2D
  -- choose a vertex and the basis of Corollary 1
  have hCne : C.Nonempty := by
    rw [← Finset.card_pos, heq]; exact Nat.mul_pos (Nat.mul_pos two_pos (by omega)) (by omega)
  obtain ⟨x, hx⟩ := hCne
  obtain ⟨e, i1, i2, h12, -, hN⟩ := shell_basis hn hd hC hx (hall x hx).1
  refine ⟨e, ?_⟩
  have hsub : C ⊆ PhiB e := by
    intro z hz
    refine integral_root e (by omega) h12 (fun i j hi hj σ => ?_)
      (two_inner_int hC (fun y hy => (hall y hy).2)) hz (hC.1 z hz)
    have : shellVec e (i, j, σ) ∈ shell (1 / 2) C x := by
      rw [hN]; exact Finset.mem_image_of_mem _ (by
        simp only [shellIdx, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
          and_true]
        exact ⟨hi, hj⟩)
    exact (mem_shell.1 this).1
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_PhiB, heq])

theorem PhiB_image [DecidableEq E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [DecidableEq F] {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E) (Q : E ≃ₗᵢ[ℝ] F) :
    (PhiB e).image Q = PhiB (e.map Q) := by
  unfold PhiB
  rw [Finset.image_image]
  congr 1
  funext q
  simp [rootVec, map_smul, map_add]

/-- The normalized root system `Φ(D_d) ⊂ ℝ^d`. -/
noncomputable def PhiD (d : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  PhiB (EuclideanSpace.basisFun (Fin d) ℝ)

/-- **Theorem 2 in `ℝ^d`.** For `d ≥ 17`, every finite `[-1,0] ∪ {1/2}`-code `C ⊂ S^{d-1}`
has `|C| ≤ 2d(d-1)`, with equality iff `C = Q Φ(D_d)` for an orthogonal map `Q`. -/
theorem global_max_euclid {d : ℕ} (hd : 17 ≤ d) {C : Finset (EuclideanSpace ℝ (Fin d))}
    (hC : IsSphCode (Lob (1 / 2)) C) :
    C.card ≤ 2 * d * (d - 1) ∧
      (C.card = 2 * d * (d - 1) ↔
        ∃ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d), C = (PhiD d).image Q) := by
  classical
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  obtain ⟨h1, h2⟩ := global_max hn hd hC
  refine ⟨h1, h2.trans ⟨fun ⟨e, he⟩ => ?_, fun ⟨Q, hQ⟩ => ?_⟩⟩
  · refine ⟨(EuclideanSpace.basisFun (Fin d) ℝ).repr.trans e.repr.symm, ?_⟩
    rw [he, PhiD, PhiB_image]
    have : ∀ i, ((EuclideanSpace.basisFun (Fin d) ℝ).map
        ((EuclideanSpace.basisFun (Fin d) ℝ).repr.trans e.repr.symm)) i = e i := by
      intro i
      simp only [OrthonormalBasis.map_apply, LinearIsometryEquiv.trans_apply,
        OrthonormalBasis.repr_self, OrthonormalBasis.repr_symm_single]
    unfold PhiB rootVec
    simp only [this]
  · exact ⟨_, by rw [hQ, PhiD, PhiB_image]⟩

end InfoTheory.PaperProofs.KissingCodeHalfInnerProduct
