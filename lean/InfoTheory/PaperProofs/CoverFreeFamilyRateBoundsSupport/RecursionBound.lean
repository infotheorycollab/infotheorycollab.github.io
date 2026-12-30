import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.Deletion
import InfoTheory.PaperProofs.CoverFreeFamilyRateBoundsSupport.RecursionAnalysis

/-!
# Theorem 1: `R(d) ≤ Φ_d^*`

* finite-`N` induction (12): `T(N,d,w) ≤ C_d(N,δ) 2^{N Φ_d^{(δ)}(w/N)}`;
* layer splitting (2): `T(N,d) ≤ max(d, (N+1) max_w T(N,d,w))`;
* the limit `N → ∞` and then `δ → 0⁺`.
-/

namespace InfoTheory.PaperProofs.CoverFreeFamilyRateBounds

open Finset Real Filter Topology

/-- The polynomial prefactor `C_d(N,δ) = d (N+1)^{2d} (2(1+δ)/δ)^d`. -/
noncomputable def Cconst (d N : ℕ) (δ : ℝ) : ℝ :=
  d * ((N : ℝ) + 1) ^ (2 * d) * (2 * (1 + δ) / δ) ^ d

lemma K_ge_two {δ : ℝ} (hδ : 0 < δ) : 2 ≤ 2 * (1 + δ) / δ := by
  rw [le_div_iff₀ hδ]; nlinarith

lemma Cconst_ge {d N : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ) : (d : ℝ) ≤ Cconst d N δ := by
  unfold Cconst
  have h1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (2 * d) := one_le_pow₀ (by linarith [(N.cast_nonneg : (0:ℝ) ≤ N)])
  have h2 : (1 : ℝ) ≤ (2 * (1 + δ) / δ) ^ d := one_le_pow₀ (by linarith [K_ge_two hδ])
  have hd0 : (0 : ℝ) ≤ d := by positivity
  calc (d : ℝ) = d * 1 * 1 := by ring
    _ ≤ d * ((N : ℝ) + 1) ^ (2 * d) * (2 * (1 + δ) / δ) ^ d := by gcongr

lemma Cconst_nonneg {d N : ℕ} {δ : ℝ} (hδ : 0 < δ) : 0 ≤ Cconst d N δ :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity))
    (pow_nonneg (by linarith [K_ge_two hδ]) _)

lemma Cconst_mono {d N N' : ℕ} {δ : ℝ} (hδ : 0 < δ) (hN : N' ≤ N) :
    Cconst d N' δ ≤ Cconst d N δ := by
  unfold Cconst
  have : ((N' : ℝ) + 1) ^ (2 * d) ≤ ((N : ℝ) + 1) ^ (2 * d) := by
    gcongr <;> exact_mod_cast hN
  have hK : (0 : ℝ) ≤ (2 * (1 + δ) / δ) ^ d := by positivity
  have hd0 : (0 : ℝ) ≤ d := by positivity
  gcongr

lemma Tcw_le_one_of_extreme {N m w : ℕ} (hext : w = 0 ∨ w = N) : Tcw N m w ≤ 1 := by
  obtain ⟨H, hw, -, hc⟩ := exists_Tcw N m w
  rw [← hc]; exact card_le_one_of_extreme hw hext

/-- **Finite-`N` induction (12).** -/
lemma Tcw_le_C_PhiD {δ : ℝ} (hδ : 0 < δ) (d : ℕ) (hd : 1 ≤ d) :
    ∀ N w : ℕ, 1 ≤ N → w ≤ N →
      (Tcw N d w : ℝ) ≤ Cconst d N δ * (2 : ℝ) ^ ((N : ℝ) * PhiD δ d ((w : ℝ) / N)) := by
  induction d, hd using Nat.le_induction with
  | base =>
    intro N w hN hw
    have h := packing (m := 1) le_rfl hN hw
    have hb : b1 1 ((w : ℝ) / N) = PhiD δ 1 ((w : ℝ) / N) := by
      rw [PhiD_one]; simp [b1, h2_one]
    rw [hb] at h
    refine h.trans ?_
    have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * PhiD δ 1 ((w : ℝ) / N)) := by positivity
    apply mul_le_mul_of_nonneg_right _ hpow
    unfold Cconst
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hK := K_ge_two hδ
    simp only [Nat.cast_one, one_mul, mul_one, pow_one]
    nlinarith
  | succ d hd IH =>
    intro N w hN hw
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have hpmem : (w : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one hN0]; exact_mod_cast hw⟩
    have hPhiD0 := PhiD_nonneg hδ.le (d + 1) hpmem
    have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * PhiD δ (d + 1) ((w : ℝ) / N)) :=
      Real.one_le_rpow (by norm_num) (by positivity)
    have hC := Cconst_ge (d := d + 1) (N := N) (by omega) hδ
    by_cases hsmall : (Tcw N (d + 1) w : ℝ) ≤ (d + 1 : ℕ)
    · calc (Tcw N (d + 1) w : ℝ) ≤ (d + 1 : ℕ) := hsmall
        _ ≤ Cconst (d + 1) N δ := hC
        _ ≤ _ := le_mul_of_one_le_right (by linarith [show (0:ℝ) ≤ (d + 1 : ℕ) by positivity]) hpow1
    push_neg at hsmall
    have hw1 : 1 ≤ w := by
      by_contra h0
      have := Tcw_le_one_of_extreme (N := N) (m := d + 1) (w := w) (Or.inl (by omega))
      have : (Tcw N (d + 1) w : ℝ) ≤ 1 := by exact_mod_cast this
      have : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast (show 1 ≤ d + 1 by omega)
      linarith
    have hwN : w ≤ N - 1 := by
      by_contra h0
      have := Tcw_le_one_of_extreme (N := N) (m := d + 1) (w := w) (Or.inr (by omega))
      have : (Tcw N (d + 1) w : ℝ) ≤ 1 := by exact_mod_cast this
      have : (1 : ℝ) ≤ (d + 1 : ℕ) := by exact_mod_cast (show 1 ≤ d + 1 by omega)
      linarith
    set p : ℝ := (w : ℝ) / N with hp
    set N' : ℕ := N - w with hN'
    have hN'1 : 1 ≤ N' := by omega
    have hN'0 : (0 : ℝ) < N' := by exact_mod_cast hN'1
    have hN'r : (N' : ℝ) = N * (1 - p) := by
      rw [hN', Nat.cast_sub (by omega), hp]; field_simp
    set M : ℝ := runMax (PhiD δ d) (min 1 (p + δ)) with hM
    have ht0 : (0 : ℝ) ≤ min 1 (p + δ) := le_min zero_le_one (by linarith [hpmem.1])
    have hM0 : 0 ≤ M := by
      have := le_runMax (fun s hs => PhiD_le_one δ d hs) le_rfl ht0
      have h0 := PhiD_nonneg hδ.le d (p := 0) ⟨le_rfl, zero_le_one⟩
      linarith
    -- Bound 1: packing
    have hB1 : (Tcw N (d + 1) w : ℝ) ≤ Cconst (d + 1) N δ * (2 : ℝ) ^ ((N : ℝ) * b1 (d + 1) p) := by
      have h := packing (m := d + 1) (by omega) hN hw
      refine h.trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      unfold Cconst
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
      have hpowN : ((N : ℝ) + 1) * ((N : ℝ) + 1) ≤ ((N : ℝ) + 1) ^ (2 * (d + 1)) := by
        rw [← pow_two]; exact pow_le_pow_right₀ hN1 (by omega)
      have hK : (1 : ℝ) ≤ (2 * (1 + δ) / δ) ^ (d + 1) :=
        one_le_pow₀ (by linarith [K_ge_two hδ])
      push_cast
      have hd0 : (0 : ℝ) ≤ (d : ℝ) + 1 := by positivity
      calc ((d : ℝ) + 1) * N * (N + 1) ≤ ((d : ℝ) + 1) * (((N : ℝ) + 1) * ((N : ℝ) + 1)) * 1 := by
            nlinarith
        _ ≤ ((d : ℝ) + 1) * ((N : ℝ) + 1) ^ (2 * (d + 1)) * (2 * (1 + δ) / δ) ^ (d + 1) := by
            gcongr
    -- Bound 2: deletion + induction hypothesis
    have hB2 : (Tcw N (d + 1) w : ℝ) ≤ Cconst (d + 1) N δ * (2 : ℝ) ^ ((N : ℝ) * ((1 - p) * M)) := by
      have hdel := deletion (m := d + 1) (by omega) hN hw1 hwN hδ
      rw [← hp] at hdel
      simp only [Nat.add_sub_cancel] at hdel
      have hlt : ¬ (((p + δ) / δ * (1 + (N' : ℝ) * (((Icc 1 (min ⌊(p + δ) * (N' : ℝ)⌋₊ N')).sup
          (fun w' => Tcw N' d w') : ℕ) : ℝ))) < (d + 1 : ℕ)) := by
        intro hcon
        have := le_max_iff.mp hdel
        rcases this with h | h
        · push_cast at hsmall h; linarith
        · linarith
      have hdel' : (Tcw N (d + 1) w : ℝ) ≤ (p + δ) / δ * (1 + (N' : ℝ) *
          (((Icc 1 (min ⌊(p + δ) * (N' : ℝ)⌋₊ N')).sup (fun w' => Tcw N' d w') : ℕ) : ℝ)) := by
        rcases le_max_iff.mp hdel with h | h
        · exfalso; push_cast at hsmall h; linarith
        · exact h
      set Bd : ℝ := Cconst d N' δ * (2 : ℝ) ^ ((N' : ℝ) * M) with hBd
      have hBd0 : 0 ≤ Bd := by
        exact mul_nonneg (Cconst_nonneg hδ) (by positivity)
      have hsup : (((Icc 1 (min ⌊(p + δ) * (N' : ℝ)⌋₊ N')).sup (fun w' => Tcw N' d w') : ℕ) : ℝ)
          ≤ Bd := by
        rcases (Icc 1 (min ⌊(p + δ) * (N' : ℝ)⌋₊ N')).eq_empty_or_nonempty with hE | hE
        · rw [hE, sup_empty]; simpa using hBd0
        obtain ⟨w', hw', heq⟩ := exists_mem_eq_sup _ hE (fun w' => Tcw N' d w')
        rw [heq]
        rw [mem_Icc] at hw'
        have hw'N : w' ≤ N' := hw'.2.trans (min_le_right _ _)
        have hIH := IH N' w' hN'1 hw'N
        refine hIH.trans ?_
        apply mul_le_mul_of_nonneg_left _ (Cconst_nonneg hδ)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        apply mul_le_mul_of_nonneg_left _ hN'0.le
        apply le_runMax (fun s hs => PhiD_le_one δ d hs) (by positivity)
        apply le_min
        · rw [div_le_one hN'0]; exact_mod_cast hw'N
        · rw [div_le_iff₀ hN'0]
          have hfl : (w' : ℝ) ≤ ⌊(p + δ) * (N' : ℝ)⌋₊ := by
            exact_mod_cast hw'.2.trans (min_le_left _ _)
          have := Nat.floor_le (show 0 ≤ (p + δ) * (N' : ℝ) by
            have := hpmem.1; positivity)
          linarith
      -- assemble
      have hpow1' : (1 : ℝ) ≤ (2 : ℝ) ^ ((N' : ℝ) * M) := Real.one_le_rpow (by norm_num) (by positivity)
      have hCd1 : (1 : ℝ) ≤ Cconst d N' δ := le_trans (by exact_mod_cast hd) (Cconst_ge hd hδ)
      have hCmono : Cconst d N' δ ≤ Cconst d N δ := Cconst_mono hδ (by omega)
      have hpd : (p + δ) / δ ≤ (1 + δ) / δ := by
        apply div_le_div_of_nonneg_right _ hδ.le; linarith [hpmem.2]
      have hstep : 1 + (N' : ℝ) * Bd ≤ ((N : ℝ) + 1) * Cconst d N δ * (2 : ℝ) ^ ((N' : ℝ) * M) := by
        rw [hBd]
        have hN'N : (N' : ℝ) ≤ N := by exact_mod_cast (show N' ≤ N by omega)
        have hX : 0 ≤ (2 : ℝ) ^ ((N' : ℝ) * M) := by positivity
        have h1 : (1 : ℝ) ≤ Cconst d N δ * (2 : ℝ) ^ ((N' : ℝ) * M) := by nlinarith
        have h2 : (N' : ℝ) * (Cconst d N' δ * (2 : ℝ) ^ ((N' : ℝ) * M)) ≤
            N * (Cconst d N δ * (2 : ℝ) ^ ((N' : ℝ) * M)) := by
          apply mul_le_mul hN'N _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hCmono hX
        nlinarith
      have hCrel : (1 + δ) / δ * (((N : ℝ) + 1) * Cconst d N δ) ≤ Cconst (d + 1) N δ := by
        unfold Cconst
        have hK := K_ge_two hδ
        have hKe : (1 + δ) / δ = (2 * (1 + δ) / δ) / 2 := by ring
        rw [hKe]
        set K := 2 * (1 + δ) / δ
        have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
        have e1 : ((N : ℝ) + 1) ^ (2 * (d + 1)) = ((N : ℝ) + 1) ^ (2 * d) * ((N : ℝ) + 1) ^ 2 := by
          rw [← pow_add]; ring_nf
        have e2 : K ^ (d + 1) = K ^ d * K := pow_succ K d
        rw [e1, e2]
        have hK0 : (0 : ℝ) ≤ K := by linarith
        have hA : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (2 * d) * K ^ d := mul_nonneg (by positivity) (pow_nonneg hK0 _)
        have hd' : (d : ℝ) ≤ ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
        have : K / 2 * (((N : ℝ) + 1) * (d * ((N : ℝ) + 1) ^ (2 * d) * K ^ d)) =
            (d : ℝ) * (((N : ℝ) + 1) ^ (2 * d) * K ^ d) * ((N + 1) * (K / 2)) := by ring
        rw [this]
        have : ((d + 1 : ℕ) : ℝ) * (((N : ℝ) + 1) ^ (2 * d) * ((N : ℝ) + 1) ^ 2) * (K ^ d * K) =
            ((d + 1 : ℕ) : ℝ) * (((N : ℝ) + 1) ^ (2 * d) * K ^ d) * (((N : ℝ) + 1) ^ 2 * K) := by ring
        rw [this]
        apply mul_le_mul (mul_le_mul_of_nonneg_right hd' hA) _
          (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) hA)
        exact mul_le_mul (by nlinarith) (by linarith) (by linarith) (by positivity)
      calc (Tcw N (d + 1) w : ℝ)
          ≤ (p + δ) / δ * (1 + (N' : ℝ) *
            (((Icc 1 (min ⌊(p + δ) * (N' : ℝ)⌋₊ N')).sup (fun w' => Tcw N' d w') : ℕ) : ℝ)) := hdel'
        _ ≤ (1 + δ) / δ * (1 + (N' : ℝ) * Bd) := by
            apply mul_le_mul hpd _ (by positivity) (by positivity)
            have := mul_le_mul_of_nonneg_left hsup hN'0.le
            linarith
        _ ≤ (1 + δ) / δ * (((N : ℝ) + 1) * Cconst d N δ * (2 : ℝ) ^ ((N' : ℝ) * M)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (1 + δ) / δ * (((N : ℝ) + 1) * Cconst d N δ) * (2 : ℝ) ^ ((N' : ℝ) * M) := by ring
        _ ≤ Cconst (d + 1) N δ * (2 : ℝ) ^ ((N' : ℝ) * M) :=
            mul_le_mul_of_nonneg_right hCrel (by positivity)
        _ = Cconst (d + 1) N δ * (2 : ℝ) ^ ((N : ℝ) * ((1 - p) * M)) := by
            rw [hN'r]; ring_nf
    -- combine via the min
    rw [PhiD_succ δ hd]
    rcases le_total (b1 (d + 1) p) ((1 - p) * M) with h | h
    · rw [min_eq_left h]; exact hB1
    · rw [min_eq_right h]; exact hB2

/-! ### Layer splitting -/

lemma IsDisjunctMat.injective {N T d : ℕ} {c : Fin T → Finset (Fin N)} (hc : IsDisjunctMat d c)
    (hd : 1 ≤ d) (hT : d < T) : Function.Injective c := by
  intro i j hij
  by_contra hne
  have hsub : ({j} : Finset (Fin T)) ⊆ univ.erase i := by
    intro x hx; rw [mem_singleton] at hx; subst hx; exact mem_erase.mpr ⟨fun h => hne h.symm, mem_univ _⟩
  have hcard : d ≤ (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega
  obtain ⟨S, hjS, hSi, hSc⟩ := exists_subsuperset_card_eq hsub (by simp; omega) hcard
  apply hc i S (fun h => (notMem_erase i univ) (hSi h)) hSc
  rw [hij]
  intro x hx
  exact mem_biUnion.mpr ⟨j, hjS (mem_singleton_self j), hx⟩

lemma Tmax_set_bdd {N d : ℕ} (hd : 1 ≤ d) :
    BddAbove {T | ∃ c : Fin T → Finset (Fin N), IsDisjunctMat d c} := by
  refine ⟨max d (2 ^ N), ?_⟩
  rintro T ⟨c, hc⟩
  by_cases hT : T ≤ d
  · exact le_max_of_le_left hT
  push_neg at hT
  apply le_max_of_le_right
  have := Fintype.card_le_of_injective c (hc.injective hd hT)
  simpa [Fintype.card_finset] using this

lemma zero_mem_disj (N d : ℕ) : (0 : ℕ) ∈ {T | ∃ c : Fin T → Finset (Fin N), IsDisjunctMat d c} :=
  ⟨fun i => i.elim0, fun j => j.elim0⟩

lemma exists_Tmax {N d : ℕ} (hd : 1 ≤ d) :
    ∃ c : Fin (Tmax N d) → Finset (Fin N), IsDisjunctMat d c :=
  Nat.sSup_mem ⟨0, zero_mem_disj N d⟩ (Tmax_set_bdd hd)

/-- **Layer splitting (2)**, for a single matrix. -/
lemma card_le_of_layers {N d T : ℕ} (c : Fin T → Finset (Fin N)) (hc : IsDisjunctMat d c)
    (hd : 1 ≤ d) {B : ℝ} (hB : ∀ w ≤ N, (Tcw N d w : ℝ) ≤ B) :
    (T : ℝ) ≤ max (d : ℝ) (((N : ℝ) + 1) * B) := by
  by_cases hT : T ≤ d
  · exact le_max_of_le_left (by exact_mod_cast hT)
  push_neg at hT
  apply le_max_of_le_right
  have hinj := hc.injective hd hT
  set F := (univ : Finset (Fin T)).image c with hF
  have hFcard : F.card = T := by rw [hF, card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have hFdisj : IsDisjunctFam d F := by
    intro A hA S hS hSc hcov
    obtain ⟨j, -, rfl⟩ := mem_image.mp hA
    set Sidx := (univ : Finset (Fin T)).filter (fun i => c i ∈ S)
    have himg : Sidx.image c = S := by
      ext B; simp only [mem_image, mem_filter, mem_univ, true_and, Sidx]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hB
        obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_of_mem_erase (hS hB))
        exact ⟨i, hB, rfl⟩
    have hcardS : Sidx.card = d := by rw [← hSc, ← himg, card_image_of_injective _ hinj]
    have hj : j ∉ Sidx := by
      intro hj
      have : c j ∈ S := (mem_filter.mp hj).2
      exact (ne_of_mem_erase (hS this)) rfl
    apply hc j Sidx hj hcardS
    intro x hx
    obtain ⟨Bx, hBx, hxB⟩ := Finset.mem_sup.mp (hcov hx)
    rw [← himg] at hBx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hBx
    exact mem_biUnion.mpr ⟨i, hi, hxB⟩
  have hsplit : F.card = ∑ w ∈ range (N + 1), (F.filter (fun A => A.card = w)).card :=
    card_eq_sum_card_fiberwise (f := fun A : Finset (Fin N) => A.card) (fun A _ => by
      simp only [coe_range, Set.mem_Iio]
      have := card_le_univ A; rw [Fintype.card_fin] at this; omega)
  have hlayer : ∀ w ∈ range (N + 1), ((F.filter (fun A => A.card = w)).card : ℝ) ≤ B := by
    intro w hw
    have h1 : (F.filter (fun A => A.card = w)).card ≤ Tcw N d w :=
      card_le_Tcw (fun A hA => (mem_filter.mp hA).2) (hFdisj.mono (filter_subset _ _))
    exact le_trans (by exact_mod_cast h1) (hB w (by rw [mem_range] at hw; omega))
  calc (T : ℝ) = (F.card : ℝ) := by rw [hFcard]
    _ = ∑ w ∈ range (N + 1), ((F.filter (fun A => A.card = w)).card : ℝ) := by
        rw [hsplit, Nat.cast_sum]
    _ ≤ ∑ w ∈ range (N + 1), B := sum_le_sum hlayer
    _ = ((N : ℝ) + 1) * B := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- **Layer splitting (2).** -/
lemma Tmax_le_of_layers {N d : ℕ} (hd : 1 ≤ d) {B : ℝ} (hB : ∀ w ≤ N, (Tcw N d w : ℝ) ≤ B) :
    (Tmax N d : ℝ) ≤ max (d : ℝ) (((N : ℝ) + 1) * B) := by
  obtain ⟨c, hc⟩ := exists_Tmax (N := N) hd
  exact card_le_of_layers c hc hd hB

/-! ### Theorem 1 -/

lemma tendsto_log_succ_div : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 1) / N) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  refine h.congr' ?_
  filter_upwards with N
  simp

lemma rate_seq_nonneg (N d : ℕ) : 0 ≤ Real.logb 2 (Tmax N d) / N := by
  apply div_nonneg _ (by positivity)
  rcases Nat.eq_zero_or_pos (Tmax N d) with h | h
  · rw [h]; simp
  · exact Real.logb_nonneg (by norm_num) (by exact_mod_cast h)

/-- The sequence `log₂ T(N,d) / N` is bounded (so `R(d)` is a genuine `limsup`). -/
lemma rate_seq_le {N d : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    Real.logb 2 (Tmax N d) / N ≤ Real.logb 2 d + 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hT : Tmax N d ≤ max d (2 ^ N) := csSup_le ⟨0, zero_mem_disj N d⟩
    (fun T ⟨c, hc⟩ => by
      by_cases hT : T ≤ d
      · exact le_max_of_le_left hT
      push_neg at hT
      apply le_max_of_le_right
      have := Fintype.card_le_of_injective c (hc.injective hd hT)
      simpa [Fintype.card_finset] using this)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.logb 2 d := Real.logb_nonneg (by norm_num) hd1
  have hT' : (Tmax N d : ℝ) ≤ d * 2 ^ N := by
    have : (Tmax N d : ℝ) ≤ max (d : ℝ) ((2 : ℝ) ^ N) := by exact_mod_cast hT
    refine this.trans (max_le ?_ ?_)
    · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
    · exact le_mul_of_one_le_left (by positivity) hd1
  rw [div_le_iff₀ hN0]
  rcases Nat.eq_zero_or_pos (Tmax N d) with h0 | h0
  · rw [h0]; simp; positivity
  calc Real.logb 2 (Tmax N d) ≤ Real.logb 2 (d * 2 ^ N) :=
        Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) hT'
    _ = Real.logb 2 d + N := by
        rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one
          (by norm_num), mul_one]
    _ ≤ (Real.logb 2 d + 1) * N := by
        have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN
        nlinarith [mul_nonneg hlogd (sub_nonneg.mpr hN1r)]

/-- **Theorem 1 (eventual form).** For `d ≥ 2` and `ε > 0`, eventually
`log₂ T(N,d) / N ≤ Φ_d^* + ε`. -/
theorem eventually_rate_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Real.logb 2 (Tmax N d) / N ≤ PhiStar d + ε := by
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨δ, hδ, hS⟩ := exists_delta_sSup_le d hε2
  set S := sSup (PhiD δ d '' Set.Icc 0 1) with hSdef
  have hSbdd : BddAbove (PhiD δ d '' Set.Icc 0 1) :=
    ⟨1, by rintro _ ⟨u, hu, rfl⟩; exact PhiD_le_one δ d hu.1⟩
  have hS0 : 0 ≤ S := by
    have := le_csSup hSbdd ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    have h0 := PhiD_nonneg hδ.le d (p := 0) ⟨le_rfl, zero_le_one⟩
    linarith
  set K : ℝ := 2 * (1 + δ) / δ with hK
  have hK2 : 2 ≤ K := K_ge_two hδ
  -- eventually the polynomial overhead is small
  set A : ℝ := 2 * Real.logb 2 d + d * Real.logb 2 K
  set Bc : ℝ := (2 * d + 1 : ℝ) / Real.log 2 with hBc
  have hlim : Tendsto (fun N : ℕ => A / N + Bc * (Real.log ((N : ℝ) + 1) / N)) atTop (𝓝 0) := by
    have := (tendsto_const_div_atTop_nhds_zero_nat A).add
      (tendsto_log_succ_div.const_mul Bc)
    simpa using this
  have hev := (tendsto_order.1 hlim).2 (ε / 2) hε2
  filter_upwards [hev, eventually_ge_atTop 1] with N hN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  -- Bound on every layer
  have hlayer : ∀ w ≤ N, (Tcw N d w : ℝ) ≤ Cconst d N δ * (2 : ℝ) ^ ((N : ℝ) * S) := by
    intro w hw
    refine (Tcw_le_C_PhiD hδ d (by omega) N w hN1 hw).trans ?_
    apply mul_le_mul_of_nonneg_left _ (Cconst_nonneg hδ)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hN0.le
    exact le_csSup hSbdd ⟨_, ⟨by positivity, by rw [div_le_one hN0]; exact_mod_cast hw⟩, rfl⟩
  have hTmax := Tmax_le_of_layers (by omega) hlayer
  set X : ℝ := ((N : ℝ) + 1) * (Cconst d N δ * (2 : ℝ) ^ ((N : ℝ) * S)) with hX
  have hC1 : (1 : ℝ) ≤ Cconst d N δ :=
    le_trans (by exact_mod_cast (show 1 ≤ d by omega)) (Cconst_ge (by omega) hδ)
  have hpowS : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) * S) := Real.one_le_rpow (by norm_num) (by positivity)
  have hX1 : (1 : ℝ) ≤ X := by
    have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    have : (1 : ℝ) ≤ Cconst d N δ * (2 : ℝ) ^ ((N : ℝ) * S) := by nlinarith
    nlinarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hmax : max (d : ℝ) X ≤ d * X := max_le (by nlinarith) (by nlinarith)
  have hlogX : Real.logb 2 (d * X) =
      2 * Real.logb 2 d + d * Real.logb 2 K + (2 * d + 1) * Real.logb 2 ((N : ℝ) + 1) + N * S := by
    rw [hX]
    unfold Cconst
    have hN1' : (0 : ℝ) < (N : ℝ) + 1 := by linarith
    have hK0 : 0 < K := by linarith
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_rpow (by norm_num) (by norm_num)]
    rw [← hK]; push_cast; ring
  have hlogT : Real.logb 2 (Tmax N d) ≤ Real.logb 2 (d * X) := by
    rcases Nat.eq_zero_or_pos (Tmax N d) with h0 | h0
    · rw [h0]; simp; exact Real.logb_nonneg (by norm_num) (by nlinarith)
    exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) (hTmax.trans hmax)
  rw [div_le_iff₀ hN0]
  have hlog2 : Real.logb 2 ((N : ℝ) + 1) = Real.log ((N : ℝ) + 1) / Real.log 2 := rfl
  have hN' : A / N + Bc * (Real.log ((N : ℝ) + 1) / N) < ε / 2 := hN
  have key : A + (2 * d + 1) * Real.logb 2 ((N : ℝ) + 1) ≤ ε / 2 * N := by
    have e : A / N + Bc * (Real.log ((N : ℝ) + 1) / N) =
        (A + (2 * d + 1) * Real.logb 2 ((N : ℝ) + 1)) / N := by
      rw [hlog2, hBc]; field_simp
    rw [e, div_lt_iff₀ hN0] at hN'
    linarith
  have hSle : S * N ≤ (PhiStar d + ε / 2) * N := mul_le_mul_of_nonneg_right hS hN0.le
  nlinarith [hlogX, hlogT]

/-- **Theorem 1.** For every integer `d ≥ 2`, `R(d) ≤ Φ_d^*`, and `Φ_d` is continuous. -/
theorem rate_le_PhiStar {d : ℕ} (hd : 2 ≤ d) : rate d ≤ PhiStar d := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le
  · exact isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall (fun N => rate_seq_nonneg N d))
  · exact eventually_rate_le hd hε

end InfoTheory.PaperProofs.CoverFreeFamilyRateBounds
