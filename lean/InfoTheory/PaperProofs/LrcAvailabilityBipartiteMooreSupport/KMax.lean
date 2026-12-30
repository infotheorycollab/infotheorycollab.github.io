import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Blocks

/-! Theorem 4: the exact maximum dimension for `r = t = 2`, and the structure at `k = n/2`. -/

open Finset Module

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

open scoped Classical

variable {F ι : Type*} [Field F] [Fintype ι]

/-- `2k ≤ n`, and `2k = n` forces every component to have twice as many coordinates as its rank. -/
theorem two_dim_le {C : Submodule F (ι → F)} (hC : HasAvailability C 2 2) :
    2 * finrank F C ≤ Fintype.card ι ∧ (2 * finrank F C = Fintype.card ι →
      ∀ K : Comp C 2, (compSet K).card = 2 * localRank C 2 (compSet K)) := by
  have hT := hC.twoChecks le_rfl
  have h1 := dim_add_totalRank_le C 2
  have h2 : ∀ K : Comp C 2, (compSet K).card ≤ 2 * localRank C 2 (compSet K) := fun K =>
    card_le_mul_rank le_rfl hT (compSet_closed K)
  have h3 : ∑ K : Comp C 2, (compSet K).card ≤ ∑ K : Comp C 2, 2 * localRank C 2 (compSet K) :=
    Finset.sum_le_sum fun K _ => h2 K
  rw [← Finset.mul_sum, sum_card_compSet] at h3
  change _ ≤ 2 * totalRank C 2 at h3
  refine ⟨by omega, fun h K => ?_⟩
  have h4 : ∑ K : Comp C 2, (compSet K).card = ∑ K : Comp C 2, 2 * localRank C 2 (compSet K) := by
    rw [← Finset.mul_sum, sum_card_compSet]
    change _ = 2 * totalRank C 2
    omega
  exact (Finset.sum_eq_sum_iff_of_le fun K _ => h2 K).mp h4 K (Finset.mem_univ K)

theorem six_dvd_of_half {C : Submodule F (ι → F)} (hC : HasAvailability C 2 2)
    (h : 2 * finrank F C = Fintype.card ι) :
    6 * Fintype.card (Comp C 2) = Fintype.card ι := by
  rw [← sum_card_compSet C 2, Finset.sum_congr rfl fun K _ =>
    (k4_classification le_rfl hC K ((two_dim_le hC).2 h K)).1]
  simp [mul_comm]

/-- The code whose rescaled blocks lie in `D`. -/
def scaledCode {β κ : Type*} (D : Submodule F (κ → F)) (E : β × κ ≃ ι) (ν : ι → F) :
    Submodule F (ι → F) where
  carrier := {x | ∀ b, (fun a => ν (E (b, a)) * x (E (b, a))) ∈ D}
  zero_mem' := fun b => by
    have : (fun a => ν (E (b, a)) * (0 : ι → F) (E (b, a))) = 0 := by funext a; simp
    rw [this]; exact D.zero_mem
  add_mem' := fun {x y} hx hy b => by
    have : (fun a => ν (E (b, a)) * (x + y) (E (b, a))) =
        (fun a => ν (E (b, a)) * x (E (b, a))) + fun a => ν (E (b, a)) * y (E (b, a)) := by
      funext a; simp [mul_add]
    rw [this]; exact D.add_mem (hx b) (hy b)
  smul_mem' := fun s x hx b => by
    have : (fun a => ν (E (b, a)) * (s • x) (E (b, a))) =
        s • fun a => ν (E (b, a)) * x (E (b, a)) := by
      funext a; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this]; exact D.smul_mem s (hx b)

theorem finrank_scaledCode {β κ : Type*} [Fintype β] [Fintype κ] (D : Submodule F (κ → F))
    (E : β × κ ≃ ι) {ν : ι → F} (hν : ∀ i, ν i ≠ 0) :
    finrank F (scaledCode D E ν) = Fintype.card β * finrank F D := by
  rw [← finrank_blockCode (β := β) D]
  refine LinearEquiv.finrank_eq
    { toFun := fun x => ⟨fun p => ν (E p) * (x : ι → F) (E p), x.2⟩
      map_add' := fun x y => Subtype.ext (by funext p; simp [mul_add])
      map_smul' := fun s x => Subtype.ext (by
        funext p; simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring)
      invFun := fun y => ⟨fun i => (ν i)⁻¹ * (y : β × κ → F) (E.symm i), fun b => by
        have : (fun a => ν (E (b, a)) * ((ν (E (b, a)))⁻¹ *
            (y : β × κ → F) (E.symm (E (b, a))))) = fun a => (y : β × κ → F) (b, a) := by
          funext a; rw [Equiv.symm_apply_apply, mul_inv_cancel_left₀ (hν _)]
        exact this ▸ y.2 b⟩
      left_inv := fun x => Subtype.ext (by
        funext i; simp only [Equiv.apply_symm_apply]; rw [inv_mul_cancel_left₀ (hν i)])
      right_inv := fun y => Subtype.ext (by
        funext p; simp only [Equiv.symm_apply_apply]; rw [mul_inv_cancel_left₀ (hν _)]) }

/-- Theorem 4, uniqueness: an `(n, n/2, 2, 2)` code is, up to a permutation and a nonzero scaling
of the coordinates, a direct sum of copies of the `K₄` cycle-space code. -/
theorem half_rate_unique {C : Submodule F (ι → F)} (hC : HasAvailability C 2 2)
    (h : 2 * finrank F C = Fintype.card ι) :
    ∃ (c : ℕ) (e : Fin c × Fin 6 ≃ ι) (ν : ι → F), (∀ i, ν i ≠ 0) ∧
      ∀ x, x ∈ C ↔ (fun p => ν (e p) * x (e p)) ∈ blockCode (Fin c) (k4Code F) := by
  have h6 := six_dvd_of_half hC h
  have hb := fun K : Comp C 2 =>
    (k4_classification le_rfl hC K ((two_dim_le hC).2 h K)).2.2.2
  choose e μ he heV hμ hw using hb
  let E₀ : Comp C 2 × Fin 6 → ι := fun p => e p.1 p.2
  have hE : Function.Bijective E₀ := by
    refine (Fintype.bijective_iff_injective_and_card E₀).mpr ⟨?_, by
      rw [Fintype.card_prod, Fintype.card_fin, ← h6, mul_comm]⟩
    rintro ⟨K, a⟩ ⟨K', a'⟩ hp
    have h1 : e K a ∈ compSet K := heV K ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
    have h2 : e K' a' ∈ compSet K' := heV K' ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a')
    change e K a = e K' a' at hp
    rw [hp] at h1
    obtain rfl : K = K' := (mem_compSet.mp h1).symm.trans (mem_compSet.mp h2)
    rw [he K hp]
  let E : Comp C 2 × Fin 6 ≃ ι := Equiv.ofBijective E₀ hE
  let ν : ι → F := fun i => (μ (E.symm i).1 (E.symm i).2)⁻¹
  have hν : ∀ K a, ν (e K a) = (μ K a)⁻¹ := fun K a => by
    have : E.symm (e K a) = (K, a) := E.symm_apply_eq.mpr rfl
    simp only [ν, this]
  have hν0 : ∀ i, ν i ≠ 0 := fun i => inv_ne_zero (hμ _ _)
  let T : Submodule F (ι → F) := scaledCode (k4Code F) E ν
  have hTk : finrank F T = 3 * Fintype.card (Comp C 2) := by
    rw [finrank_scaledCode _ _ hν0, finrank_k4Code, mul_comm]
  have hCT : C ≤ T := by
    intro x hx
    intro K y
    -- the dual vector with values `(μ c)⁻¹ (y_a - y_b)` on the block
    let w : ι → F := fun i => if i ∈ compSet K then
      ν i * (y (k4l (E.symm i).2) - y (k4r (E.symm i).2)) else 0
    have hwe : ∀ a, w (e K a) = (μ K a)⁻¹ * (y (k4l a) - y (k4r a)) := fun a => by
      have h1 : e K a ∈ compSet K := heV K ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a)
      have h2 : E.symm (e K a) = (K, a) := E.symm_apply_eq.mpr rfl
      simp only [w, if_pos h1, hν, h2]
    have hwd : w ∈ dualCode C := by
      have h1 : w ∈ Submodule.span F (checksIn C 2 (compSet K)) := by
        rw [hw K]
        refine ⟨fun i hi => ?_, y, fun a => ?_⟩
        · by_contra hn
          exact (mem_supp w i).mp hi (if_neg hn)
        · rw [hwe, mul_inv_cancel_left₀ (hμ K a)]
      have h2 : Submodule.span F (checksIn C 2 (compSet K)) ≤ dualCode C :=
        Submodule.span_le.mpr fun g (hg : g ∈ checksIn C 2 (compSet K)) => hg.1.1
      exact h2 h1
    have h1 := hwd x hx
    have h2 : ∑ i, w i * x i = ∑ a, w (e K a) * x (e K a) := by
      rw [← Finset.sum_subset (Finset.subset_univ (compSet K)) (fun i _ hi => by
        simp only [w, if_neg hi, zero_mul]), ← heV K, Finset.sum_image fun a _ b _ hab => he K hab]
    rw [h2] at h1
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) h1
    change (y (k4l a) - y (k4r a)) * (ν (e K a) * x (e K a)) = _
    rw [hwe, hν]; ring
  have hCeq : C = T := Submodule.eq_of_le_of_finrank_eq hCT (by rw [hTk]; omega)
  let f : Comp C 2 ≃ Fin (Fintype.card (Comp C 2)) := Fintype.equivFin _
  refine ⟨_, (f.symm.prodCongr (Equiv.refl _)).trans E, ν, hν0, fun x => ?_⟩
  have h1 : x ∈ C ↔ x ∈ T := by rw [← hCeq]
  rw [h1]
  constructor
  · intro hx b; exact hx (f.symm b)
  · intro hx K
    have h2 := hx (f K)
    have h3 : (fun a => ν (E (K, a)) * x (E (K, a))) =
        fun a => ν (E (f.symm (f K), a)) * x (E (f.symm (f K), a)) := by
      rw [Equiv.symm_apply_apply]
    rw [h3]; exact h2

/-- The value of `k_max(n, 2, 2)`. -/
def kFormula (n : ℕ) : ℕ := if n ≤ 2 then 0 else if 6 ∣ n then n / 2 else (n - 1) / 2

theorem dim_le_kFormula {n : ℕ} (hn : 1 ≤ n) {C : Submodule F (ι → F)} (hc : Fintype.card ι = n)
    (hC : HasAvailability C 2 2) : finrank F C ≤ kFormula n := by
  have h1 := two_dim_le hC
  have h2 : ¬ 6 ∣ n → 2 * finrank F C ≠ n := fun h6 h => h6 ⟨_, (hc ▸ six_dvd_of_half hC
    (h.trans hc.symm)).symm⟩
  rw [hc] at h1
  have h1' := h1.1
  unfold kFormula
  split_ifs with h3 h4
  · have := h2 (by omega); omega
  · omega
  · have := h2 h4; omega

theorem bot_availability {r t : ℕ} : HasAvailability (⊥ : Submodule F (ι → F)) r t := by
  intro i
  exact ⟨fun _ => ∅, fun _ => ⟨by simp, recoverable_of_determined (by simp) fun c hc _ => by
    rw [(Submodule.mem_bot F).mp hc]; rfl⟩, fun _ _ _ => Finset.disjoint_empty_left _⟩

/-- A code on `s ≤ 5` coordinates over `𝔽₅` attaining the formula. -/
theorem small_code [Fact (Nat.Prime 5)] {s : ℕ} (hs : s ≤ 5) : ∃ C : Submodule (ZMod 5) (Fin s → ZMod 5),
    HasAvailability C 2 2 ∧ finrank (ZMod 5) C = if s ≤ 2 then 0 else (s - 1) / 2 := by
  have hx : Function.Injective (fun i : Fin s => ((i : ℕ) : ZMod 5)) := by
    intro i j hij
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hij
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext this
  by_cases h2 : s ≤ 2
  · exact ⟨⊥, bot_availability, by rw [if_pos h2]; exact finrank_bot _ _⟩
  by_cases h4 : s ≤ 4
  · obtain ⟨h1, h3, -⟩ := rsCode_spec (k := 1) (t := 2) one_pos hx (by simp; omega) (by simp; omega)
    refine ⟨_, fun i => ?_, by rw [h1, if_neg h2]; omega⟩
    obtain ⟨R, hR, hd⟩ := h3 i
    exact ⟨R, fun a => ⟨(hR a).1.trans (by norm_num), (hR a).2⟩, hd⟩
  · obtain ⟨h1, h3, -⟩ := rsCode_spec (k := 2) (t := 2) two_pos hx (by simp; omega) (by simp; omega)
    exact ⟨_, h3, by rw [h1, if_neg h2]; omega⟩

/-- Theorem 4, first part: `k_max(n, 2, 2)` for every `n ≥ 1`. -/
theorem kmax_formula {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest (dimSet n 2 2) (kMax n 2 2) ∧ kMax n 2 2 = kFormula n := by
  have hg : IsGreatest (dimSet n 2 2) (kFormula n) := by
    constructor
    · have := Fact.mk Nat.prime_five
      obtain ⟨C, hC, hCk⟩ := small_code (s := n % 6) (by omega)
      refine mem_dimSet (ι := Fin (n / 6) × Fin 6 ⊕ Fin (n % 6)) (by simp; omega)
        (sumCode (blockCode (Fin (n / 6)) (k4Code (ZMod 5))) C) ?_
        (availability_sumCode (availability_blockCode (k4_availability _)) hC)
      rw [finrank_sumCode, finrank_blockCode, finrank_k4Code, hCk, Fintype.card_fin]
      unfold kFormula
      split_ifs <;> omega
    · rintro k ⟨F, _, _, C, h1, h2⟩
      rw [← h1]
      exact dim_le_kFormula hn (Fintype.card_fin n) h2
  have he : kMax n 2 2 = kFormula n := hg.csSup_eq
  exact ⟨he ▸ hg, he⟩

/-- Theorem 4, last part: `d_max(6c, 3c, 2, 2) = 3 = D` for all `c ≥ 1`. -/
theorem half_rate_distance {c : ℕ} (hc : 1 ≤ c) :
    IsGreatest (distSet (6 * c) (3 * c) 2 2) (dMax (6 * c) (3 * c) 2 2) ∧
      dMax (6 * c) (3 * c) 2 2 = 3 ∧ boundD (6 * c) (3 * c) 2 = 3 := by
  have := Fact.mk Nat.prime_two
  have hj : jPar (3 * c) 2 = 3 * c - 1 := by
    have := jPar_crit (r := 2) (j := 3 * c - 1) le_rfl
    rwa [show 1 + (3 * c - 1) * (2 - 1) = 3 * c by omega] at this
  have hk : finrank (ZMod 2) (blockCode (Fin c) (k4Code (ZMod 2))) = 3 * c := by
    rw [finrank_blockCode, finrank_k4Code, Fintype.card_fin, mul_comm]
  have hav : HasAvailability (blockCode (Fin c) (k4Code (ZMod 2))) 2 2 :=
    availability_blockCode (k4_availability _)
  have hlow : 3 ≤ minDist (blockCode (Fin c) (k4Code (ZMod 2))) := by
    refine le_minDist (by omega) fun x hx h0 => ?_
    obtain ⟨⟨b, i⟩, hi⟩ : ∃ p, x p ≠ 0 := by
      by_contra h; push Not at h; exact h0 (funext h)
    by_contra hlt
    let Y : Finset (Fin 6) := supp (fun i => x (b, i))
    have hY : Y.card ≤ 2 := by
      have : Y.card ≤ (supp x).card := by
        refine Finset.card_le_card_of_injOn (fun i => (b, i)) (fun i hi => ?_)
          (fun i _ j _ h => (Prod.ext_iff.mp h).2)
        simpa [Y] using hi
      omega
    obtain ⟨Z, hZ, hZc⟩ := Finset.exists_superset_card_eq (s := Y) (n := 2) hY (by simp)
    obtain ⟨e, e', -, rfl⟩ := Finset.card_eq_two.mp hZc
    have := k4_two (hx b) e e' fun a h1 h2 => by
      by_contra h
      have := hZ ((mem_supp _ a).mpr h)
      simp [h1, h2] at this
    exact hi (congrFun this i)
  have hup := converse le_rfl (hav.twoChecks le_rfl) hk (by omega)
  rw [hj] at hup
  simp only [Fintype.card_prod, Fintype.card_fin] at hup
  have h3 : minDist (blockCode (Fin c) (k4Code (ZMod 2))) = 3 := by omega
  obtain ⟨g1, g2⟩ := dMax_eq le_rfl le_rfl (by omega : 2 ≤ 3 * c)
    (mem_distSet (n := 6 * c) (by simp [mul_comm]) _ hk hav h3) (by rw [hj]; omega)
  have hD : boundD (6 * c) (3 * c) 2 = 3 := by unfold boundD; rw [hj]; omega
  exact ⟨g1, by rw [hD] at g2; exact_mod_cast g2, hD⟩

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
