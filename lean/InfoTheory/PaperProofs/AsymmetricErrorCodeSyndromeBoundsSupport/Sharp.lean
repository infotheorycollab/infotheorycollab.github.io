import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.SingleClass

/-!
# Theorem 2(2): sharpness of the factor `1/2` in the inverse theorem

For an odd prime `q ≥ 5`, the labels `a_i = (i, i^2, 0)` (`1 ≤ i ≤ q-1`) and `a_q = (0, 0, 1)` in
`K = 𝔽_q^2 × ℤ_3` form an admissible tuple of length `n = q` generating `K`, with
`n^2 P_*(a) → 1/2`, `n^2 L(a) → 1`, and `μ_a(𝔽_q^2 × {2}) = 0` while the uniform measure gives
this set mass `1/3`.
-/

open Finset Real

set_option linter.unusedSectionVars false

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

namespace Sharp

variable (q : ℕ)

/-- The group `𝔽_q^2 × ℤ_3`. -/
abbrev HH := ZMod q × ZMod q × ZMod 3

/-- The sharpness labels. -/
def lab (i : ℕ) : HH q := if i = q then (0, 0, 1) else ((i : ZMod q), (i : ZMod q) ^ 2, 0)

variable {q}

theorem syn_fst (x : Finset ℕ) : (syn (lab q) x).1 = (syn (parab q) (x.erase q)).1 := by
  unfold syn
  rw [Prod.fst_sum, Prod.fst_sum]
  by_cases hq : q ∈ x
  · rw [← add_sum_erase x _ hq]; simp [lab]
    exact sum_congr rfl fun i hi => by simp [(mem_erase.1 hi).1, parab]
  · rw [erase_eq_of_notMem hq]
    exact sum_congr rfl fun i hi => by
      have : i ≠ q := fun h => hq (h ▸ hi)
      simp [lab, this, parab]

theorem syn_snd_fst (x : Finset ℕ) : (syn (lab q) x).2.1 = (syn (parab q) (x.erase q)).2 := by
  unfold syn
  rw [Prod.snd_sum, Prod.fst_sum, Prod.snd_sum]
  by_cases hq : q ∈ x
  · rw [← add_sum_erase x _ hq]; simp [lab]
    exact sum_congr rfl fun i hi => by simp [(mem_erase.1 hi).1, parab]
  · rw [erase_eq_of_notMem hq]
    exact sum_congr rfl fun i hi => by
      have : i ≠ q := fun h => hq (h ▸ hi)
      simp [lab, this, parab]

theorem syn_snd_snd (x : Finset ℕ) :
    (syn (lab q) x).2.2 = if q ∈ x then 1 else 0 := by
  unfold syn
  rw [Prod.snd_sum, Prod.snd_sum]
  have : ∀ i ∈ x, (lab q i).2.2 = if i = q then 1 else 0 := by
    intro i _; by_cases h : i = q <;> simp [lab, h]
  rw [sum_congr rfl this, sum_ite_eq']

variable [hq : Fact q.Prime]

theorem admissible (hq5 : 5 ≤ q) : Admissible (lab q) (Icc 1 q) := by
  intro A hA B hB hAc hBc h
  have hpar := parab_admissible q (by omega) (q - 1) (by omega)
  have hτ := congrArg (fun g : HH q => g.2.2) h
  simp only [syn_snd_snd] at hτ
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have hiff : q ∈ A ↔ q ∈ B := by
    by_cases ha : q ∈ A <;> by_cases hb : q ∈ B <;> simp_all
  have hsub : ∀ X ⊆ Icc 1 q, X.erase q ⊆ Icc 1 (q - 1) := by
    intro X hX i hi
    obtain ⟨hiq, hiX⟩ := mem_erase.1 hi
    have := mem_Icc.1 (hX hiX)
    exact mem_Icc.2 ⟨this.1, by omega⟩
  have hpe : syn (parab q) (A.erase q) = syn (parab q) (B.erase q) := by
    have h1 := congrArg (fun g : HH q => g.1) h
    have h2 := congrArg (fun g : HH q => g.2.1) h
    simp only [syn_fst, syn_snd_fst] at h1 h2
    exact Prod.ext h1 h2
  have he := hpar _ (hsub A hA) _ (hsub B hB) ((card_erase_le).trans hAc)
    ((card_erase_le).trans hBc) hpe
  by_cases ha : q ∈ A
  · rw [← insert_erase ha, ← insert_erase (hiff.1 ha), he]
  · rw [← erase_eq_of_notMem ha, ← erase_eq_of_notMem (mt hiff.2 ha), he]

theorem odd_card (hq2 : q ≠ 2) : Odd (Fintype.card (HH q)) := by
  have h := hq.out.eq_two_or_odd'.resolve_left hq2
  simp only [Fintype.card_prod, ZMod.card]
  exact h.mul (h.mul (by decide))

/-- The labels generate all of `𝔽_q^2 × ℤ_3`. -/
theorem genSet_eq_univ (hq5 : 5 ≤ q) : genSet (lab q) (Icc 1 q) = univ := by
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hmem : ∀ i ∈ Icc 1 q, lab q i ∈ AddSubgroup.closure (lab q '' (Icc 1 q : Set ℕ)) :=
    fun i hi => AddSubgroup.subset_closure ⟨i, hi, rfl⟩
  have h1 := hmem 1 (by simp; omega)
  have h2' := hmem 2 (by simp; omega)
  have hqq := hmem q (by simp; omega)
  have hl1 : lab q 1 = (1, 1, 0) := by simp [lab, show (1 : ℕ) ≠ q by omega]
  have hl2 : lab q 2 = (2, 4, 0) := by
    simp only [lab, show (2 : ℕ) ≠ q by omega, if_false]; norm_num
  have hlq : lab q q = (0, 0, 1) := by simp [lab]
  rw [hl1] at h1; rw [hl2] at h2'; rw [hlq] at hqq
  ext ⟨x, y, z⟩
  simp only [mem_univ, iff_true]
  rw [mem_genSet]
  set α : ZMod q := 2 * x - y
  set β : ZMod q := (y - x) * 2⁻¹
  have hg : ((x, y, z) : HH q) =
      α.val • ((1, 1, 0) : HH q) + β.val • ((2, 4, 0) : HH q) + z.val • ((0, 0, 1) : HH q) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst]
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one, mul_zero, add_zero]
      rw [show β * 2 = y - x by rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]]; ring
    · simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst]
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_one, mul_zero, add_zero]
      rw [show β * 4 = 2 * (y - x) by
        rw [show (4 : ZMod q) = 2 * 2 by norm_num, ← mul_assoc, mul_assoc (y - x),
          inv_mul_cancel₀ h2]; ring]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd]
      simp only [nsmul_eq_mul, ZMod.natCast_zmod_val, mul_zero, mul_one, zero_add]
  rw [hg]
  exact add_mem (add_mem (AddSubgroup.nsmul_mem _ h1 _) (AddSubgroup.nsmul_mem _ h2' _))
    (AddSubgroup.nsmul_mem _ hqq _)

/-- The set `𝔽_q^2 × {0, 1}` containing every syndrome. -/
def S01 : Finset (HH q) := (univ : Finset (ZMod q)) ×ˢ ((univ : Finset (ZMod q)) ×ˢ {0, 1})

/-- The set `E = 𝔽_q^2 × {2}`. -/
def E2 : Finset (HH q) := (univ : Finset (ZMod q)) ×ˢ ((univ : Finset (ZMod q)) ×ˢ {2})

theorem syn_mem_S01 (x : Finset ℕ) : syn (lab q) x ∈ S01 := by
  simp only [S01, mem_product, mem_univ, true_and, mem_insert, mem_singleton]
  rw [syn_snd_snd]; split_ifs <;> simp

theorem syn_not_mem_E2 (x : Finset ℕ) : syn (lab q) x ∉ E2 := by
  simp only [E2, mem_product, mem_univ, true_and, mem_singleton]
  rw [syn_snd_snd]; split_ifs <;> decide

/-- `n^2 P_*(a) ≥ 1/2` for every `q`. -/
theorem peak_lower : ∃ s : HH q, (1 : ℝ) / 2 ≤ (q : ℝ) ^ 2 * mu (lab q) (Icc 1 q) s := by
  have hsum : 2 ^ (Icc 1 q).card = ∑ s ∈ S01, (fiber (lab q) (Icc 1 q) s).card := by
    rw [← card_powerset]
    exact card_eq_sum_card_fiberwise (f := syn (lab q)) (fun x _ => syn_mem_S01 x)
  have hne : (S01 : Finset (HH q)).Nonempty := ⟨syn (lab q) ∅, syn_mem_S01 ∅⟩
  obtain ⟨s, -, hs⟩ := exists_large_fiber_in (lab q) (Icc 1 q) S01 hne _ hsum.le
  have hcard : (S01 : Finset (HH q)).card = q * (q * 2) := by
    simp [S01, card_product, ZMod.card]
  rw [hcard, Nat.card_Icc, Nat.add_sub_cancel] at hs
  refine ⟨s, ?_⟩
  unfold mu
  rw [Nat.card_Icc, Nat.add_sub_cancel]
  have hr : ((2 ^ q : ℕ) : ℝ) ≤ ((q * (q * 2) * (fiber (lab q) (Icc 1 q) s).card : ℕ) : ℝ) := by
    exact_mod_cast hs
  push_cast at hr
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  linarith

/-- `μ_a(𝔽_q^2 × {2}) = 0` while `|E| / |K| = 1/3`: `d_TV(μ_a, Unif(K)) ≥ 1/3`. -/
theorem tv_witness :
    ∑ g ∈ E2, mu (lab q) (Icc 1 q) g = 0 ∧ 3 * (E2 : Finset (HH q)).card = Fintype.card (HH q) := by
  constructor
  · refine sum_eq_zero fun g hg => ?_
    have : fiber (lab q) (Icc 1 q) g = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      exact syn_not_mem_E2 x ((mem_fiber.1 hx).2 ▸ hg)
    unfold mu; rw [this, card_empty, Nat.cast_zero, zero_div]
  · simp [E2, card_product, ZMod.card]; ring

/-- Upper bound: `μ_a(s) ≤ P_*(a_J)/2` with `J = [q-1]` admissible. -/
theorem peak_upper (hq5 : 5 ≤ q) (hbig : 10 ^ 4 ≤ q - 1) (s : HH q) :
    ((q : ℝ) - 1) ^ 2 * (2 * mu (lab q) (Icc 1 q) s) ≤
      1 + 6300 * (log ((q : ℝ) - 1) / ((q : ℝ) - 1)) := by
  set U := Icc 1 q
  have hD : ({q} : Finset ℕ) ⊆ U := by simp [U]; omega
  have hJ : U \ {q} = Icc 1 (q - 1) := by
    ext i; simp [U]; omega
  have hout : lab q q ∉ genSet (lab q) (U \ {q}) := by
    intro h
    rw [mem_genSet] at h
    let τ : HH q →+ ZMod 3 := (AddMonoidHom.snd _ _).comp (AddMonoidHom.snd _ _)
    have hle : AddSubgroup.closure (lab q '' ((U \ {q} : Finset ℕ) : Set ℕ)) ≤ τ.ker := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨i, hi, rfl⟩
      have hiq : i ≠ q := by simp at hi; exact hi.2
      simp [τ, lab, hiq]
    have := hle h
    simp [τ, lab] at this
  have hhalf := mu_le_half_of_outside hD (mem_singleton_self q) hout s
  have hadm : Admissible (lab q) (U \ {q}) := fun A hA B hB =>
    admissible hq5 A (hA.trans sdiff_subset) B (hB.trans sdiff_subset)
  obtain ⟨u, hu⟩ := exists_mu_eq_Pstar (a := lab q) (U := U \ {q})
  have hcardJ : (U \ {q}).card = q - 1 := by rw [hJ, Nat.card_Icc]; omega
  have hup := adm_upper hadm (by omega) (lam := 1) (Or.inr ⟨rfl, Or.inr (odd_card (by omega))⟩) u
  rw [hcardJ, hu] at hup
  have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
  rw [hq1] at hup
  have h2 : 2 * mu (lab q) U s ≤ Pstar (lab q) (U \ {q}) := by linarith
  calc ((q : ℝ) - 1) ^ 2 * (2 * mu (lab q) U s) ≤ ((q : ℝ) - 1) ^ 2 * Pstar (lab q) (U \ {q}) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ ≤ _ := by linarith

/-- **Theorem 2(2) (sharpness of `1/2`).** For every prime `q ≥ 5` the tuple is admissible of
length `q`, generates the odd-order group `𝔽_q^2 × ℤ_3`, satisfies `q^2 P_* ≥ 1/2`,
`q^2 L ≥ 1`, and has `d_TV(μ_a, Unif(K)) ≥ 1/3`; and for every `ε > 0`, all large primes have
`q^2 P_*(a) ≤ 1/2 + ε` and `q^2 L(a) ≤ 1 + ε`. -/
theorem thm2_sharpness :
    (∀ (q : ℕ) [Fact q.Prime], 5 ≤ q →
      Admissible (lab q) (Icc 1 q) ∧ (Icc 1 q).card = q ∧ Odd (Fintype.card (HH q)) ∧
      genSet (lab q) (Icc 1 q) = univ ∧
      (∃ s, (1 : ℝ) / 2 ≤ (q : ℝ) ^ 2 * mu (lab q) (Icc 1 q) s) ∧
      1 ≤ (q : ℝ) ^ 2 * (energy (lab q) (Icc 1 q) / Nr (Icc 1 q) ^ 2) ∧
      (∑ g ∈ E2, mu (lab q) (Icc 1 q) g = 0 ∧ 3 * (E2 : Finset (HH q)).card = Fintype.card (HH q))) ∧
    ∀ ε : ℝ, 0 < ε → ∃ Q0 : ℕ, ∀ (q : ℕ) [Fact q.Prime], Q0 ≤ q →
      (∀ s, (q : ℝ) ^ 2 * mu (lab q) (Icc 1 q) s ≤ 1 / 2 + ε) ∧
      (q : ℝ) ^ 2 * (energy (lab q) (Icc 1 q) / Nr (Icc 1 q) ^ 2) ≤ 1 + ε := by
  constructor
  · intro q _ hq5
    have hadm := admissible hq5
    have hcard : (Icc 1 q).card = q := by rw [Nat.card_Icc]; omega
    refine ⟨hadm, hcard, odd_card (by omega), genSet_eq_univ hq5, peak_lower, ?_, tv_witness⟩
    obtain ⟨hE, -⟩ := lemma2_energy hadm
    have hN : Nr (Icc 1 q) = (q : ℝ) * ((q : ℝ) - 1) := by rw [Nr, hcard]
    have hNa : ((arcs (Icc 1 q)).card : ℝ) = Nr (Icc 1 q) := Nr_eq_arcs
    have hEN : Nr (Icc 1 q) ≤ energy (lab q) (Icc 1 q) := by
      rw [← hNa, hE]; push_cast; have : (0 : ℝ) ≤ invCount (lab q) (Icc 1 q) := by positivity
      have : (0 : ℝ) ≤ piCount (lab q) (Icc 1 q) := by positivity
      linarith
    have hq : (5 : ℝ) ≤ q := by exact_mod_cast hq5
    have hNpos : 0 < Nr (Icc 1 q) := by rw [hN]; nlinarith
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have : Nr (Icc 1 q) ^ 2 ≤ (q : ℝ) ^ 2 * Nr (Icc 1 q) := by
      rw [sq, hN]; nlinarith
    nlinarith
  · intro ε hε
    obtain ⟨N0, hN0⟩ := exists_N0 (min (ε / 8000) (1 / 100000)) (max (10 ^ 4 + 1) (22 / ε + 1))
      (lt_min (by positivity) (by norm_num))
    refine ⟨N0 + 1, fun q _ hq => ?_⟩
    obtain ⟨hB, h1, hz⟩ := hN0 (q - 1) (by omega)
    have hq1 : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ q)]; ring
    rw [hq1] at hB h1 hz
    have hB1 : (10 : ℝ) ^ 4 + 1 ≤ (q : ℝ) - 1 := (le_max_left _ _).trans hB
    have hB2 : 22 / ε + 1 ≤ (q : ℝ) - 1 := (le_max_right _ _).trans hB
    have hq5 : 5 ≤ q := by
      have : (5 : ℝ) ≤ q := by linarith
      exact_mod_cast this
    have hbig : 10 ^ 4 ≤ q - 1 := by
      have : ((10 ^ 4 : ℕ) : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by rw [hq1]; push_cast; linarith
      exact_mod_cast this
    set m : ℝ := (q : ℝ) - 1 with hmdef
    have hm0 : 0 < m := by linarith
    have hqm : (q : ℝ) = m + 1 := by rw [hmdef]; ring
    set Y := log m / m with hYdef
    have hY0 : 0 ≤ Y := logdiv_nonneg (by linarith)
    have hYe : Y ≤ ε / 8000 := hz.trans (min_le_left _ _)
    have hY5 : Y ≤ 1 / 100000 := hz.trans (min_le_right _ _)
    have h1m : 1 / m ≤ Y := by
      have := nine_lt_log (show (10 : ℝ) ^ 4 ≤ m by linarith)
      exact div_le_div_of_nonneg_right (by linarith) hm0.le
    have hεm : 22 ≤ ε * m := by
      have := (div_le_iff₀ hε).1 (by linarith : 22 / ε ≤ m); linarith
    constructor
    · intro s
      have hup := peak_upper hq5 hbig s
      rw [← hmdef] at hup
      have hmu0 := mu_nonneg (a := lab q) (U := Icc 1 q) s
      have hsq : (q : ℝ) ^ 2 ≤ m ^ 2 * (1 + 3 * Y) := by
        rw [hqm]
        have : 3 * m ≤ m ^ 2 * (3 * Y) := by
          have := mul_le_mul_of_nonneg_left h1m (by positivity : (0 : ℝ) ≤ 3 * m ^ 2)
          rw [show 3 * m ^ 2 * (1 / m) = 3 * m by field_simp] at this; nlinarith
        nlinarith
      have hstep : (q : ℝ) ^ 2 * mu (lab q) (Icc 1 q) s ≤
          (1 + 3 * Y) * (1 + 6300 * Y) / 2 := by
        have := mul_le_mul_of_nonneg_right hsq hmu0
        nlinarith [mul_le_mul_of_nonneg_left hup (by positivity : (0 : ℝ) ≤ 1 + 3 * Y)]
      have : (1 + 3 * Y) * (1 + 6300 * Y) / 2 ≤ 1 / 2 + ε := by nlinarith
      linarith
    · have hadm := admissible hq5
      have hcard : (Icc 1 q).card = q := by rw [Nat.card_Icc]; omega
      have hE := energy_le_lam hadm (lam := 1) (Or.inr ⟨rfl, Or.inr (odd_card (by omega))⟩)
      have hN : Nr (Icc 1 q) = (m + 1) * m := by rw [Nr, hcard, hqm]; ring
      rw [hN, hcard, hqm] at hE
      rw [hN, hqm, mul_div_assoc', div_le_iff₀ (by positivity)]
      have key : (m + 1) * m + 4 * (m + 1) + 2 ≤ (1 + ε) * m ^ 2 := by nlinarith
      have h2 : (m + 1) ^ 2 * energy (lab q) (Icc 1 q) ≤
          (m + 1) ^ 2 * ((1 + ε) * m ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith

end Sharp



end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
