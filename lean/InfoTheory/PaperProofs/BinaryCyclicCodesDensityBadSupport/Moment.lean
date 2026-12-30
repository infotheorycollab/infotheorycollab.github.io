import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Pointwise

/-!
# Theorem 2(b): the `L^θ`-moment product bound, and its `θ = 1` trace refinement
-/

open Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

noncomputable section
open Classical
open scoped Function

attribute [local instance] charTwo_of_algebra

/-- A splitting field with a primitive `B`-th root of unity (`B` odd). -/
lemma exists_field_primitive_root (B : ℕ) [NeZero B] (hB : Odd B) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra (ZMod 2) F) (ω : F),
      IsPrimitiveRoot ω B := by
  set n := ordTwo B with hn
  have hnpos : 0 < n := ordTwo_pos hB
  let K := GaloisField 2 n
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 n hnpos.ne'
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Kˣ)
  have hgK : orderOf g = 2 ^ n - 1 := by
    rw [hg, Nat.card_eq_fintype_card, Fintype.card_units, hcard]
  have hBdvd : B ∣ 2 ^ n - 1 := by
    have h1 : (2 : ZMod B) ^ n = 1 := by rw [hn, ordTwo]; exact pow_orderOf_eq_one _
    have h2 : (((2 ^ n - 1 : ℕ)) : ZMod B) = 0 := by
      rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rw [h1, sub_self]
    exact (CharP.cast_eq_zero_iff (ZMod B) B _).mp h2
  have hBne : B ≠ 0 := NeZero.ne B
  have hk : (2 ^ n - 1) / B ≠ 0 := by
    intro h0
    have := Nat.div_mul_cancel hBdvd
    rw [h0, zero_mul] at this
    have : 2 ≤ 2 ^ n := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hnpos
    omega
  have hord : orderOf (g ^ ((2 ^ n - 1) / B)) = B := by
    rw [orderOf_pow_of_dvd hk (by rw [hgK]; exact Nat.div_dvd_of_dvd hBdvd), hgK,
      Nat.div_div_self hBdvd (by
        have : 2 ≤ 2 ^ n := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hnpos
        omega)]
  refine ⟨K, inferInstance, inferInstance, inferInstance, ((g ^ ((2 ^ n - 1) / B) : Kˣ) : K), ?_⟩
  have hpr := IsPrimitiveRoot.orderOf (((g ^ ((2 ^ n - 1) / B) : Kˣ) : K))
  rwa [orderOf_units, hord] at hpr

/-- The trace factor `2^{G-1}/(2^G-1)`. -/
def trFac (G : ℕ) : ℝ := (2 : ℝ) ^ (G - 1) / (2 ^ G - 1)

lemma trFac_nonneg (G : ℕ) : 0 ≤ trFac G := by
  unfold trFac
  rcases Nat.eq_zero_or_pos G with h0 | hpos
  · subst h0; simp
  · have : (1 : ℝ) ≤ 2 ^ G := one_le_pow₀ (by norm_num)
    exact div_nonneg (by positivity) (by linarith)

lemma trFac_le_one (G : ℕ) : trFac G ≤ 1 := by
  unfold trFac
  rcases Nat.eq_zero_or_pos G with h0 | hpos
  · subst h0; simp
  · have h2 : (2 : ℝ) ^ G = 2 * 2 ^ (G - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h1 : (1 : ℝ) ≤ 2 ^ (G - 1) := one_le_pow₀ (by norm_num)
    rw [div_le_one (by linarith)]
    linarith

lemma trFac_le_two_thirds {G : ℕ} (hG : 2 ≤ G) : trFac G ≤ 2 / 3 := by
  unfold trFac
  have h2 : (2 : ℝ) ^ G = 2 * 2 ^ (G - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h1 : (2 : ℝ) ≤ 2 ^ (G - 1) := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (G - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [div_le_iff₀ (by linarith)]
  linarith

lemma betaLoc_nonneg (b g : ℕ) (a : ZMod b) : 0 ≤ betaLoc b g a := by
  unfold betaLoc; positivity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sum_crt_prod (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) [NeZero (∏ i, b i)]
    [∀ i, NeZero (b i)] (f : (i : ι) → ZMod (b i) → ℝ) :
    ∑ a : ZMod (∏ i, b i), ∏ i, f i (crt b hcop a i) = ∏ i, ∑ y : ZMod (b i), f i y := by
  rw [Fintype.prod_sum]
  exact Equiv.sum_comp (crt b hcop).toEquiv (fun v => ∏ i, f i (v i))

lemma relDist_le_of_mem_spec (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) [NeZero (∏ i, b i)]
    (hodd : Odd (∏ i, b i)) {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {ω : F}
    (hω : IsPrimitiveRoot ω (∏ i, b i)) (D : CyclicCode (∏ i, b i)) {a : ZMod (∏ i, b i)}
    (ha : a ∈ spec ω D) :
    D.relDist ≤ trFac (GFac b hcop a) * ∏ i, betaLoc (b i) (gFac b i) (crt b hcop a i) :=
  pointwise_bound b hcop hodd hω D ha

/-- Generic averaging over the spectrum. -/
lemma rate_mul_le_avg (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) [NeZero (∏ i, b i)]
    (hodd : Odd (∏ i, b i)) (D : CyclicCode (∏ i, b i)) (φ : ℝ → ℝ) (hφ0 : ∀ x, 0 ≤ x → 0 ≤ φ x)
    (hφ : ∀ x y, 0 ≤ x → x ≤ y → φ x ≤ φ y) (T : ZMod (∏ i, b i) → ℝ) (hT0 : ∀ a, 0 ≤ T a)
    (hT : ∀ a, φ (trFac (GFac b hcop a) * ∏ i, betaLoc (b i) (gFac b i) (crt b hcop a i)) ≤ T a) :
    D.rate * φ D.relDist ≤ (1 / ((∏ i, b i : ℕ) : ℝ)) * ∑ a, T a := by
  obtain ⟨F, _, _, _, ω, hω⟩ := exists_field_primitive_root (∏ i, b i) hodd
  have hBpos : (0 : ℝ) < ((∏ i, b i : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (∏ i, b i))
  have hdim : (D.dim : ℝ) ≤ (spec ω D).card := by exact_mod_cast dim_le_card_spec hω hodd D
  have hφδ : 0 ≤ φ D.relDist := hφ0 _ D.relDist_nonneg
  have hsum : ((spec ω D).card : ℝ) * φ D.relDist ≤ ∑ a, T a := by
    calc ((spec ω D).card : ℝ) * φ D.relDist = ∑ a ∈ spec ω D, φ D.relDist := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ spec ω D, T a := by
          refine Finset.sum_le_sum fun a ha => ?_
          exact (hφ _ _ D.relDist_nonneg (relDist_le_of_mem_spec b hcop hodd hω D ha)).trans (hT a)
      _ ≤ ∑ a, T a := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun a _ _ => hT0 a)
  unfold CyclicCode.rate
  calc (D.dim : ℝ) / ((∏ i, b i : ℕ) : ℝ) * φ D.relDist = (1 / ((∏ i, b i : ℕ) : ℝ)) * ((D.dim : ℝ) * φ D.relDist) := by ring
    _ ≤ (1 / ((∏ i, b i : ℕ) : ℝ)) * (((spec ω D).card : ℝ) * φ D.relDist) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hdim hφδ
    _ ≤ (1 / ((∏ i, b i : ℕ) : ℝ)) * ∑ a, T a := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- **Theorem 2(b), first inequality.** -/
theorem moment_bound_avg (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) [NeZero (∏ i, b i)]
    (hodd : Odd (∏ i, b i)) (D : CyclicCode (∏ i, b i)) {θ : ℝ} (hθ : 0 < θ) :
    D.rate * D.relDist ^ θ ≤ (1 / ((∏ i, b i : ℕ) : ℝ)) * ∑ a, trFac (GFac b hcop a) ^ θ *
      ∏ i, betaLoc (b i) (gFac b i) (crt b hcop a i) ^ θ := by
  refine rate_mul_le_avg b hcop hodd D (fun x => x ^ θ) (fun x hx => Real.rpow_nonneg hx θ)
    (fun x y hx hxy => Real.rpow_le_rpow hx hxy hθ.le) _
    (fun a => mul_nonneg (Real.rpow_nonneg (trFac_nonneg _) θ)
      (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (betaLoc_nonneg _ _ _) θ)) ?_
  intro a
  rw [Real.mul_rpow (trFac_nonneg _) (Finset.prod_nonneg fun i _ => betaLoc_nonneg _ _ _),
    Real.finsetProd_rpow _ _ (fun i _ => betaLoc_nonneg _ _ _)]

/-- **Theorem 2(b), second inequality** (product of local moments). -/
theorem moment_avg_le_prod (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) [NeZero (∏ i, b i)] [∀ i, NeZero (b i)]
    {θ : ℝ} (hθ : 0 < θ) :
    (1 / ((∏ i, b i : ℕ) : ℝ)) * ∑ a, trFac (GFac b hcop a) ^ θ *
      ∏ i, betaLoc (b i) (gFac b i) (crt b hcop a i) ^ θ ≤
    ∏ i, ((1 / (b i : ℝ)) * ∑ y : ZMod (b i), betaLoc (b i) (gFac b i) y ^ θ) := by
  have h1 : ∑ a, trFac (GFac b hcop a) ^ θ * ∏ i, betaLoc (b i) (gFac b i) (crt b hcop a i) ^ θ ≤
      ∑ a : ZMod (∏ i, b i), ∏ i, betaLoc (b i) (gFac b i) (crt b hcop a i) ^ θ := by
    refine Finset.sum_le_sum fun a _ => ?_
    have hp : 0 ≤ ∏ i, betaLoc (b i) (gFac b i) (crt b hcop a i) ^ θ :=
      Finset.prod_nonneg fun i _ => Real.rpow_nonneg (betaLoc_nonneg _ _ _) θ
    have ht : trFac (GFac b hcop a) ^ θ ≤ 1 :=
      Real.rpow_le_one (trFac_nonneg _) (trFac_le_one _) hθ.le
    nlinarith
  rw [sum_crt_prod b hcop (fun i y => betaLoc (b i) (gFac b i) y ^ θ)] at h1
  have e3 : ∏ i, (1 / (b i : ℝ)) = 1 / ((∏ i, b i : ℕ) : ℝ) := by
    push_cast; rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [Finset.prod_mul_distrib, e3]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- The indicator `1[h_i(a_i) = 1]`. -/
def hOne (b g : ℕ) (a : ZMod b) : ℝ := if hLoc b g a = 1 then 1 else 0

lemma trFac_le_split (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) (a : ZMod (∏ i, b i)) :
    trFac (GFac b hcop a) ≤ 2 / 3 + 1 / 3 * ∏ i, hOne (b i) (gFac b i) (crt b hcop a i) := by
  have hprod0 : 0 ≤ ∏ i, hOne (b i) (gFac b i) (crt b hcop a i) :=
    Finset.prod_nonneg fun i _ => by unfold hOne; split_ifs <;> norm_num
  rcases Nat.lt_or_ge (GFac b hcop a) 2 with hlt | hge
  · have hG01 : GFac b hcop a = 0 ∨ GFac b hcop a = 1 := by omega
    rcases hG01 with h | h
    · have h0 : trFac 0 = 0 := by unfold trFac; norm_num
      rw [h, h0]; linarith [hprod0]
    · have hall : ∀ i, hLoc (b i) (gFac b i) (crt b hcop a i) = 1 := by
        intro i
        have : hLoc (b i) (gFac b i) (crt b hcop a i) ∣ GFac b hcop a := Finset.dvd_lcm (mem_univ i)
        rw [h] at this
        exact Nat.dvd_one.mp this
      have : ∏ i, hOne (b i) (gFac b i) (crt b hcop a i) = 1 :=
        Finset.prod_eq_one fun i _ => by unfold hOne; rw [if_pos (hall i)]
      rw [this, h]; unfold trFac; norm_num
  · have := trFac_le_two_thirds hge
    linarith

/-- **Theorem 2(b), `θ = 1` trace refinement.** -/
theorem trace_theta_one (b : ι → ℕ) (hcop : Pairwise (Nat.Coprime on b)) [NeZero (∏ i, b i)] [∀ i, NeZero (b i)]
    (hodd : Odd (∏ i, b i)) (D : CyclicCode (∏ i, b i)) :
    D.rate * D.relDist ≤
      2 / 3 * ∏ i, ((1 / (b i : ℝ)) * ∑ y : ZMod (b i), betaLoc (b i) (gFac b i) y) +
      1 / 3 * ∏ i, ((1 / (b i : ℝ)) * ∑ y : ZMod (b i),
        betaLoc (b i) (gFac b i) y * hOne (b i) (gFac b i) y) := by
  set P := fun a : ZMod (∏ i, b i) => ∏ i, betaLoc (b i) (gFac b i) (crt b hcop a i)
  set Q := fun a : ZMod (∏ i, b i) =>
    ∏ i, (betaLoc (b i) (gFac b i) (crt b hcop a i) * hOne (b i) (gFac b i) (crt b hcop a i))
  have hP0 : ∀ a, 0 ≤ P a := fun a => Finset.prod_nonneg fun i _ => betaLoc_nonneg _ _ _
  have hQ0 : ∀ a, 0 ≤ Q a := fun a => Finset.prod_nonneg fun i _ =>
    mul_nonneg (betaLoc_nonneg _ _ _) (by unfold hOne; split_ifs <;> norm_num)
  have h := rate_mul_le_avg b hcop hodd D id (fun x hx => hx) (fun x y _ hxy => hxy)
    (fun a => 2 / 3 * P a + 1 / 3 * Q a) (fun a => by have := hP0 a; have := hQ0 a; positivity)
    (by
      intro a
      simp only [id]
      have hs := trFac_le_split b hcop a
      have hQ : Q a = (∏ i, hOne (b i) (gFac b i) (crt b hcop a i)) * P a := by
        simp only [Q, P]; rw [Finset.prod_mul_distrib, mul_comm]
      rw [hQ]
      have := hP0 a
      nlinarith)
  simp only [id] at h
  refine h.trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have e1 : ∑ a, P a = ∏ i, ∑ y : ZMod (b i), betaLoc (b i) (gFac b i) y :=
    sum_crt_prod b hcop (fun i y => betaLoc (b i) (gFac b i) y)
  have e2 : ∑ a, Q a = ∏ i, ∑ y : ZMod (b i), betaLoc (b i) (gFac b i) y * hOne (b i) (gFac b i) y :=
    sum_crt_prod b hcop (fun i y => betaLoc (b i) (gFac b i) y * hOne (b i) (gFac b i) y)
  rw [e1, e2, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have e3 : ∏ i, (1 / (b i : ℝ)) = 1 / ((∏ i, b i : ℕ) : ℝ) := by
    push_cast; rw [Finset.prod_div_distrib, Finset.prod_const_one]
  rw [e3]; ring

end

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
