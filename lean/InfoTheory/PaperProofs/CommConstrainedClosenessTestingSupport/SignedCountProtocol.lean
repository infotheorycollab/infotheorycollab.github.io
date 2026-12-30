import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.SignedCountHelper
import InfoTheory.PaperProofs.CommConstrainedClosenessTestingSupport.PoissonChi2

open scoped BigOperators

namespace InfoTheory.PaperProofs.CommConstrainedClosenessTesting

/-! ### Conditional signed-count moments given bucket total `T_j = r` -/

/-- Biased `{+1, -1}` product weight for `r` i.i.d. signs with mean `u ∈ [-1, 1]`. -/
noncomputable def signProdProb (u : ℝ) {r : ℕ} (ξ : Fin r → Bool) : ℝ :=
  ∏ a : Fin r, if ξ a then (1 + u) / 2 else (1 - u) / 2

lemma signProdProb_nonneg {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) {r : ℕ} (ξ : Fin r → Bool) :
    0 ≤ signProdProb u ξ :=
  Finset.prod_nonneg fun a _ => by cases ξ a <;> simp <;> linarith

lemma sum_signProdProb (u : ℝ) (r : ℕ) :
    ∑ ξ : Fin r → Bool, signProdProb u ξ = 1 := by
  unfold signProdProb
  rw [← Fintype.prod_sum (fun (_ : Fin r) (b : Bool) => if b then (1 + u) / 2 else (1 - u) / 2)]
  refine Finset.prod_eq_one fun a _ => ?_
  simp; ring

/-- Bucket signed-collision statistic `Z_j = 1_{r ≥ 2} * (Y_j^2 - r) / r` for `ξ : Fin r → Bool`. -/
noncomputable def bucketStat {r : ℕ} (ξ : Fin r → Bool) : ℝ :=
  if 2 ≤ r then ((∑ a : Fin r, signVal (ξ a)) ^ 2 - (r : ℝ)) / (r : ℝ) else 0

/-- Expectation of a product of centered biased signs `η_a = ξ_a - u` over a `Finset (Fin r)`. -/
lemma sum_signProdProb_mul_centered (u : ℝ) {r : ℕ} (a : Fin r) :
    ∑ ξ : Fin r → Bool, signProdProb u ξ * (signVal (ξ a) - u) = 0 := by
  have hfac : ∀ ξ : Fin r → Bool,
      signProdProb u ξ * (signVal (ξ a) - u) =
      ∏ i : Fin r, (if ξ i then (1 + u) / 2 else (1 - u) / 2) *
        (if i = a then signVal (ξ i) - u else 1) := by
    intro ξ; unfold signProdProb
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun (i : Fin r) (b : Bool) =>
    (if b then (1 + u) / 2 else (1 - u) / 2) * (if i = a then signVal b - u else 1))]
  apply Finset.prod_eq_zero (Finset.mem_univ a)
  simp [signVal]; ring

lemma sum_signProdProb_mul_centered_sq (u : ℝ) {r : ℕ} (a : Fin r) :
    ∑ ξ : Fin r → Bool, signProdProb u ξ * (signVal (ξ a) - u) ^ 2 = 1 - u ^ 2 := by
  have hfac : ∀ ξ : Fin r → Bool,
      signProdProb u ξ * (signVal (ξ a) - u) ^ 2 =
      ∏ i : Fin r, (if ξ i then (1 + u) / 2 else (1 - u) / 2) *
        (if i = a then (signVal (ξ i) - u) ^ 2 else 1) := by
    intro ξ; unfold signProdProb
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun (i : Fin r) (b : Bool) =>
    (if b then (1 + u) / 2 else (1 - u) / 2) * (if i = a then (signVal b - u) ^ 2 else 1))]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
  have hrest : ∏ i ∈ Finset.univ.erase a,
      ∑ b : Bool, (if b then (1 + u) / 2 else (1 - u) / 2) * (if i = a then (signVal b - u) ^ 2 else 1) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hne : i ≠ a := (Finset.mem_erase.mp hi).1
    simp [hne]; ring
  rw [hrest, mul_one]
  simp [signVal]; ring

/-- General factorization for a product of functions of single coordinates under `signProdProb u`. -/
lemma sum_signProdProb_mul_prod (u : ℝ) {r : ℕ} (g : Fin r → Bool → ℝ) :
    ∑ ξ : Fin r → Bool, signProdProb u ξ * (∏ i : Fin r, g i (ξ i)) =
    ∏ i : Fin r, (((1 + u) / 2) * g i true + ((1 - u) / 2) * g i false) := by
  have hfac : ∀ ξ : Fin r → Bool,
      signProdProb u ξ * (∏ i : Fin r, g i (ξ i)) =
      ∏ i : Fin r, (if ξ i then (1 + u) / 2 else (1 - u) / 2) * g i (ξ i) := by
    intro ξ; unfold signProdProb; rw [← Finset.prod_mul_distrib]
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun (i : Fin r) (b : Bool) => (if b then (1 + u) / 2 else (1 - u) / 2) * g i b)]
  refine Finset.prod_congr rfl fun i _ => by simp

/-- Mean and conditional variance of `bucketStat ξ` for `r` i.i.d. `{+1, -1}` draws with mean `u ∈ [-1, 1]`. -/
lemma bucketStat_mean_and_var {u : ℝ} (hu1 : -1 ≤ u) (hu2 : u ≤ 1) (r : ℕ) :
    (∑ ξ : Fin r → Bool, signProdProb u ξ * bucketStat ξ) = clipCount r * u ^ 2 ∧
    (∑ ξ : Fin r → Bool, signProdProb u ξ * (bucketStat ξ - clipCount r * u ^ 2) ^ 2) ≤
      4 * clipCount r * u ^ 2 + 2 * (if 2 ≤ r then (1 : ℝ) else 0) := by
  classical
  by_cases hr2 : 2 ≤ r
  · have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hclip : clipCount r = (r : ℝ) - 1 := by
      unfold clipCount
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      exact max_eq_left (by linarith)
    -- Off-diagonal expansion: `(∑ ξ_a)^2 - r = ∑_{a ≠ b} ξ_a ξ_b`
    have hZ_eq : ∀ ξ : Fin r → Bool,
        bucketStat ξ = (1 / (r : ℝ)) * ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, signVal (ξ a) * signVal (ξ b) := by
      intro ξ
      unfold bucketStat
      rw [if_pos hr2, div_eq_inv_mul, ← one_div]
      congr 1
      have hsq : (∑ a : Fin r, signVal (ξ a)) ^ 2 =
          ∑ a : Fin r, (signVal (ξ a) ^ 2 + ∑ b ∈ Finset.univ.erase a, signVal (ξ a) * signVal (ξ b)) := by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun b => signVal (ξ a) * signVal (ξ b)) (Finset.mem_univ a), sq]
      rw [hsq, Finset.sum_add_distrib]
      have hdiag : ∑ a : Fin r, signVal (ξ a) ^ 2 = (r : ℝ) := by
        simp [signVal_sq]
      rw [hdiag]; ring
    -- Expectation of `ξ_a ξ_b` for `a ≠ b` is `u^2`
    have hexp_pair : ∀ a b : Fin r, a ≠ b →
        ∑ ξ : Fin r → Bool, signProdProb u ξ * (signVal (ξ a) * signVal (ξ b)) = u ^ 2 := by
      intro a b hab
      have hprod : ∀ ξ : Fin r → Bool,
          signVal (ξ a) * signVal (ξ b) =
          ∏ i : Fin r, if i = a then signVal (ξ i) else if i = b then signVal (ξ i) else 1 := by
        intro ξ
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
        have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
        rw [← Finset.mul_prod_erase _ _ hb_mem]
        have hrest : ∏ i ∈ (Finset.univ.erase a).erase b,
            (if i = a then signVal (ξ i) else if i = b then signVal (ξ i) else 1) = 1 :=
          Finset.prod_eq_one fun i hi => by
            have h1 : i ≠ b := (Finset.mem_erase.mp hi).1
            have h2 : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
            simp [h1, h2]
        rw [hrest, mul_one, if_pos rfl, if_neg hab.symm, if_pos rfl]
      simp_rw [hprod]
      rw [sum_signProdProb_mul_prod u (fun i s => if i = a then signVal s else if i = b then signVal s else 1)]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [← Finset.mul_prod_erase _ _ hb_mem]
      have hrest : ∏ i ∈ (Finset.univ.erase a).erase b,
          ((1 + u) / 2 * (if i = a then signVal true else if i = b then signVal true else 1) +
           (1 - u) / 2 * (if i = a then signVal false else if i = b then signVal false else 1)) = 1 :=
        Finset.prod_eq_one fun i hi => by
          have h1 : i ≠ b := (Finset.mem_erase.mp hi).1
          have h2 : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [h1, h2]; ring
      rw [hrest, mul_one, if_pos rfl, if_pos rfl, if_neg hab.symm, if_neg hab.symm, if_pos rfl, if_pos rfl]
      simp [signVal]; ring
    -- Mean:
    have hmean : (∑ ξ : Fin r → Bool, signProdProb u ξ * bucketStat ξ) = clipCount r * u ^ 2 := by
      simp_rw [hZ_eq, ← mul_assoc, mul_comm (signProdProb u _) (1 / (r : ℝ)), mul_assoc]
      rw [← Finset.mul_sum]
      have hstep : ∑ ξ : Fin r → Bool, signProdProb u ξ * ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, signVal (ξ a) * signVal (ξ b) =
          ∑ a : Fin r, ∑ ξ : Fin r → Bool, ∑ b ∈ Finset.univ.erase a, signProdProb u ξ * (signVal (ξ a) * signVal (ξ b)) := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      rw [hstep]
      have h1 : ∀ a : Fin r,
          ∑ ξ : Fin r → Bool, ∑ b ∈ Finset.univ.erase a, signProdProb u ξ * (signVal (ξ a) * signVal (ξ b)) =
          ((r : ℝ) - 1) * u ^ 2 := by
        intro a
        rw [Finset.sum_comm]
        have h2 : ∀ b ∈ Finset.univ.erase a,
            ∑ ξ : Fin r → Bool, signProdProb u ξ * (signVal (ξ a) * signVal (ξ b)) = u ^ 2 :=
          fun b hb => hexp_pair a b (Finset.mem_erase.mp hb).1.symm
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r)]
        simp
      rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, hclip]
      field_simp [hr_pos.ne']
    -- Centered decomposition: `Z_j - (r - 1) u^2 = (2(r-1)/r) u ∑ η_a + (1/r) ∑_{a ≠ b} η_a η_b`
    let η : (Fin r → Bool) → Fin r → ℝ := fun ξ a => signVal (ξ a) - u
    have hdecomp : ∀ ξ : Fin r → Bool,
        bucketStat ξ - clipCount r * u ^ 2 =
        (2 * ((r : ℝ) - 1) / (r : ℝ)) * u * (∑ a : Fin r, η ξ a) +
        (1 / (r : ℝ)) * (∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, η ξ a * η ξ b) := by
      intro ξ
      rw [hZ_eq ξ, hclip]
      have hexp_η : ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, η ξ a * η ξ b =
          (∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, signVal (ξ a) * signVal (ξ b)) -
          2 * ((r : ℝ) - 1) * u * (∑ a : Fin r, η ξ a) - (r : ℝ) * ((r : ℝ) - 1) * u ^ 2 := by
        have hterm : ∀ a : Fin r, ∀ b ∈ Finset.univ.erase a,
            η ξ a * η ξ b = signVal (ξ a) * signVal (ξ b) - u * η ξ a - u * η ξ b - u ^ 2 := by
          intro a b _; simp only [η]; ring
        rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl (hterm a)]
        simp_rw [Finset.sum_sub_distrib]
        have hs_a : ∑ a : Fin r, ∑ _b ∈ Finset.univ.erase a, u * η ξ a =
            ((r : ℝ) - 1) * u * ∑ a : Fin r, η ξ a := by
          simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        have hs_b : ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, u * η ξ b =
            ((r : ℝ) - 1) * u * ∑ a : Fin r, η ξ a := by
          have hsym : ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, u * η ξ b =
              ∑ b : Fin r, ∑ _a ∈ Finset.univ.erase b, u * η ξ b := by
            have h1 : ∀ a : Fin r, ∑ b ∈ Finset.univ.erase a, u * η ξ b =
                ∑ b : Fin r, if b ≠ a then u * η ξ b else 0 := fun a => by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext b; simp
            have h2 : ∀ b : Fin r, ∑ _a ∈ Finset.univ.erase b, u * η ξ b =
                ∑ a : Fin r, if b ≠ a then u * η ξ b else 0 := fun b => by
              rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl); ext a; simp [ne_comm]
            simp_rw [h1, h2]
            exact Finset.sum_comm
          rw [hsym]
          simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
        have hs_u : ∑ a : Fin r, ∑ _b ∈ Finset.univ.erase a, u ^ 2 = (r : ℝ) * ((r : ℝ) - 1) * u ^ 2 := by
          simp_rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
        rw [hs_a, hs_b, hs_u]; ring
      rw [hexp_η]
      field_simp [hr_pos.ne']; ring
    -- Helper: expectation of product of centered variables `η_i` vanishes whenever some index appears with multiplicity 1!
    have hexp_prod_η : ∀ (m : Fin r → ℕ),
        (∃ i0 : Fin r, m i0 = 1) →
        ∑ ξ : Fin r → Bool, signProdProb u ξ * (∏ i : Fin r, (η ξ i) ^ (m i)) = 0 := by
      intro m ⟨i0, hi0⟩
      rw [sum_signProdProb_mul_prod u (fun i s => (signVal s - u) ^ (m i))]
      apply Finset.prod_eq_zero (Finset.mem_univ i0)
      rw [hi0, pow_one, pow_one]; simp [signVal]; ring
    -- Compute the three expectations:
    -- 1. `E[(∑ η_a)^2] = r * (1 - u^2)`
    have hE_lin : ∑ ξ : Fin r → Bool, signProdProb u ξ * (∑ a : Fin r, η ξ a) ^ 2 = (r : ℝ) * (1 - u ^ 2) := by
      have hexp : ∀ ξ, (∑ a : Fin r, η ξ a) ^ 2 = ∑ a : Fin r, ∑ b : Fin r, η ξ a * η ξ b := by
        intro ξ; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ a : Fin r, ∑ ξ : Fin r → Bool, ∑ b : Fin r, signProdProb u ξ * (η ξ a * η ξ b) = 1 - u ^ 2 := by
        intro a
        rw [Finset.sum_comm, Finset.sum_eq_single a]
        · simp_rw [← sq]; exact sum_signProdProb_mul_centered_sq u a
        · intro b _ hba
          have hprod : ∀ ξ, η ξ a * η ξ b = ∏ i : Fin r, (η ξ i) ^ (if i = a ∨ i = b then 1 else 0) := by
            intro ξ
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
            have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
            rw [← Finset.mul_prod_erase _ _ hb]
            have hrest : ∏ i ∈ (Finset.univ.erase a).erase b, (η ξ i) ^ (if i = a ∨ i = b then 1 else 0) = 1 :=
              Finset.prod_eq_one fun i hi => by
                have h1' : i ≠ b := (Finset.mem_erase.mp hi).1
                have h2' : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                simp [h1', h2']
            rw [hrest, mul_one]; simp
          simp_rw [hprod]
          exact hexp_prod_η (fun i => if i = a ∨ i = b then 1 else 0) ⟨a, by simp⟩
        · intro h; exact absurd (Finset.mem_univ a) h
      rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    -- 2. Cross term `E[(∑ η_a) * (∑_{b ≠ c} η_b η_c)] = 0`
    have hE_cross : ∑ ξ : Fin r → Bool, signProdProb u ξ *
        ((∑ a : Fin r, η ξ a) * (∑ b : Fin r, ∑ c ∈ Finset.univ.erase b, η ξ b * η ξ c)) = 0 := by
      have hexp : ∀ ξ, (∑ a : Fin r, η ξ a) * (∑ b : Fin r, ∑ c ∈ Finset.univ.erase b, η ξ b * η ξ c) =
          ∑ a : Fin r, ∑ b : Fin r, ∑ c ∈ Finset.univ.erase b, η ξ a * η ξ b * η ξ c := by
        intro ξ; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c hc => ?_
      have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
      let m : Fin r → ℕ := fun i => (if i = a then 1 else 0) + (if i = b then 1 else 0) + (if i = c then 1 else 0)
      have hprod : ∀ ξ, η ξ a * η ξ b * η ξ c = ∏ i : Fin r, (η ξ i) ^ (m i) := by
        intro ξ
        have hpow : ∀ x : Fin r, η ξ x = ∏ i : Fin r, (η ξ i) ^ (if i = x then 1 else 0) := fun x => by
          rw [Finset.prod_eq_single x]
          · simp
          · intro i _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ x) h
        conv_lhs => rw [hpow a, hpow b, hpow c]
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => by simp only [m, pow_add]
      simp_rw [hprod]
      apply hexp_prod_η m
      by_cases hab : a = b
      · exact ⟨c, by simp [m, hab, hcb]⟩
      · exact ⟨b, by simp [m, Ne.symm hab, hcb.symm]⟩
    -- 3. Quadratic term `E[(∑_{a ≠ b} η_a η_b)^2] = 2 * r * (r - 1) * (1 - u^2)^2`
    have hE_quad : ∑ ξ : Fin r → Bool, signProdProb u ξ *
        (∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, η ξ a * η ξ b) ^ 2 =
        2 * (r : ℝ) * ((r : ℝ) - 1) * (1 - u ^ 2) ^ 2 := by
      have hexp : ∀ ξ, (∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, η ξ a * η ξ b) ^ 2 =
          ∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, ∑ c : Fin r, ∑ d ∈ Finset.univ.erase c,
            η ξ a * η ξ b * η ξ c * η ξ d := by
        intro ξ; rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
      simp_rw [hexp, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ a : Fin r,
          ∑ ξ : Fin r → Bool, ∑ b ∈ Finset.univ.erase a, ∑ c : Fin r, ∑ d ∈ Finset.univ.erase c,
            signProdProb u ξ * (η ξ a * η ξ b * η ξ c * η ξ d) =
          2 * ((r : ℝ) - 1) * (1 - u ^ 2) ^ 2 := by
        intro a
        rw [Finset.sum_comm]
        have h2 : ∀ b ∈ Finset.univ.erase a,
            ∑ ξ : Fin r → Bool, ∑ c : Fin r, ∑ d ∈ Finset.univ.erase c,
              signProdProb u ξ * (η ξ a * η ξ b * η ξ c * η ξ d) =
            2 * (1 - u ^ 2) ^ 2 := by
          intro b hb
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          rw [Finset.sum_comm]
          have h3 : ∀ c : Fin r,
              ∑ ξ : Fin r → Bool, ∑ d ∈ Finset.univ.erase c,
                signProdProb u ξ * (η ξ a * η ξ b * η ξ c * η ξ d) =
              if c = a ∨ c = b then (1 - u ^ 2) ^ 2 else 0 := by
            intro c
            rw [Finset.sum_comm]
            have h4 : ∀ d ∈ Finset.univ.erase c,
                ∑ ξ : Fin r → Bool, signProdProb u ξ * (η ξ a * η ξ b * η ξ c * η ξ d) =
                if (c = a ∧ d = b) ∨ (c = b ∧ d = a) then (1 - u ^ 2) ^ 2 else 0 := by
              intro d hd
              have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
              by_cases hmatch : (c = a ∧ d = b) ∨ (c = b ∧ d = a)
              · rw [if_pos hmatch]
                have hsq : ∀ ξ, η ξ a * η ξ b * η ξ c * η ξ d =
                    ∏ i : Fin r, if i = a then η ξ i ^ 2 else if i = b then η ξ i ^ 2 else 1 := by
                  intro ξ
                  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
                  rw [← Finset.mul_prod_erase _ _ hb]
                  have hrest : ∏ i ∈ (Finset.univ.erase a).erase b,
                      (if i = a then η ξ i ^ 2 else if i = b then η ξ i ^ 2 else 1) = 1 :=
                    Finset.prod_eq_one fun i hi => by
                      have h1' : i ≠ b := (Finset.mem_erase.mp hi).1
                      have h2' : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                      simp [h1', h2']
                  rw [hrest, mul_one, if_pos rfl, if_neg hba, if_pos rfl]
                  rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring
                simp_rw [hsq]
                rw [sum_signProdProb_mul_prod u (fun i s => if i = a then (signVal s - u) ^ 2 else if i = b then (signVal s - u) ^ 2 else 1)]
                rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), ← Finset.mul_prod_erase _ _ hb]
                have hrest : ∏ i ∈ (Finset.univ.erase a).erase b,
                    ((1 + u) / 2 * (if i = a then (signVal true - u) ^ 2 else if i = b then (signVal true - u) ^ 2 else 1) +
                     (1 - u) / 2 * (if i = a then (signVal false - u) ^ 2 else if i = b then (signVal false - u) ^ 2 else 1)) = 1 :=
                  Finset.prod_eq_one fun i hi => by
                    have h1' : i ≠ b := (Finset.mem_erase.mp hi).1
                    have h2' : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
                    simp [h1', h2']; ring
                rw [hrest, mul_one, if_pos rfl, if_pos rfl, if_neg hba, if_neg hba, if_pos rfl, if_pos rfl]
                simp [signVal]; ring
              · rw [if_neg hmatch]
                let m : Fin r → ℕ := fun i =>
                  (if i = a then 1 else 0) + (if i = b then 1 else 0) +
                  (if i = c then 1 else 0) + (if i = d then 1 else 0)
                have hprod : ∀ ξ, η ξ a * η ξ b * η ξ c * η ξ d = ∏ i : Fin r, (η ξ i) ^ (m i) := by
                  intro ξ
                  have hpow : ∀ x : Fin r, η ξ x = ∏ i : Fin r, (η ξ i) ^ (if i = x then 1 else 0) := fun x => by
                    rw [Finset.prod_eq_single x]; simp; intro i _ hne; simp [hne]; intro h; exact absurd (Finset.mem_univ x) h
                  conv_lhs => rw [hpow a, hpow b, hpow c, hpow d]
                  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
                  refine Finset.prod_congr rfl fun i _ => by simp only [m, pow_add]
                simp_rw [hprod]
                apply hexp_prod_η m
                by_cases hca : c = a
                · subst hca
                  have hdb : d ≠ b := fun h => hmatch (Or.inl ⟨rfl, h⟩)
                  exact ⟨d, by simp [m, hdc, hdb]⟩
                · by_cases hcb : c = b
                  · subst hcb
                    have hda : d ≠ a := fun h => hmatch (Or.inr ⟨rfl, h⟩)
                    exact ⟨d, by simp [m, hda, hdc]⟩
                  · exact ⟨c, by simp [m, hca, hcb, hdc.symm]⟩
            rw [Finset.sum_congr rfl h4]
            by_cases hca : c = a
            · subst hca
              simp only [true_or, ↓reduceIte, hba.symm, false_and, or_false, true_and]
              rw [Finset.sum_ite_eq' (Finset.univ.erase c) b]
              simp [hb]
            · by_cases hcb : c = b
              · subst hcb
                simp only [or_true, ↓reduceIte, hca, false_and, false_or, true_and]
                rw [Finset.sum_ite_eq' (Finset.univ.erase c) a]
                simp [hba.symm]
              · simp [hca, hcb]
          rw [Finset.sum_congr rfl (fun c _ => h3 c)]
          have hpair_set : Finset.univ.filter (fun c : Fin r => c = a ∨ c = b) = {a, b} := by
            ext c; simp
          rw [← Finset.sum_filter, hpair_set, Finset.sum_pair hba.symm]; ring
        rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
        ring
      rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    -- Combine into variance bound!
    have hvar : (∑ ξ : Fin r → Bool, signProdProb u ξ * (bucketStat ξ - clipCount r * u ^ 2) ^ 2) ≤
        4 * clipCount r * u ^ 2 + 2 * (if 2 ≤ r then (1 : ℝ) else 0) := by
      rw [if_pos hr2, mul_one, hclip]
      have hsq_exp : ∀ ξ : Fin r → Bool,
          signProdProb u ξ * (bucketStat ξ - ((r : ℝ) - 1) * u ^ 2) ^ 2 =
          ((2 * ((r : ℝ) - 1) / (r : ℝ)) * u) ^ 2 * (signProdProb u ξ * (∑ a : Fin r, η ξ a) ^ 2) +
          2 * ((2 * ((r : ℝ) - 1) / (r : ℝ)) * u) * (1 / (r : ℝ)) *
            (signProdProb u ξ * ((∑ a : Fin r, η ξ a) * (∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, η ξ a * η ξ b))) +
          (1 / (r : ℝ)) ^ 2 * (signProdProb u ξ * (∑ a : Fin r, ∑ b ∈ Finset.univ.erase a, η ξ a * η ξ b) ^ 2) := by
        intro ξ
        have hd := hdecomp ξ
        rw [hclip] at hd
        rw [hd]; ring
      simp_rw [hsq_exp]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hE_lin, hE_cross, hE_quad]
      have h1mu : 0 ≤ 1 - u ^ 2 := by nlinarith
      have h1mu_le : 1 - u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
      have hr1_le_r : (r : ℝ) - 1 ≤ (r : ℝ) := by linarith
      have hr1_nn : 0 ≤ (r : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
        linarith
      have hterm1 : ((2 * ((r : ℝ) - 1) / (r : ℝ)) * u) ^ 2 * ((r : ℝ) * (1 - u ^ 2)) ≤ 4 * ((r : ℝ) - 1) * u ^ 2 := by
        have hEq : ((2 * ((r : ℝ) - 1) / (r : ℝ)) * u) ^ 2 * ((r : ℝ) * (1 - u ^ 2)) =
            4 * ((r : ℝ) - 1) * u ^ 2 * (((r : ℝ) - 1) / (r : ℝ)) * (1 - u ^ 2) := by
          field_simp [hr_pos.ne']; ring
        rw [hEq]
        have hfrac : ((r : ℝ) - 1) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hr1_le_r
        have hprod_le : (((r : ℝ) - 1) / (r : ℝ)) * (1 - u ^ 2) ≤ 1 := by
          calc _ ≤ 1 * 1 := mul_le_mul hfrac h1mu_le h1mu (by norm_num)
            _ = 1 := one_mul 1
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hr1_nn) (sq_nonneg u)]
      have hterm2 : (1 / (r : ℝ)) ^ 2 * (2 * (r : ℝ) * ((r : ℝ) - 1) * (1 - u ^ 2) ^ 2) ≤ 2 := by
        have hEq : (1 / (r : ℝ)) ^ 2 * (2 * (r : ℝ) * ((r : ℝ) - 1) * (1 - u ^ 2) ^ 2) =
            2 * (((r : ℝ) - 1) / (r : ℝ)) * (1 - u ^ 2) ^ 2 := by
          field_simp [hr_pos.ne']
        rw [hEq]
        have hfrac : ((r : ℝ) - 1) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr hr1_le_r
        have hsq_le : (1 - u ^ 2) ^ 2 ≤ 1 := by nlinarith
        nlinarith [div_nonneg hr1_nn hr_pos.le]
      linarith
    exact ⟨hmean, hvar⟩
  · -- `r < 2`: `bucketStat ξ = 0`, `clipCount r = 0`
    have hclip0 : clipCount r = 0 := by
      unfold clipCount
      have : r ≤ 1 := by omega
      have : (r : ℝ) ≤ 1 := by exact_mod_cast this
      exact max_eq_right (by linarith)
    simp [bucketStat, hr2, hclip0]

/-! ### Idealized Poissonized signed-count trial -/

/-- Poissonized probability of bucket `(A_j, B_j)` counts under `(P, Q, buck, σ)` with rate `t`. -/
noncomputable def poisBucketPMF {k b : ℕ} (P Q : Dist k) (buck : Fin k → Fin b)
    (σ : Fin k → Bool) (t : ℝ) (c : Fin b → ℕ × ℕ) : ℝ :=
  ∏ j : Fin b,
    poisPMF (t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), if σ i then P i else Q i) (c j).1 *
    poisPMF (t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), if σ i then Q i else P i) (c j).2

/-- Repeat-bucket count `N(c) = #{j : (c j).1 + (c j).2 ≥ 2}`. -/
def repeatBuckets {b : ℕ} (c : Fin b → ℕ × ℕ) : ℕ :=
  (Finset.univ.filter (fun j : Fin b => 2 ≤ (c j).1 + (c j).2)).card

/-- Pooled signed-collision statistic `Z(c) = ∑_{j : T_j ≥ 2} ((A_j - B_j)^2 - T_j) / T_j`. -/
noncomputable def signedStat {b : ℕ} (c : Fin b → ℕ × ℕ) : ℝ :=
  ∑ j : Fin b,
    let T := (c j).1 + (c j).2
    if 2 ≤ T then ((((c j).1 : ℝ) - ((c j).2 : ℝ)) ^ 2 - (T : ℝ)) / (T : ℝ) else 0

/-- Trial rejection decision: `Z(c) > 100 * √(1 + N(c))`. -/
noncomputable def trialRejects {b : ℕ} (c : Fin b → ℕ × ℕ) : Prop :=
  100 * Real.sqrt (1 + (repeatBuckets c : ℝ)) < signedStat c

/-- Exact single-bucket conditional identity relating `(A_j, B_j) ~ Poi(λ^+) × Poi(λ^-)`
    to `T_j = A_j + B_j ~ Poi(x_j)` and `ξ : Fin r → Bool` with `signProdProb u_j`! -/
lemma single_bucket_pois_to_binom {lamP lamM : ℝ} (hP : 0 ≤ lamP) (hM : 0 ≤ lamM)
    (r : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ a ∈ Finset.range (r + 1), poisPMF lamP a * poisPMF lamM (r - a) * f a (r - a)) =
    poisPMF (lamP + lamM) r *
      (∑ ξ : Fin r → Bool,
        signProdProb (if lamP + lamM = 0 then 0 else (lamP - lamM) / (lamP + lamM)) ξ *
          f (Finset.univ.filter (fun i : Fin r => ξ i = true)).card
            (r - (Finset.univ.filter (fun i : Fin r => ξ i = true)).card)) := by
  classical
  set x := lamP + lamM
  set u := if x = 0 then 0 else (lamP - lamM) / x
  by_cases hx0 : x = 0
  · have hP0 : lamP = 0 := by linarith
    have hM0 : lamM = 0 := by linarith
    cases r with
    | zero =>
      simp [hP0, hM0, x, poisPMF, signProdProb]
    | succ r =>
      have h0 : poisPMF (lamP + lamM) (r + 1) = 0 := by
        simp [hP0, hM0, poisPMF, zero_pow (Nat.succ_ne_zero r)]
      rw [h0, zero_mul]
      refine Finset.sum_eq_zero fun a _ => ?_
      cases a with
      | zero => simp [hM0, poisPMF, zero_pow (Nat.succ_ne_zero r)]
      | succ a => simp [hP0, poisPMF, zero_pow (Nat.succ_ne_zero a)]
  · have hxpos : 0 < x := lt_of_le_of_ne (by linarith) (Ne.symm hx0)
    have hp_eq : (1 + u) / 2 = lamP / x := by
      simp only [u, hx0, ↓reduceIte]; field_simp [hxpos.ne']; dsimp only [x]; ring
    have hm_eq : (1 - u) / 2 = lamM / x := by
      simp only [u, hx0, ↓reduceIte]; field_simp [hxpos.ne']; dsimp only [x]; ring
    -- Group `ξ : Fin r → Bool` by the number of `true` entries `a ∈ Finset.range (r + 1)`
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin r → Bool)))
      (t := Finset.range (r + 1))
      (g := fun ξ => (Finset.univ.filter (fun i : Fin r => ξ i = true)).card)
      (fun ξ _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _ |>.trans (by simp))))]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    -- Every `ξ` in the fiber has `signProdProb u ξ = (lamP / x)^a * (lamM / x)^(r - a)`
    have hconst : ∀ ξ ∈ Finset.univ.filter (fun ξ : Fin r → Bool =>
        (Finset.univ.filter (fun i : Fin r => ξ i = true)).card = a),
        signProdProb u ξ * f (Finset.univ.filter (fun i : Fin r => ξ i = true)).card
          (r - (Finset.univ.filter (fun i : Fin r => ξ i = true)).card) =
        (lamP / x) ^ a * (lamM / x) ^ (r - a) * f a (r - a) := by
      intro ξ hξ
      have hcard : (Finset.univ.filter (fun i : Fin r => ξ i = true)).card = a := (Finset.mem_filter.mp hξ).2
      rw [hcard]
      congr 1
      unfold signProdProb
      simp_rw [hp_eq, hm_eq]
      rw [← Finset.prod_filter_mul_prod_filter_not (s := Finset.univ) (p := fun i : Fin r => ξ i = true)]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin r => ξ i = true), (if ξ i then lamP / x else lamM / x) =
          (lamP / x) ^ a := by
        have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin r => ξ i = true), (if ξ i then lamP / x else lamM / x) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin r => ξ i = true), (lamP / x) :=
          Finset.prod_congr rfl fun i hi => by rw [if_pos (Finset.mem_filter.mp hi).2]
        rw [hcongr, Finset.prod_const, hcard]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin r => ¬ ξ i = true), (if ξ i then lamP / x else lamM / x) =
          (lamM / x) ^ (r - a) := by
        have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin r => ¬ ξ i = true), (if ξ i then lamP / x else lamM / x) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin r => ¬ ξ i = true), (lamM / x) :=
          Finset.prod_congr rfl fun i hi => by rw [if_neg (Finset.mem_filter.mp hi).2]
        have hcard2 : (Finset.univ.filter (fun i : Fin r => ¬ ξ i = true)).card = r - a := by
          have hadd : (Finset.univ.filter (fun i : Fin r => ξ i = true)).card +
              (Finset.univ.filter (fun i : Fin r => ¬ ξ i = true)).card = r := by
            rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
            have hun : Finset.univ.filter (fun i : Fin r => ξ i = true) ∪
                Finset.univ.filter (fun i : Fin r => ¬ ξ i = true) = Finset.univ := by
              ext i; simp [em]
            rw [hun, Finset.card_univ, Fintype.card_fin]
          omega
        rw [hcongr, Finset.prod_const, hcard2]
      rw [h1, h2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    -- The number of `ξ : Fin r → Bool` with exactly `a` trues is `r.choose a`!
    have hchoose : (Finset.univ.filter (fun ξ : Fin r → Bool =>
        (Finset.univ.filter (fun i : Fin r => ξ i = true)).card = a)).card = r.choose a := by
      have hbij : (Finset.univ.filter (fun ξ : Fin r → Bool =>
          (Finset.univ.filter (fun i : Fin r => ξ i = true)).card = a)).card =
          (Finset.powersetCard a (Finset.univ : Finset (Fin r))).card := by
        refine Finset.card_bij (fun ξ _ => Finset.univ.filter (fun i : Fin r => ξ i = true)) ?_ ?_ ?_
        · intro ξ hξ
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hξ).2⟩
        · intro ξ1 _ ξ2 _ heq
          funext i
          have hiff : ξ1 i = true ↔ ξ2 i = true := by
            simpa [Finset.ext_iff] using congrArg (fun s => i ∈ s) heq
          cases h1 : ξ1 i <;> cases h2 : ξ2 i <;> simp_all
        · intro s hs
          refine ⟨fun i => decide (i ∈ s), ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have : Finset.univ.filter (fun i : Fin r => decide (i ∈ s) = true) = s := by ext i; simp
            rw [this]; exact (Finset.mem_powersetCard.mp hs).2
          · ext i; simp
      rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hchoose]
    -- Now verify `poisPMF lamP a * poisPMF lamM (r - a) = poisPMF x r * r.choose a * (lamP/x)^a * (lamM/x)^(r - a)`!
    have hcoeff : poisPMF lamP a * poisPMF lamM (r - a) =
        poisPMF x r * ((r.choose a : ℝ) * ((lamP / x) ^ a * (lamM / x) ^ (r - a))) := by
      unfold poisPMF
      have hch_eq : (r.choose a : ℝ) * ((a.factorial : ℝ) * ((r - a).factorial : ℝ)) = (r.factorial : ℝ) := by
        have := Nat.choose_mul_factorial_mul_factorial har
        have hcast := congrArg (fun m : ℕ => (m : ℝ)) this
        push_cast at hcast; linarith
      have hexp : Real.exp (-lamP) * Real.exp (-lamM) = Real.exp (-x) := by
        rw [← Real.exp_add]; congr 1; simp only [x]; ring
      have hpow : x ^ a * x ^ (r - a) = x ^ r := by rw [← pow_add, Nat.add_sub_of_le har]
      have hfa : (a.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      have hfra : ((r - a).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (r - a))
      have hfr : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
      rw [div_pow, div_pow]
      have hch_div : (r.choose a : ℝ) = (r.factorial : ℝ) / ((a.factorial : ℝ) * ((r - a).factorial : ℝ)) :=
        eq_div_of_mul_eq (mul_ne_zero hfa hfra) hch_eq
      rw [hch_div]
      calc
        Real.exp (-lamP) * lamP ^ a / (a.factorial : ℝ) * (Real.exp (-lamM) * lamM ^ (r - a) / ((r - a).factorial : ℝ))
          = (Real.exp (-lamP) * Real.exp (-lamM)) * (lamP ^ a * lamM ^ (r - a)) / ((a.factorial : ℝ) * ((r - a).factorial : ℝ)) := by ring
        _ = Real.exp (-x) * (lamP ^ a * lamM ^ (r - a)) / ((a.factorial : ℝ) * ((r - a).factorial : ℝ)) := by rw [hexp]
        _ = Real.exp (-x) * (x ^ a * x ^ (r - a)) / (r.factorial : ℝ) *
              ((r.factorial : ℝ) / ((a.factorial : ℝ) * ((r - a).factorial : ℝ)) * (lamP ^ a / x ^ a * (lamM ^ (r - a) / x ^ (r - a)))) := by
            field_simp [hfa, hfra, hfr, hxpos.ne']
        _ = _ := by rw [hpow]
    rw [hcoeff]; ring

/-- Poissonized single-trial rejection probability for fixed `(P, Q, buck, σ)` at rate `t`. -/
noncomputable def idealRejectProb {k b : ℕ} (P Q : Dist k) (buck : Fin k → Fin b)
    (σ : Fin k → Bool) (t : ℝ) : ℝ :=
  open scoped Classical in
  ∑' c : Fin b → ℕ × ℕ, if trialRejects c then poisBucketPMF P Q buck σ t c else 0

set_option maxHeartbeats 400000 in
/-- **Completeness (idealized single trial)**: when `P = Q`, for EVERY `(buck, σ)` and `t > 0`,
    `idealRejectProb P P buck σ t ≤ 2e-4`. -/
lemma idealRejectProb_H0_le {k b : ℕ} (P : Dist k) (buck : Fin k → Fin b)
    (σ : Fin k → Bool) {t : ℝ} (ht : 0 < t) :
    idealRejectProb P P buck σ t ≤ 2e-4 := by
  classical
  -- Under `P = Q`, `lamP j = lamM j` for every bucket `j`, so `u_j = 0`, `E[Z | T] = 0`, `Var(Z | T) ≤ 2 N(T)`.
  let lam : Fin b → ℝ := fun j =>
    t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), P i
  have hlam_nn : ∀ j, 0 ≤ lam j := fun j =>
    mul_nonneg ht.le (Finset.sum_nonneg fun i _ => P.nonneg i)
  have hlam_eq : ∀ j,
      (t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), if σ i then P i else P i) = lam j := by
    intro j; simp [lam]
  -- Rewrite `poisBucketPMF P P buck σ t c` in terms of `T_j = (c j).1 + (c j).2`
  have hpmf_has : HasSum (poisBucketPMF P P buck σ t) 1 := by
    have hprod_has : ∀ {m : ℕ} (f : Fin m → ℕ × ℕ → ℝ),
        (∀ j p, 0 ≤ f j p) → (∀ j, HasSum (f j) 1) →
        HasSum (fun c : Fin m → ℕ × ℕ => ∏ j : Fin m, f j (c j)) 1 := by
      intro m
      induction m with
      | zero => intro _ _ _; simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact hasSum_unique _
      | succ m ih =>
        intro f hf0 hf1
        let e : (Fin (m + 1) → ℕ × ℕ) ≃ (Fin m → ℕ × ℕ) × (ℕ × ℕ) :=
          { toFun := fun c => (fun j => c j.castSucc, c (Fin.last m))
            invFun := fun p j => if hj : j.1 < m then p.1 ⟨j.1, hj⟩ else p.2
            left_inv := fun c => by
              funext j; dsimp only; split_ifs with hj
              · rfl
              · have : j = Fin.last m := Fin.ext (by have := j.2; simp [Fin.last]; omega)
                rw [this]
            right_inv := fun p => by
              rcases p with ⟨a, c⟩
              refine Prod.ext (funext fun j => ?_) ?_
              · simp [j.2]
              · simp [Fin.last] }
        rw [← e.symm.hasSum_iff]
        have hprev := ih (fun j => f j.castSucc) (fun j => hf0 j.castSucc) (fun j => hf1 j.castSucc)
        have hmul := hasSum_prod_mul hprev (hf1 (Fin.last m))
          (fun c => Finset.prod_nonneg fun j _ => hf0 j.castSucc (c j)) (hf0 (Fin.last m))
        rw [mul_one] at hmul
        refine hmul.congr_fun fun z => ?_
        simp only [Function.comp_apply, Fin.prod_univ_castSucc, e, Equiv.coe_fn_symm_mk]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => by simp [j.2]
        · simp [Fin.last]
    refine hprod_has (fun j p =>
        poisPMF (t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), if σ i then P i else P i) p.1 *
        poisPMF (t * ∑ i ∈ Finset.univ.filter (fun i : Fin k => buck i = j), if σ i then P i else P i) p.2)
      (fun j p => mul_nonneg (poisPMF_nonneg (by rw [hlam_eq]; exact hlam_nn j) p.1)
        (poisPMF_nonneg (by rw [hlam_eq]; exact hlam_nn j) p.2)) (fun j => ?_)
    have h := hasSum_prod_mul (hasSum_poisPMF (lam j)) (hasSum_poisPMF (lam j))
      (poisPMF_nonneg (hlam_nn j)) (poisPMF_nonneg (hlam_nn j))
    rw [mul_one] at h
    exact h.congr_fun fun p => by simp only [ite_self]; rfl
  -- Condition on `T : Fin b → ℕ` (where `T j = (c j).1 + (c j).2`):
  -- For each fixed `T : Fin b → ℕ`, let `N_T := #{j | 2 ≤ T j}`.
  -- By Chebyshev on `Z` given `T`: `Pr[Z > 100 √(1 + N_T) | T] ≤ Var(Z | T) / (10^4 (1 + N_T)) ≤ 2 N_T / (10^4 (1 + N_T)) ≤ 2e-4`!
  let Tof : (Fin b → ℕ × ℕ) → (Fin b → ℕ) := fun c j => (c j).1 + (c j).2
  have hcond_cheb : ∀ T : Fin b → ℕ,
      (∑' c : Fin b → ℕ × ℕ, if Tof c = T ∧ trialRejects c then poisBucketPMF P P buck σ t c else 0) ≤
      (2e-4 : ℝ) * (∏ j : Fin b, poisPMF (2 * lam j) (T j)) := by
    intro T
    -- The fiber `Tof c = T` is finite: `c j = (a_j, T j - a_j)` with `a_j ∈ range (T j + 1)`.
    let box : Finset (Fin b → ℕ × ℕ) :=
      Fintype.piFinset fun j => (Finset.range (T j + 1)).image (fun a => (a, T j - a))
    have hmem : ∀ c, Tof c = T → c ∈ box := by
      intro c hc
      simp only [box, Fintype.mem_piFinset, Finset.mem_image, Finset.mem_range]
      intro j
      have hj : (c j).1 + (c j).2 = T j := congrFun hc j
      exact ⟨(c j).1, by omega, Prod.ext rfl (by omega)⟩
    rw [tsum_eq_sum (s := box)]
    swap
    · intro c hc; rw [if_neg (fun h => hc (hmem c h.1))]
    -- Rewrite the sum over `c ∈ box` as a sum over `ξ : (j : Fin b) → (Fin (T j) → Bool)` via `single_bucket_pois_to_binom`!
    set NT : ℕ := (Finset.univ.filter (fun j : Fin b => 2 ≤ T j)).card
    -- Bound indicator `1_{Z > 100 √(1 + NT)} ≤ Z^2 / (10^4 (1 + NT))`
    have hind_le : ∀ c ∈ box,
        (if Tof c = T ∧ trialRejects c then poisBucketPMF P P buck σ t c else 0) ≤
        poisBucketPMF P P buck σ t c * (signedStat c ^ 2 / (1e4 * (1 + (NT : ℝ)))) := by
      intro c _
      have hpmf_nn : 0 ≤ poisBucketPMF P P buck σ t c :=
        Finset.prod_nonneg fun j _ => mul_nonneg (poisPMF_nonneg (by rw [hlam_eq]; exact hlam_nn j) _)
          (poisPMF_nonneg (by rw [hlam_eq]; exact hlam_nn j) _)
      split_ifs with hcond
      · rcases hcond with ⟨hT, hrej⟩
        have hNT : repeatBuckets c = NT := by
          unfold repeatBuckets; congr 1; ext j; simp [show (c j).1 + (c j).2 = T j from congrFun hT j]
        unfold trialRejects at hrej
        rw [hNT] at hrej
        have hsq : 1e4 * (1 + (NT : ℝ)) ≤ signedStat c ^ 2 := by
          have h1 : (100 * Real.sqrt (1 + (NT : ℝ))) ^ 2 ≤ signedStat c ^ 2 :=
            pow_le_pow_left₀ (by positivity) hrej.le 2
          rw [mul_pow, Real.sq_sqrt (by positivity)] at h1
          linarith
        have hge1 : 1 ≤ signedStat c ^ 2 / (1e4 * (1 + (NT : ℝ))) :=
          (one_le_div (by positivity)).mpr hsq
        nlinarith
      · exact mul_nonneg hpmf_nn (div_nonneg (sq_nonneg _) (by positivity))
    -- Sum `poisBucketPMF * signedStat^2` over `c ∈ box` using independence across `j : Fin b`!
    have hsum_box_sq :
        (∑ c ∈ box, poisBucketPMF P P buck σ t c * signedStat c ^ 2) ≤
        (2 * (NT : ℝ)) * (∏ j : Fin b, poisPMF (2 * lam j) (T j)) := by
      -- For each `j`, `box_j` maps `a ∈ range (T j + 1)` to `(a, T j - a)`
      -- Expand `signedStat c ^ 2 = ∑ j, z_j^2 + ∑_{j ≠ j'} z_j z_{j'}`
      let zj : Fin b → ℕ × ℕ → ℝ := fun _ p =>
        let r := p.1 + p.2
        if 2 ≤ r then (((p.1 : ℝ) - (p.2 : ℝ)) ^ 2 - (r : ℝ)) / (r : ℝ) else 0
      -- Single-bucket moments for `j : Fin b` via `single_bucket_pois_to_binom` at `lamP = lamM = lam j` (`u = 0`)
      have hbuck_moms : ∀ j : Fin b,
          (∑ a ∈ Finset.range (T j + 1), poisPMF (lam j) a * poisPMF (lam j) (T j - a)) =
            poisPMF (2 * lam j) (T j) ∧
          (∑ a ∈ Finset.range (T j + 1), poisPMF (lam j) a * poisPMF (lam j) (T j - a) * zj j (a, T j - a)) = 0 ∧
          (∑ a ∈ Finset.range (T j + 1), poisPMF (lam j) a * poisPMF (lam j) (T j - a) * zj j (a, T j - a) ^ 2) ≤
            (2 * (if 2 ≤ T j then (1 : ℝ) else 0)) * poisPMF (2 * lam j) (T j) := by
        intro j
        have h2lam : lam j + lam j = 2 * lam j := by ring
        have hu0 : (if lam j + lam j = 0 then (0 : ℝ) else (lam j - lam j) / (lam j + lam j)) = 0 := by
          simp
        have h0 := single_bucket_pois_to_binom (hlam_nn j) (hlam_nn j) (T j) (fun _ _ => 1)
        rw [hu0, h2lam] at h0
        simp_rw [mul_one] at h0
        rw [sum_signProdProb 0 (T j), mul_one] at h0
        have h1 := single_bucket_pois_to_binom (hlam_nn j) (hlam_nn j) (T j) (fun a c => zj j (a, c))
        rw [hu0, h2lam] at h1
        have h1_rhs : ∀ ξ : Fin (T j) → Bool,
            zj j ((Finset.univ.filter (fun i : Fin (T j) => ξ i = true)).card,
                  T j - (Finset.univ.filter (fun i : Fin (T j) => ξ i = true)).card) = bucketStat ξ := by
          intro ξ
          set a := (Finset.univ.filter (fun i : Fin (T j) => ξ i = true)).card
          have ha_le : a ≤ T j := Finset.card_filter_le _ _ |>.trans (by simp)
          have hadd : a + (T j - a) = T j := Nat.add_sub_of_le ha_le
          have hsum_sign : (∑ i : Fin (T j), signVal (ξ i)) = (a : ℝ) - ((T j - a : ℕ) : ℝ) := by
            rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun i : Fin (T j) => ξ i = true)]
            have ht1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (T j) => ξ i = true), signVal (ξ i) = (a : ℝ) := by
              have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin (T j) => ξ i = true), signVal (ξ i) =
                  ∑ _i ∈ Finset.univ.filter (fun i : Fin (T j) => ξ i = true), (1 : ℝ) :=
                Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2, signVal]
              rw [hc, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hf1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (T j) => ¬ ξ i = true), signVal (ξ i) = -((T j - a : ℕ) : ℝ) := by
              have hc : ∑ i ∈ Finset.univ.filter (fun i : Fin (T j) => ¬ ξ i = true), signVal (ξ i) =
                  ∑ _i ∈ Finset.univ.filter (fun i : Fin (T j) => ¬ ξ i = true), (-1 : ℝ) :=
                Finset.sum_congr rfl fun i hi => by
                  have hfalse : ξ i = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp hi).2
                  simp [hfalse, signVal]
              have hcard2 : (Finset.univ.filter (fun i : Fin (T j) => ¬ ξ i = true)).card = T j - a := by
                have htot : (Finset.univ.filter (fun i : Fin (T j) => ξ i = true)).card +
                    (Finset.univ.filter (fun i : Fin (T j) => ¬ ξ i = true)).card = T j := by
                  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
                  have hun : Finset.univ.filter (fun i : Fin (T j) => ξ i = true) ∪
                      Finset.univ.filter (fun i : Fin (T j) => ¬ ξ i = true) = Finset.univ := by
                    ext i; simp [em]
                  rw [hun, Finset.card_univ, Fintype.card_fin]
                omega
              rw [hc, Finset.sum_const, hcard2, nsmul_eq_mul]; ring
            rw [ht1, hf1]; ring
          simp only [zj, bucketStat, hadd, hsum_sign]
        simp_rw [h1_rhs] at h1
        have hmv := bucketStat_mean_and_var (u := 0) (by norm_num) (by norm_num) (T j)
        simp only [zero_pow two_ne_zero, mul_zero, sub_zero, zero_add] at hmv
        rw [hmv.1, mul_zero] at h1
        have h2 := single_bucket_pois_to_binom (hlam_nn j) (hlam_nn j) (T j) (fun a c => zj j (a, c) ^ 2)
        rw [hu0, h2lam] at h2
        simp_rw [h1_rhs] at h2
        have h2_le : poisPMF (2 * lam j) (T j) * ∑ ξ : Fin (T j) → Bool, signProdProb 0 ξ * bucketStat ξ ^ 2 ≤
            (2 * (if 2 ≤ T j then (1 : ℝ) else 0)) * poisPMF (2 * lam j) (T j) := by
          rw [mul_comm (2 * _)]
          exact mul_le_mul_of_nonneg_left hmv.2 (poisPMF_nonneg (by linarith [hlam_nn j]) (T j))
        exact ⟨h0, h1, h2.le.trans h2_le⟩
      -- Now expand `∑ c ∈ box, poisBucketPMF c * (∑ j, zj j (c j))^2` via `Fintype.prod_sum` on `box`!
      have hbox_sum : ∀ g : Fin b → ℕ × ℕ → ℝ,
          ∑ c ∈ box, (∏ j : Fin b, poisPMF (lam j) (c j).1 * poisPMF (lam j) (c j).2 * g j (c j)) =
          ∏ j : Fin b, ∑ a ∈ Finset.range (T j + 1),
            poisPMF (lam j) a * poisPMF (lam j) (T j - a) * g j (a, T j - a) := by
        intro g
        have hbij : ∑ c ∈ box, (∏ j : Fin b, poisPMF (lam j) (c j).1 * poisPMF (lam j) (c j).2 * g j (c j)) =
            ∑ a : (j : Fin b) → { a : ℕ // a ∈ Finset.range (T j + 1) },
              ∏ j : Fin b, poisPMF (lam j) (a j).1 * poisPMF (lam j) (T j - (a j).1) * g j ((a j).1, T j - (a j).1) := by
          refine Finset.sum_bij (fun c hc j => ⟨(c j).1, by
              simp only [box, Fintype.mem_piFinset, Finset.mem_image] at hc
              rcases hc j with ⟨a, ha, heq⟩; rw [← heq]; exact ha⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro c1 hc1 c2 hc2 heq
            simp only [box, Fintype.mem_piFinset, Finset.mem_image] at hc1 hc2
            funext j
            rcases hc1 j with ⟨a1, _, h1⟩
            rcases hc2 j with ⟨a2, _, h2⟩
            have ha : a1 = a2 := by
              have := congrArg Subtype.val (congrFun heq j)
              dsimp only at this; rw [← h1, ← h2] at this; exact this
            rw [← h1, ← h2, ha]
          · intro a _
            refine ⟨fun j => ((a j).1, T j - (a j).1), ?_, by funext j; exact Subtype.ext rfl⟩
            simp only [box, Fintype.mem_piFinset, Finset.mem_image]
            intro j; exact ⟨(a j).1, (a j).2, rfl⟩
          · intro c hc
            simp only [box, Fintype.mem_piFinset, Finset.mem_image] at hc
            refine Finset.prod_congr rfl fun j _ => ?_
            rcases hc j with ⟨a, _, h1⟩
            dsimp only
            rw [← h1]
        rw [hbij, ← Fintype.prod_sum (fun j (a : { a : ℕ // a ∈ Finset.range (T j + 1) }) =>
          poisPMF (lam j) a.1 * poisPMF (lam j) (T j - a.1) * g j (a.1, T j - a.1))]
        refine Finset.prod_congr rfl fun j _ => ?_
        exact Finset.sum_coe_sort (Finset.range (T j + 1)) (fun a =>
          poisPMF (lam j) a * poisPMF (lam j) (T j - a) * g j (a, T j - a))
      have hsq_split :
          ∑ c ∈ box, poisBucketPMF P P buck σ t c * signedStat c ^ 2 =
          ∑ j1 : Fin b, ∑ j2 : Fin b,
            ∑ c ∈ box, poisBucketPMF P P buck σ t c * (zj j1 (c j1) * zj j2 (c j2)) := by
        have h1 : ∀ c, poisBucketPMF P P buck σ t c * signedStat c ^ 2 =
            ∑ j1 : Fin b, ∑ j2 : Fin b, poisBucketPMF P P buck σ t c * (zj j1 (c j1) * zj j2 (c j2)) := by
          intro c; unfold signedStat; rw [sq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j1 _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j2 _ => by simp only [zj]
        simp_rw [h1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j1 _ => Finset.sum_comm
      rw [hsq_split]
      have hterm_pair : ∀ j1 j2 : Fin b,
          ∑ c ∈ box, poisBucketPMF P P buck σ t c * (zj j1 (c j1) * zj j2 (c j2)) ≤
          if j1 = j2 then (2 * (if 2 ≤ T j1 then (1 : ℝ) else 0)) * (∏ j : Fin b, poisPMF (2 * lam j) (T j)) else 0 := by
        intro j1 j2
        by_cases hjj : j1 = j2
        · subst hjj
          rw [if_pos rfl]
          have hrew : ∀ c, poisBucketPMF P P buck σ t c * (zj j1 (c j1) * zj j1 (c j1)) =
              ∏ j : Fin b, poisPMF (lam j) (c j).1 * poisPMF (lam j) (c j).2 *
                (if j = j1 then zj j (c j) ^ 2 else 1) := by
            intro c; unfold poisBucketPMF; simp_rw [hlam_eq]
            symm
            rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
            simp [sq]
          simp_rw [hrew]
          rw [hbox_sum (fun j p => if j = j1 then zj j p ^ 2 else 1)]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j1)]
          have hrest : ∏ j ∈ Finset.univ.erase j1,
              ∑ a ∈ Finset.range (T j + 1), poisPMF (lam j) a * poisPMF (lam j) (T j - a) *
                (if j = j1 then zj j (a, T j - a) ^ 2 else 1) =
              ∏ j ∈ Finset.univ.erase j1, poisPMF (2 * lam j) (T j) :=
            Finset.prod_congr rfl fun j hj => by
              have hne : j ≠ j1 := (Finset.mem_erase.mp hj).1
              simp only [hne, ↓reduceIte, mul_one]
              exact (hbuck_moms j).1
          rw [hrest]; simp only [↓reduceIte]
          have hprod_nn : 0 ≤ ∏ j ∈ Finset.univ.erase j1, poisPMF (2 * lam j) (T j) :=
            Finset.prod_nonneg fun j _ => poisPMF_nonneg (by linarith [hlam_nn j]) (T j)
          calc
            _ ≤ ((2 * (if 2 ≤ T j1 then (1 : ℝ) else 0)) * poisPMF (2 * lam j1) (T j1)) *
                  ∏ j ∈ Finset.univ.erase j1, poisPMF (2 * lam j) (T j) :=
                mul_le_mul_of_nonneg_right (hbuck_moms j1).2.2 hprod_nn
            _ = (2 * (if 2 ≤ T j1 then (1 : ℝ) else 0)) *
                  (poisPMF (2 * lam j1) (T j1) * ∏ j ∈ Finset.univ.erase j1, poisPMF (2 * lam j) (T j)) := by ring
            _ = _ := by rw [Finset.mul_prod_erase Finset.univ (fun j => poisPMF (2 * lam j) (T j)) (Finset.mem_univ j1)]
        · rw [if_neg hjj]
          have hrew : ∀ c, poisBucketPMF P P buck σ t c * (zj j1 (c j1) * zj j2 (c j2)) =
              ∏ j : Fin b, poisPMF (lam j) (c j).1 * poisPMF (lam j) (c j).2 *
                (if j = j1 then zj j (c j) else if j = j2 then zj j (c j) else 1) := by
            intro c; unfold poisBucketPMF; simp_rw [hlam_eq]
            symm
            rw [Finset.prod_mul_distrib]
            congr 1
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j1)]
            have hj2 : j2 ∈ Finset.univ.erase j1 := Finset.mem_erase.mpr ⟨Ne.symm hjj, Finset.mem_univ j2⟩
            rw [← Finset.mul_prod_erase _ _ hj2]
            have hrest : ∏ j ∈ (Finset.univ.erase j1).erase j2,
                (if j = j1 then zj j (c j) else if j = j2 then zj j (c j) else 1) = 1 :=
              Finset.prod_eq_one fun j hj => by
                have h1 : j ≠ j2 := (Finset.mem_erase.mp hj).1
                have h2 : j ≠ j1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                simp [h1, h2]
            rw [hrest, mul_one]; simp [Ne.symm hjj]
          simp_rw [hrew]
          rw [hbox_sum (fun j p => if j = j1 then zj j p else if j = j2 then zj j p else 1)]
          have h0 : ∏ j : Fin b, ∑ a ∈ Finset.range (T j + 1), poisPMF (lam j) a * poisPMF (lam j) (T j - a) *
              (if j = j1 then zj j (a, T j - a) else if j = j2 then zj j (a, T j - a) else 1) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_univ j1)
            simp only [↓reduceIte]
            exact (hbuck_moms j1).2.1
          linarith
      calc
        _ ≤ ∑ j1 : Fin b, ∑ j2 : Fin b,
              if j1 = j2 then (2 * (if 2 ≤ T j1 then (1 : ℝ) else 0)) * (∏ j : Fin b, poisPMF (2 * lam j) (T j)) else 0 :=
          Finset.sum_le_sum fun j1 _ => Finset.sum_le_sum fun j2 _ => hterm_pair j1 j2
        _ = (∑ j1 : Fin b, 2 * (if 2 ≤ T j1 then (1 : ℝ) else 0)) * (∏ j : Fin b, poisPMF (2 * lam j) (T j)) := by
          simp_rw [Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.sum_mul]
        _ = (2 * (NT : ℝ)) * (∏ j : Fin b, poisPMF (2 * lam j) (T j)) := by
          congr 1; rw [← Finset.mul_sum]; congr 1
          simp [NT, Finset.sum_boole]
    calc
      ∑ c ∈ box, (if Tof c = T ∧ trialRejects c then poisBucketPMF P P buck σ t c else 0)
        ≤ ∑ c ∈ box, poisBucketPMF P P buck σ t c * (signedStat c ^ 2 / (1e4 * (1 + (NT : ℝ)))) :=
          Finset.sum_le_sum hind_le
      _ = (∑ c ∈ box, poisBucketPMF P P buck σ t c * signedStat c ^ 2) / (1e4 * (1 + (NT : ℝ))) := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun c _ => by ring
      _ ≤ (2 * (NT : ℝ) * (∏ j : Fin b, poisPMF (2 * lam j) (T j))) / (1e4 * (1 + (NT : ℝ))) :=
          div_le_div_of_nonneg_right hsum_box_sq (by positivity)
      _ = (2 * (NT : ℝ) / (1e4 * (1 + (NT : ℝ)))) * (∏ j : Fin b, poisPMF (2 * lam j) (T j)) := by ring
      _ ≤ (2e-4 : ℝ) * (∏ j : Fin b, poisPMF (2 * lam j) (T j)) := by
          apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun j _ => poisPMF_nonneg (by linarith [hlam_nn j]) (T j))
          rw [div_le_iff₀ (by positivity)]
          linarith
  -- Sum `hcond_cheb` over `T : Fin b → ℕ`!
  have hT_has : HasSum (fun T : Fin b → ℕ => ∏ j : Fin b, poisPMF (2 * lam j) (T j)) 1 := by
    have hprod_has : ∀ {m : ℕ} (f : Fin m → ℕ → ℝ),
        (∀ j r, 0 ≤ f j r) → (∀ j, HasSum (f j) 1) →
        HasSum (fun T : Fin m → ℕ => ∏ j : Fin m, f j (T j)) 1 := by
      intro m
      induction m with
      | zero => intro _ _ _; simp only [Finset.univ_eq_empty, Finset.prod_empty]; exact hasSum_unique _
      | succ m ih =>
        intro f hf0 hf1
        let e : (Fin (m + 1) → ℕ) ≃ (Fin m → ℕ) × ℕ :=
          { toFun := fun T => (fun j => T j.castSucc, T (Fin.last m))
            invFun := fun p j => if hj : j.1 < m then p.1 ⟨j.1, hj⟩ else p.2
            left_inv := fun T => by
              funext j; dsimp only; split_ifs with hj
              · rfl
              · have : j = Fin.last m := Fin.ext (by simp [Fin.last]; omega); rw [this]
            right_inv := fun p => by rcases p with ⟨a, c⟩; ext j; simp [j.2]; simp [Fin.last] }
        rw [← e.symm.hasSum_iff]
        have hprev := ih (fun j => f j.castSucc) (fun j => hf0 j.castSucc) (fun j => hf1 j.castSucc)
        have hmul := hasSum_prod_mul hprev (hf1 (Fin.last m))
          (fun T => Finset.prod_nonneg fun j _ => hf0 j.castSucc (T j)) (hf0 (Fin.last m))
        rw [mul_one] at hmul
        refine hmul.congr_fun fun z => ?_
        simp only [Function.comp_apply, Fin.prod_univ_castSucc, e, Equiv.coe_fn_symm_mk]
        congr 1
        · refine Finset.prod_congr rfl fun j _ => by simp [j.2]
        · simp [Fin.last]
    exact hprod_has (fun j => poisPMF (2 * lam j)) (fun j => poisPMF_nonneg (by linarith [hlam_nn j]))
      (fun j => hasSum_poisPMF (2 * lam j))
  have hrej_sum : Summable (fun c : Fin b → ℕ × ℕ => if trialRejects c then poisBucketPMF P P buck σ t c else 0) :=
    Summable.of_nonneg_of_le
      (fun c => by split_ifs <;> [exact Finset.prod_nonneg fun j _ => mul_nonneg (poisPMF_nonneg (by rw [hlam_eq]; exact hlam_nn j) _) (poisPMF_nonneg (by rw [hlam_eq]; exact hlam_nn j) _); exact le_rfl])
      (fun c => by split_ifs <;> [exact le_rfl; exact Finset.prod_nonneg fun j _ => mul_nonneg (poisPMF_nonneg (by rw [hlam_eq]; exact hlam_nn j) _) (poisPMF_nonneg (by rw [hlam_eq]; exact hlam_nn j) _)])
      hpmf_has.summable
  -- Partition `∑' c` by `Tof c : Fin b → ℕ`
  let eFib : (Fin b → ℕ × ℕ) ≃ Σ T : Fin b → ℕ, { c : Fin b → ℕ × ℕ // Tof c = T } :=
    { toFun := fun c => ⟨Tof c, ⟨c, rfl⟩⟩
      invFun := fun s => s.2.1
      left_inv := fun _ => rfl
      right_inv := fun ⟨T, ⟨c, h⟩⟩ => by subst h; rfl }
  unfold idealRejectProb
  let fRej : (Fin b → ℕ × ℕ) → ℝ := fun c => if trialRejects c then poisBucketPMF P P buck σ t c else 0
  change (∑' c, fRej c) ≤ 2e-4
  rw [← eFib.symm.tsum_eq]
  change (∑' s : Σ T : Fin b → ℕ, { c : Fin b → ℕ × ℕ // Tof c = T }, (fRej ∘ eFib.symm) s) ≤ 2e-4
  rw [Summable.tsum_sigma' (fun T => hrej_sum.comp_injective Subtype.val_injective) (eFib.symm.summable_iff.mpr hrej_sum)]
  have hfib_eq : ∀ T : Fin b → ℕ,
      (∑' s : { c : Fin b → ℕ × ℕ // Tof c = T }, (fRej ∘ eFib.symm) ⟨T, s⟩) =
      ∑' c : Fin b → ℕ × ℕ, if Tof c = T ∧ trialRejects c then poisBucketPMF P P buck σ t c else 0 := by
    intro T
    change (∑' s : { c : Fin b → ℕ × ℕ // Tof c = T }, fRej s.1) = _
    exact (tsum_subtype ({ c : Fin b → ℕ × ℕ | Tof c = T }) fRej).trans
      (tsum_congr fun c => by by_cases h1 : Tof c = T <;> by_cases h2 : trialRejects c <;> simp [fRej, Set.indicator, h1, h2])
  rw [tsum_congr hfib_eq]
  have hsum_fib : Summable (fun T : Fin b → ℕ => ∑' c, if Tof c = T ∧ trialRejects c then poisBucketPMF P P buck σ t c else 0) :=
    Summable.of_nonneg_of_le
      (fun T => tsum_nonneg fun c => by split_ifs <;> [exact Finset.prod_nonneg fun j _ => mul_nonneg (poisPMF_nonneg (by rw [hlam_eq]; exact hlam_nn j) _) (poisPMF_nonneg (by rw [hlam_eq]; exact hlam_nn j) _); exact le_rfl])
      hcond_cheb (hT_has.summable.mul_left 2e-4)
  calc
    _ ≤ ∑' T : Fin b → ℕ, (2e-4 : ℝ) * (∏ j : Fin b, poisPMF (2 * lam j) (T j)) :=
      hsum_fib.tsum_le_tsum hcond_cheb (hT_has.summable.mul_left 2e-4)
    _ = 2e-4 := by rw [tsum_mul_left, hT_has.tsum_eq, mul_one]

end InfoTheory.PaperProofs.CommConstrainedClosenessTesting
