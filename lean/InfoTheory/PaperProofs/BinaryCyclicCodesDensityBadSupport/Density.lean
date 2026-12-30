import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Asymptotics
import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Isolation

/-! Theorem 3 (density one), assembled.

Step 3 (order isolation) feeds the unspoiled primes of `𝒜₃ ∪ 𝒜₅ ∪ 𝒜₇` into
`isolation_bound`; Steps 1–2 show that all but `o(X)` integers `N ≤ X` are typical.
The three classical inputs enter only as the hypotheses `MertensThird`,
`SiegelWalfisz` and `BrunTitchmarsh`. -/

noncomputable section

open Real Finset Filter
open scoped Topology

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

/-- Membership in `𝓔_ε`: `N ≥ 16` and every nonzero binary cyclic code of length `N`
has `R δ ≤ exp(-(c_* - ε) log log N / log log log N)`. -/
def Egood (ε : ℝ) (N : ℕ) : Prop :=
  16 ≤ N ∧ ∀ [NeZero N] (C : CyclicCode N), C.IsNonzero →
    C.rate * C.relDist ≤
      Real.exp (-(cStar - ε) * (Real.log (Real.log N) / Real.log (Real.log (Real.log N))))

/-- `𝒜₃ ∪ 𝒜₅ ∪ 𝒜₇`. -/
def Aall (X : ℕ) : Finset ℕ := Aset X 3 ∪ Aset X 5 ∪ Aset X 7

lemma mem_Aset {X a p : ℕ} : p ∈ Aset X a ↔ (t1par (Yof (uX X)) < p ∧ p ≤ Nat.sqrt X) ∧
    p.Prime ∧ p ≡ a [MOD 8] ∧ Sieved (Yof (uX X)) p := by
  simp [Aset]

lemma Aall_prime {X p : ℕ} (h : p ∈ Aall X) : p.Prime := by
  simp only [Aall, mem_union] at h
  rcases h with (h | h) | h <;> exact (mem_Aset.1 h).2.1

/-! ### The constant of the collision bound -/

lemma logsq_bound (n : ℕ) :
    ((1 + Real.log n) / n) ^ 2 ≤ 25 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : Real.log n ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have := Real.log_le_rpow_div (x := (n : ℝ)) (ε := 1 / 4) hn0.le (by norm_num)
    linarith [show (n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) = 4 * (n : ℝ) ^ (1 / 4 : ℝ) by ring]
  have h14 : 1 ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have h5 : 1 + Real.log n ≤ 5 * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
  have hsq : (1 + Real.log n) ^ 2 ≤ 25 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
    nlinarith
  have hsplit : (n : ℝ) ^ 2 = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hn0, ← Real.rpow_natCast]; norm_num
  have hp : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn0 _
  rw [div_pow, div_le_iff₀ (by positivity), hsplit]
  calc (1 + Real.log n) ^ 2 ≤ 25 * (n : ℝ) ^ (1 / 2 : ℝ) := hsq
    _ = 25 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ)) := by
        field_simp

lemma summable_logsq : Summable (fun n : ℕ => ((1 + Real.log n) / n) ^ 2) :=
  Summable.of_nonneg_of_le (fun n => sq_nonneg _) logsq_bound
    ((Real.summable_nat_rpow_inv.2 (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 25)

/-- `K₀ = ∑_{n ≥ 1} ((1 + log n)/n)²`. -/
def K0 : ℝ := ∑' n : ℕ, ((1 + Real.log n) / n) ^ 2

lemma K0_nonneg : 0 ≤ K0 := tsum_nonneg fun n => sq_nonneg _

/-- The collision sum: `∑_{Y < ℓ ≤ X} (∑_{p ≤ X, p ≡ 1 (ℓ)} 1/p)² ≤ 2K₀ + 8(6 + 6u)²/Y`. -/
theorem spoil_total (hBT : BrunTitchmarsh) {X Y : ℕ} (hX : 3 ≤ X) (hY : 2 ≤ Y) :
    ∑ ℓ ∈ Ioc Y X with ℓ.Prime,
        (∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ 1 [MOD ℓ], 1 / (p : ℝ)) ^ 2
      ≤ 2 * K0 + 8 * (6 + 6 * uX X) ^ 2 / Y := by
  have hX3 : (3 : ℝ) ≤ X := by exact_mod_cast hX
  have hu0 : 0 ≤ uX X := loglog_nonneg_of_three_le hX3
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hterm : ∀ ℓ ∈ (Ioc Y X).filter Nat.Prime,
      (∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ 1 [MOD ℓ], 1 / (p : ℝ)) ^ 2 ≤
        2 * ((1 + Real.log ℓ) / ℓ) ^ 2 + 8 * (6 + 6 * uX X) ^ 2 * ((ℓ : ℝ) ^ 2)⁻¹ := by
    intro ℓ hℓ
    have hp := (mem_filter.1 hℓ).2
    have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hp.two_le
    have h := recip_AP_bound hBT hp hX
    have hS0 : 0 ≤ ∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ 1 [MOD ℓ], 1 / (p : ℝ) :=
      sum_nonneg fun _ _ => by positivity
    have hb : (6 + 6 * Real.log (Real.log X)) / ((ℓ : ℝ) - 1) ≤ 2 * (6 + 6 * uX X) / ℓ := by
      unfold uX
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      have : 0 ≤ 6 + 6 * Real.log (Real.log X) := by unfold uX at hu0; linarith
      nlinarith
    have ha0 : 0 ≤ (1 + Real.log ℓ) / ℓ := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ ℓ by linarith); positivity
    have hsum : ∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ 1 [MOD ℓ], 1 / (p : ℝ) ≤
        (1 + Real.log ℓ) / ℓ + 2 * (6 + 6 * uX X) / ℓ := by linarith
    have hsq := pow_le_pow_left₀ hS0 hsum 2
    refine hsq.trans ?_
    have e : (2 * (6 + 6 * uX X) / ℓ) ^ 2 = 4 * (6 + 6 * uX X) ^ 2 * ((ℓ : ℝ) ^ 2)⁻¹ := by
      field_simp; ring
    nlinarith [sq_nonneg ((1 + Real.log ℓ) / ℓ - 2 * (6 + 6 * uX X) / ℓ)]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 : ∑ ℓ ∈ (Ioc Y X).filter Nat.Prime, ((1 + Real.log ℓ) / ℓ) ^ 2 ≤ K0 :=
    summable_logsq.sum_le_tsum _ (fun n _ => sq_nonneg _)
  have h2 : ∑ ℓ ∈ (Ioc Y X).filter Nat.Prime, ((ℓ : ℝ) ^ 2)⁻¹ ≤ 1 / (Y : ℝ) := by
    calc ∑ ℓ ∈ (Ioc Y X).filter Nat.Prime, ((ℓ : ℝ) ^ 2)⁻¹ ≤ ∑ ℓ ∈ Ioc Y X, ((ℓ : ℝ) ^ 2)⁻¹ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ ≤ 1 / (Y : ℝ) := by
          rcases le_or_gt Y X with hYX | hYX
          · have := sum_Ioc_inv_sq_le_sub (α := ℝ) (by omega : Y ≠ 0) hYX
            have : (0 : ℝ) ≤ (X : ℝ)⁻¹ := by positivity
            rw [one_div]; linarith
          · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
  have h3 : 8 * (6 + 6 * uX X) ^ 2 * ∑ ℓ ∈ (Ioc Y X).filter Nat.Prime, ((ℓ : ℝ) ^ 2)⁻¹ ≤
      8 * (6 + 6 * uX X) ^ 2 / Y := by
    calc _ ≤ 8 * (6 + 6 * uX X) ^ 2 * (1 / (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  linarith

/-! ### Step 3: a typical `N` lies in `𝓔_ε` -/

lemma Y_lt_t1par {Y : ℕ} (hY : 2 ≤ Y) : (Y : ℝ) < t1par Y ∧ (16 : ℝ) < t1par Y := by
  have h := L1par_ge hY
  have hY2 : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have h1 := Real.add_one_le_exp (L1par Y)
  have h2 := t1par_ge Y
  constructor <;> nlinarith

lemma Qcls_of_mod {p : ℕ} :
    (p % 8 = 3 → Qcls p = 4) ∧ (p % 8 = 5 → Qcls p = 16) ∧ (p % 8 = 7 → Qcls p = 2) := by
  unfold Qcls
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [h]

/-- The local factor bound `1 - 1/Q + 1/p ≤ (1 - 1/Q) e^{2/p}`. -/
lemma factor_le {Q p : ℝ} (hQ : 2 ≤ Q) (hp : 0 < p) :
    1 - 1 / Q + 1 / p ≤ (1 - 1 / Q) * Real.exp (2 / p) := by
  have h1 : 1 / 2 ≤ 1 - 1 / Q := by
    have : 1 / Q ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQ
    linarith
  have h2 : 1 + 2 / p ≤ Real.exp (2 / p) := by
    have := Real.add_one_le_exp (2 / p); linarith
  have h3 : 1 / p ≤ (1 - 1 / Q) * (2 / p) := by
    have : (1 / 2) * (2 / p) ≤ (1 - 1 / Q) * (2 / p) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have e : (1 / 2) * (2 / p) = 1 / p := by field_simp
    linarith
  calc 1 - 1 / Q + 1 / p ≤ (1 - 1 / Q) * (1 + 2 / p) := by nlinarith
    _ ≤ (1 - 1 / Q) * Real.exp (2 / p) := mul_le_mul_of_nonneg_left h2 (by linarith)

/-- Product over one residue class. -/
lemma class_prod_le (P : Finset ℕ) {Q : ℕ} (hQ2 : 2 ≤ Q) (hQ : ∀ p ∈ P, Qcls p = Q)
    (hpos : ∀ p ∈ P, 0 < p) {m : ℝ} (hm : m ≤ P.card) :
    ∏ p ∈ P, (1 - 1 / (Qcls p : ℝ) + 1 / p) ≤
      Real.exp (-(m * Real.log ((Q : ℝ) / (Q - 1)))) * Real.exp (∑ p ∈ P, 2 / (p : ℝ)) := by
  have hQr : (2 : ℝ) ≤ Q := by exact_mod_cast hQ2
  have hq0 : 0 < 1 - 1 / (Q : ℝ) := by
    have : 1 / (Q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hQr
    linarith
  have hlog : 0 ≤ Real.log ((Q : ℝ) / (Q - 1)) :=
    Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  calc ∏ p ∈ P, (1 - 1 / (Qcls p : ℝ) + 1 / p)
      ≤ ∏ p ∈ P, ((1 - 1 / (Q : ℝ)) * Real.exp (2 / (p : ℝ))) := by
        refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
        · rw [hQ p hp]
          have : (0 : ℝ) ≤ 1 / p := by positivity
          linarith
        · rw [hQ p hp]
          exact factor_le hQr (by exact_mod_cast hpos p hp)
    _ = (1 - 1 / (Q : ℝ)) ^ P.card * Real.exp (∑ p ∈ P, 2 / (p : ℝ)) := by
        rw [prod_mul_distrib, prod_const, Real.exp_sum]
    _ ≤ Real.exp (-(m * Real.log ((Q : ℝ) / (Q - 1)))) * Real.exp (∑ p ∈ P, 2 / (p : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        have e : (1 - 1 / (Q : ℝ)) = Real.exp (-Real.log ((Q : ℝ) / (Q - 1))) := by
          rw [Real.exp_neg, Real.exp_log (by apply div_pos <;> linarith)]
          field_simp
        rw [e, ← Real.exp_nat_mul]
        apply Real.exp_le_exp.2
        nlinarith

lemma log_128_45 : Real.log (128 / 45) =
    Real.log ((4 : ℝ) / (4 - 1)) + Real.log ((16 : ℝ) / (16 - 1)) + Real.log ((2 : ℝ) / (2 - 1)) := by
  rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
  norm_num

set_option maxHeartbeats 1600000 in
/-- **Step 3.** A typical `N` belongs to `𝓔_ε`. -/
theorem typical_good {ε η ρ : ℝ} {X N : ℕ}
    (hη : 0 < η) (hη8 : η ≤ 1 / 8) (hρ : 0 < ρ) (hεc : 0 < cStar - ε)
    (hkey : cStar - ε / 2 ≤ Real.log (128 / 45) * ((1 - 2 * η) * ρ))
    (hr1 : 1 ≤ ε / 2 * (uX X / Real.log (uX X)))
    (hu : Real.exp 1 + Real.log 2 ≤ uX X)
    (hX : 3 ≤ X) (hY2 : 2 ≤ Yof (uX X))
    (ht1 : 4 * Real.log X ≤ t1par (Yof (uX X)))
    (hA : ∀ a : ℕ, Odd a → ρ * (uX X / Real.log (uX X)) ≤ recipA X a)
    (hN : Nat.sqrt X < N) (hNX : N ≤ X) (hN16 : 16 ≤ N)
    (hsq : ¬ ∃ q, q.Prime ∧ Yof (uX X) < q ∧ q ^ 2 ∣ N)
    (hf : ∀ a ∈ ({3, 5, 7} : Finset ℕ),
      (1 - η) * recipA X a < (fcount (Aset X a) N : ℝ))
    (hs : (scount (Yof (uX X)) (Aall X) N : ℝ) < η * (ρ * (uX X / Real.log (uX X)))) :
    Egood ε N := by
  classical
  refine ⟨hN16, ?_⟩
  intro _ C hC
  set u := uX X with hudef
  set Y := Yof u with hYdef
  set r := u / Real.log u with hrdef
  set t1 := t1par Y with ht1def
  have hu1 : 1 < Real.log u := by
    have hl2 := Real.log_two_gt_d9
    have he' : Real.exp 1 < u := by linarith
    have := Real.log_lt_log (Real.exp_pos 1) he'
    rwa [Real.log_exp] at this
  have hu0 : 0 < u := by linarith [Real.exp_pos 1, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hr0 : 0 < r := div_pos hu0 (by linarith)
  have hYt := Y_lt_t1par hY2
  -- the sets of unspoiled primes
  let Pc : ℕ → Finset ℕ := fun a => (Aset X a).filter (fun p => p ∣ N ∧ ¬ Spoiled Y N p)
  have hPc : ∀ a p, p ∈ Pc a → p ∈ Aset X a ∧ p ∣ N ∧ ¬ Spoiled Y N p := fun a p h => by
    simp only [Pc, mem_filter] at h; exact ⟨h.1, h.2⟩
  -- counts
  set m0 := (1 - 2 * η) * ρ * r with hm0
  have hcount : ∀ a ∈ ({3, 5, 7} : Finset ℕ), m0 ≤ (Pc a).card := by
    intro a ha
    have hodd : Odd a := by simp only [mem_insert, mem_singleton] at ha; rcases ha with h | h | h <;> subst h <;> decide
    have h1 : fcount (Aset X a) N ≤ (Pc a).card + scount Y (Aall X) N := by
      unfold fcount scount
      have hsplit := card_filter_add_card_filter_not
        (s := (Aset X a).filter (fun p => p ∣ N)) (fun p => Spoiled Y N p)
      have hA1 : ((Aset X a).filter (fun p => p ∣ N)).filter (fun p => ¬ Spoiled Y N p) = Pc a := by
        ext p; simp [Pc, and_assoc]
      have hA2 : #(((Aset X a).filter (fun p => p ∣ N)).filter (fun p => Spoiled Y N p)) ≤
          #((Aall X).filter (fun p => p ∣ N ∧ Spoiled Y N p)) := by
        apply card_le_card
        intro p hp
        simp only [mem_filter] at hp ⊢
        refine ⟨?_, hp.1.2, hp.2⟩
        simp only [Aall, mem_union, mem_insert, mem_singleton] at ha ⊢
        rcases ha with rfl | rfl | rfl
        · exact Or.inl (Or.inl hp.1.1)
        · exact Or.inl (Or.inr hp.1.1)
        · exact Or.inr hp.1.1
      rw [hA1] at hsplit
      omega
    have h2 := hf a ha
    have h3 := hA a hodd
    have h1r : (fcount (Aset X a) N : ℝ) ≤ (Pc a).card + scount Y (Aall X) N := by
      exact_mod_cast h1
    have : (1 - η) * (ρ * r) ≤ (1 - η) * recipA X a :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    rw [hm0]
    nlinarith
  -- disjointness of the classes
  have hmod : ∀ a p, p ∈ Pc a → p % 8 = a % 8 := fun a p h => (mem_Aset.1 (hPc a p h).1).2.2.1
  have hdisj : ∀ a b, a % 8 ≠ b % 8 → Disjoint (Pc a) (Pc b) := by
    intro a b hab
    rw [disjoint_left]; intro p hpa hpb
    exact hab ((hmod a p hpa).symm.trans (hmod b p hpb))
  set P := Pc 3 ∪ Pc 5 ∪ Pc 7 with hPdef
  have hPmem : ∀ p ∈ P, ∃ a ∈ ({3, 5, 7} : Finset ℕ), p ∈ Pc a := by
    intro p hp
    simp only [hPdef, mem_union] at hp
    rcases hp with (h | h) | h
    · exact ⟨3, by simp, h⟩
    · exact ⟨5, by simp, h⟩
    · exact ⟨7, by simp, h⟩
  -- the hypotheses of the isolation bound
  have hPprop : ∀ p ∈ P, p.Prime ∧ p ∣ N ∧ ¬ p ^ 2 ∣ N ∧ 16 < p ∧
      (p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7) ∧ Isolated N p := by
    intro p hp
    obtain ⟨a, ha, hpa⟩ := hPmem p hp
    obtain ⟨hpA, hpN, hns⟩ := hPc a p hpa
    obtain ⟨⟨ht1p, _⟩, hpp, hpmod, hsv⟩ := mem_Aset.1 hpA
    have ht1p' : (t1 : ℝ) < p := by exact_mod_cast ht1p
    have hYp : Y < p := by
      have : (Y : ℝ) < p := hYt.1.trans ht1p'
      exact_mod_cast this
    refine ⟨hpp, hpN, fun h => hsq ⟨p, hpp, hYp, h⟩, ?_, ?_, ?_⟩
    · have : (16 : ℝ) < p := hYt.2.trans ht1p'
      exact_mod_cast this
    · have := hmod a p hpa
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> omega
    · intro ℓ hℓ hℓ2 hℓp
      have hYℓ : Y < ℓ := by
        by_contra hc; push_neg at hc
        have h3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
        exact hsv ℓ (mem_oddPrimesLE.2 ⟨h3, hc, hℓ⟩) hℓp
      exact ⟨fun q hq hqN hqp hℓq => hns ⟨q, hq, hqN, hqp, ℓ, hℓ, hYℓ, hℓp, hℓq⟩,
        fun h => hsq ⟨ℓ, hℓ, hYℓ, h⟩⟩
  have hiso := isolation_bound P hPprop C hC
  -- `∑_{p ∈ P} 2/p ≤ 1`
  have hP2 : ∑ p ∈ P, 2 / (p : ℝ) ≤ 1 := by
    have hcardP : (P.card : ℝ) * Real.log 2 ≤ Real.log X := by
      have hdvd : ∏ p ∈ P, p ∣ N :=
        Finset.prod_primes_dvd N (fun p hp => (hPprop p hp).1.prime) (fun p hp => (hPprop p hp).2.1)
      have hle : ∏ p ∈ P, p ≤ X := (Nat.le_of_dvd (by omega) hdvd).trans hNX
      have h2 : 2 ^ P.card ≤ ∏ p ∈ P, p :=
        Finset.pow_card_le_prod _ _ _ fun p hp => (hPprop p hp).1.two_le
      have h3 : ((2 : ℕ) : ℝ) ^ P.card ≤ X := by exact_mod_cast h2.trans hle
      have := Real.log_le_log (by positivity) h3
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hcard2 : (P.card : ℝ) ≤ 2 * Real.log X := by nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
    have ht1pos : (0 : ℝ) < t1 := by linarith [hYt.2]
    calc ∑ p ∈ P, 2 / (p : ℝ) ≤ ∑ p ∈ P, 2 / (t1 : ℝ) := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨a, _, hpa⟩ := hPmem p hp
          have : (t1 : ℝ) < p := by exact_mod_cast (mem_Aset.1 (hPc a p hpa).1).1.1
          exact div_le_div_of_nonneg_left (by norm_num) ht1pos this.le
      _ = P.card * (2 / (t1 : ℝ)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 1 := by
          rw [mul_div_assoc', div_le_one ht1pos]
          have : (4 : ℝ) * Real.log X ≤ t1 := ht1
          nlinarith
  -- the product bound
  have hpos : ∀ a p, p ∈ Pc a → 0 < p := fun a p h => (mem_Aset.1 (hPc a p h).1).2.1.pos
  have hQ3 : ∀ p ∈ Pc 3, Qcls p = 4 := fun p h => Qcls_of_mod.1 (hmod 3 p h)
  have hQ5 : ∀ p ∈ Pc 5, Qcls p = 16 := fun p h => Qcls_of_mod.2.1 (hmod 5 p h)
  have hQ7 : ∀ p ∈ Pc 7, Qcls p = 2 := fun p h => Qcls_of_mod.2.2 (hmod 7 p h)
  have hb3 := class_prod_le (Pc 3) (by norm_num) hQ3 (hpos 3) (hcount 3 (by simp))
  have hb5 := class_prod_le (Pc 5) (by norm_num) hQ5 (hpos 5) (hcount 5 (by simp))
  have hb7 := class_prod_le (Pc 7) (by norm_num) hQ7 (hpos 7) (hcount 7 (by simp))
  have hd35 : Disjoint (Pc 3) (Pc 5) := hdisj 3 5 (by norm_num)
  have hd357 : Disjoint (Pc 3 ∪ Pc 5) (Pc 7) :=
    disjoint_union_left.2 ⟨hdisj 3 7 (by norm_num), hdisj 5 7 (by norm_num)⟩
  have hnn : ∀ a, 0 ≤ ∏ p ∈ Pc a, (1 - 1 / (Qcls p : ℝ) + 1 / p) := fun a =>
    prod_nonneg fun p hp => by
      have hq : (2 : ℝ) ≤ Qcls p := by
        unfold Qcls; split_ifs <;> norm_num
      have : 1 / (Qcls p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hq
      have : (0 : ℝ) ≤ 1 / p := by positivity
      linarith
  have hprod : ∏ p ∈ P, (1 - 1 / (Qcls p : ℝ) + 1 / p) ≤
      Real.exp (-(m0 * Real.log (128 / 45)) + 1) := by
    rw [hPdef, prod_union hd357, prod_union hd35]
    have hsum2 : ∑ p ∈ P, 2 / (p : ℝ) = ∑ p ∈ Pc 3, 2 / (p : ℝ) + ∑ p ∈ Pc 5, 2 / (p : ℝ) +
        ∑ p ∈ Pc 7, 2 / (p : ℝ) := by
      rw [hPdef, sum_union hd357, sum_union hd35]
    have e : Real.exp (-(m0 * Real.log ((4 : ℕ) / ((4 : ℕ) - 1 : ℝ)))) *
          Real.exp (∑ p ∈ Pc 3, 2 / (p : ℝ)) *
        (Real.exp (-(m0 * Real.log ((16 : ℕ) / ((16 : ℕ) - 1 : ℝ)))) *
          Real.exp (∑ p ∈ Pc 5, 2 / (p : ℝ))) *
        (Real.exp (-(m0 * Real.log ((2 : ℕ) / ((2 : ℕ) - 1 : ℝ)))) *
          Real.exp (∑ p ∈ Pc 7, 2 / (p : ℝ)))
        = Real.exp (-(m0 * Real.log (128 / 45)) + ∑ p ∈ P, 2 / (p : ℝ)) := by
      rw [hsum2, log_128_45]
      simp only [← Real.exp_add]
      congr 1
      push_cast
      ring
    calc (∏ p ∈ Pc 3, (1 - 1 / (Qcls p : ℝ) + 1 / p)) * (∏ p ∈ Pc 5, (1 - 1 / (Qcls p : ℝ) + 1 / p))
          * (∏ p ∈ Pc 7, (1 - 1 / (Qcls p : ℝ) + 1 / p))
        ≤ _ := by
          apply mul_le_mul (mul_le_mul hb3 hb5 (hnn 5) (by positivity)) hb7 (hnn 7) (by positivity)
      _ = Real.exp (-(m0 * Real.log (128 / 45)) + ∑ p ∈ P, 2 / (p : ℝ)) := e
      _ ≤ Real.exp (-(m0 * Real.log (128 / 45)) + 1) := Real.exp_le_exp.2 (by linarith)
  -- monotonicity of `x / log x`
  have hgN : Real.log (Real.log N) / Real.log (Real.log (Real.log N)) ≤ r := by
    set x := Real.log (Real.log N) with hx
    have hV := loglog_sqrt_ge hX
    have hNV : (Nat.sqrt X : ℝ) + 1 ≤ N := by exact_mod_cast hN
    have hVpos : 0 < Real.log ((Nat.sqrt X : ℝ) + 1) := Real.log_pos (by
      have : (0 : ℝ) ≤ Nat.sqrt X := Nat.cast_nonneg _
      have hs : 1 ≤ Nat.sqrt X := Nat.le_sqrt.2 (by omega)
      have : (1 : ℝ) ≤ Nat.sqrt X := by exact_mod_cast hs
      linarith)
    have hxlow : u - Real.log 2 ≤ x :=
      hV.trans (Real.log_le_log hVpos (Real.log_le_log (by positivity) hNV))
    have hxe : Real.exp 1 ≤ x := by linarith
    have hN16r : (16 : ℝ) ≤ N := by exact_mod_cast hN16
    have hN1 : (1 : ℝ) < N := by linarith
    have hxu : x ≤ u := Real.log_le_log (Real.log_pos hN1)
      (Real.log_le_log (by linarith) (by exact_mod_cast hNX))
    have hanti := Real.log_div_self_antitoneOn (show x ∈ Set.Ici (Real.exp 1) from hxe)
      (show u ∈ Set.Ici (Real.exp 1) from hxe.trans hxu) hxu
    have hx0 : 0 < x := (Real.exp_pos 1).trans_le hxe
    have hlx : 0 < Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hxe
      rw [Real.log_exp] at this; linarith
    simp only at hanti
    rw [hrdef, div_le_div_iff₀ hlx (by linarith)]
    rw [div_le_div_iff₀ hu0 hx0] at hanti
    linarith
  -- conclusion
  have hlam : 0 < Real.log (128 / 45) := Real.log_pos (by norm_num)
  calc C.rate * C.relDist ≤ ∏ p ∈ P, (1 - 1 / (Qcls p : ℝ) + 1 / p) := hiso
    _ ≤ Real.exp (-(m0 * Real.log (128 / 45)) + 1) := hprod
    _ ≤ Real.exp (-(cStar - ε) * r) := by
        apply Real.exp_le_exp.2
        have : (cStar - ε / 2) * r ≤ m0 * Real.log (128 / 45) := by
          rw [hm0]
          have := mul_le_mul_of_nonneg_right hkey hr0.le
          nlinarith
        nlinarith
    _ ≤ Real.exp (-(cStar - ε) * (Real.log (Real.log N) / Real.log (Real.log (Real.log N)))) := by
        apply Real.exp_le_exp.2
        nlinarith

/-! ### The counting argument -/

set_option maxHeartbeats 1600000 in
open Classical in
theorem density_main (hM : MertensThird) (hSW : SiegelWalfisz) (hBT : BrunTitchmarsh)
    {ε : ℝ} (hε : 0 < ε) (hεc : ε < cStar) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, (1 - δ) * X ≤ (#{N ∈ Ioc 0 X | Egood ε N} : ℝ) := by
  classical
  have hlam : 0 < Real.log (128 / 45) := Real.log_pos (by norm_num)
  have hlam2 : Real.log (128 / 45) ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 / 45 by norm_num); linarith
  have hκ : 0 < kappa := by
    have : 0 < cStar := hε.trans hεc
    rw [cStar_eq] at this
    exact pos_of_mul_pos_left this hlam.le
  have hκh := kappa_le_half
  set η := min (ε / 8) (kappa / 4) with hηdef
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηε : η ≤ ε / 8 := min_le_left _ _
  have hηκ : η ≤ kappa / 4 := min_le_right _ _
  have hη8 : η ≤ 1 / 8 := by linarith
  set ρ := kappa - η with hρdef
  have hρ : 0 < ρ := by linarith
  have hkey : cStar - ε / 2 ≤ Real.log (128 / 45) * ((1 - 2 * η) * ρ) := by
    rw [cStar_eq, hρdef]
    have h1 : kappa - 2 * η ≤ (1 - 2 * η) * (kappa - η) := by nlinarith
    nlinarith
  have hA := recipA_lower hM hSW hη
  -- constants for the bad sets
  set Cr := 24 / (δ * η ^ 2 * ρ) + 32 * K0 / (δ * η * ρ) + 2 / ε + 1 with hCr
  set Cl := 2304 * 16 / (δ * η * ρ) + 2 with hCl
  have hK0 := K0_nonneg
  have hu : ∀ᶠ u : ℝ in atTop,
      Cr ≤ u / Real.log u ∧ Cl ≤ Real.log u ∧ 8 / δ + 3 ≤ (Yof u : ℝ) ∧
      Real.exp 1 + Real.log 2 ≤ u ∧ u ≤ (Yof u : ℝ) := by
    have h1 : ∀ᶠ u : ℝ in atTop, Cr ≤ u / Real.log u := by
      filter_upwards [ev_log_le Cr, Real.tendsto_log_atTop.eventually_gt_atTop 0] with u h hl
      rwa [le_div_iff₀ hl]
    have h3 := tendsto_natCast_atTop_atTop.comp tendsto_Yof |>.eventually_ge_atTop (8 / δ + 3)
    have h5 : ∀ᶠ u : ℝ in atTop, u ≤ (Yof u : ℝ) := by
      filter_upwards [eventually_ge_atTop (1 : ℝ),
        Real.tendsto_log_atTop.eventually_ge_atTop 2] with u hu1 hl
      have := Nat.sub_one_lt_floor (u * Real.log u ^ 2)
      have h4 : 4 ≤ Real.log u ^ 2 := by nlinarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ u)
      unfold Yof; linarith
    filter_upwards [h1, Real.tendsto_log_atTop.eventually_ge_atTop Cl, h3,
      eventually_ge_atTop (Real.exp 1 + Real.log 2), h5] with u a b c d e
    exact ⟨a, b, c, d, e⟩
  filter_upwards [hA, tendsto_uX.eventually hu, eventually_ge_atTop (⌈64 / δ ^ 2⌉₊ + 289)]
    with X hAX huX hXb
  obtain ⟨hr, hl, hYb, hue, huY⟩ := huX
  set u := uX X with hudef
  set Y := Yof u with hYdef
  set r := u / Real.log u with hrdef
  have hX289 : 289 ≤ X := by omega
  have hX3 : 3 ≤ X := by omega
  have hXr : (289 : ℝ) ≤ X := by exact_mod_cast hX289
  have hX0 : (0 : ℝ) < X := by linarith
  have hδ8 : 0 ≤ 8 / δ := by positivity
  have hY3 : (3 : ℝ) ≤ Y := by linarith
  have hY2 : 2 ≤ Y := by exact_mod_cast (show (2 : ℝ) ≤ Y by linarith)
  have hlu : 2 ≤ Real.log u := by
    have : (0 : ℝ) ≤ 2304 * 16 / (δ * η * ρ) := by positivity
    linarith
  have hu0 : 0 < u := by linarith [Real.exp_pos 1, Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have hr0 : 0 < r := div_pos hu0 (by linarith)
  have hrge : ∀ c : ℝ, 0 ≤ c → c ≤ Cr → c ≤ r := fun c _ hc => hc.trans hr
  have hc1 : 0 ≤ 24 / (δ * η ^ 2 * ρ) := by positivity
  have hc2 : 0 ≤ 32 * K0 / (δ * η * ρ) := by positivity
  have hc3 : 0 ≤ 2 / ε := by positivity
  -- Step 1 conclusion
  have hAodd : ∀ a : ℕ, Odd a → ρ * r ≤ recipA X a := hAX
  have hApos : ∀ a : ℕ, Odd a → 0 < recipA X a := fun a ha =>
    (mul_pos hρ hr0).trans_le (hAodd a ha)
  -- `t₁ ≥ 4 log X`
  have ht1 : 4 * Real.log X ≤ t1par Y := by
    have hL := L1par_ge hY2
    have hlX : 0 < Real.log X := Real.log_pos (by linarith)
    have hexpu : Real.exp u = Real.log X := by rw [hudef, uX, Real.exp_log hlX]
    have hl4 : Real.log 4 < 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9; linarith
    have hstep : u + Real.log 4 ≤ L1par Y := by nlinarith
    calc 4 * Real.log X = Real.exp (u + Real.log 4) := by
          rw [Real.exp_add, hexpu, Real.exp_log (by norm_num)]; ring
      _ ≤ Real.exp (L1par Y) := Real.exp_le_exp.2 hstep
      _ ≤ t1par Y := t1par_ge Y
  -- the bad sets
  set B0 := (Ioc 0 X).filter (fun N => N ≤ Nat.sqrt X)
  set B1 := (Ioc 0 X).filter (fun N => ∃ q, q.Prime ∧ Y < q ∧ q ^ 2 ∣ N)
  set Bc : ℕ → Finset ℕ := fun a => (Ioc 0 X).filter
    (fun N => (fcount (Aset X a) N : ℝ) ≤ (1 - η) * ∑ p ∈ Aset X a, 1 / (p : ℝ))
  set BS := (Ioc 0 X).filter (fun N => η * (ρ * r) ≤ (scount Y (Aall X) N : ℝ))
  set G := (Ioc 0 X).filter (fun N => Egood ε N)
  have hcover : Ioc 0 X ⊆ G ∪ B0 ∪ B1 ∪ Bc 3 ∪ Bc 5 ∪ Bc 7 ∪ BS := by
    intro N hN
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨⟨⟨⟨⟨hG, h0⟩, h1⟩, h3⟩, h5⟩, h7⟩, hS⟩ := hcon
    have hN' := mem_Ioc.1 hN
    have hNs : Nat.sqrt X < N := by
      by_contra h; exact h0 (mem_filter.2 ⟨hN, by omega⟩)
    have hs16 : 16 ≤ Nat.sqrt X := Nat.le_sqrt.2 (by omega)
    apply hG
    refine mem_filter.2 ⟨hN, typical_good (ε := ε) hη hη8 hρ (by linarith) hkey ?_ hue hX3 hY2 ht1
      hAodd hNs hN'.2 (by omega) (fun h => h1 (mem_filter.2 ⟨hN, h⟩)) ?_ ?_⟩
    · have : 2 / ε ≤ r := hrge _ hc3 (by linarith)
      rw [div_le_iff₀ hε] at this
      linarith
    · intro a ha
      simp only [mem_insert, mem_singleton] at ha
      have hBc : ∀ a, N ∉ Bc a → (1 - η) * recipA X a < (fcount (Aset X a) N : ℝ) := by
        intro a h
        by_contra h'; push_neg at h'
        exact h (mem_filter.2 ⟨hN, h'⟩)
      rcases ha with rfl | rfl | rfl
      · exact hBc 3 h3
      · exact hBc 5 h5
      · exact hBc 7 h7
    · by_contra h'; push_neg at h'
      exact hS (mem_filter.2 ⟨hN, h'⟩)
  have hcard := card_le_card hcover
  have hcardU : #(G ∪ B0 ∪ B1 ∪ Bc 3 ∪ Bc 5 ∪ Bc 7 ∪ BS) ≤
      #G + #B0 + #B1 + #(Bc 3) + #(Bc 5) + #(Bc 7) + #BS := by
    refine (card_union_le _ _).trans ?_
    gcongr
    refine (card_union_le _ _).trans ?_
    gcongr
    refine (card_union_le _ _).trans ?_
    gcongr
    refine (card_union_le _ _).trans ?_
    gcongr
    refine (card_union_le _ _).trans ?_
    gcongr
    exact card_union_le _ _
  have hX' : (X : ℝ) ≤ #G + #B0 + #B1 + #(Bc 3) + #(Bc 5) + #(Bc 7) + #BS := by
    have : X ≤ #G + #B0 + #B1 + #(Bc 3) + #(Bc 5) + #(Bc 7) + #BS := by
      have := hcard.trans hcardU; simpa using this
    exact_mod_cast this
  -- the six bounds
  have hB0 : (#B0 : ℝ) ≤ δ / 8 * X := by
    refine (small_count X).trans ?_
    have hXd : 64 / δ ^ 2 ≤ (X : ℝ) := by
      have := Nat.le_ceil (64 / δ ^ 2)
      have : ((⌈64 / δ ^ 2⌉₊ + 289 : ℕ) : ℝ) ≤ X := by exact_mod_cast hXb
      push_cast at this; linarith
    have hsX : Real.sqrt X * Real.sqrt X = X := Real.mul_self_sqrt hX0.le
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
    have h8 : 8 ≤ δ * Real.sqrt X := by
      have h64 : 64 ≤ δ ^ 2 * X := by rwa [div_le_iff₀ (by positivity), mul_comm] at hXd
      by_contra hc
      push_neg at hc
      have hlt := mul_self_lt_mul_self (by positivity : 0 ≤ δ * Real.sqrt X) hc
      have e : δ * Real.sqrt X * (δ * Real.sqrt X) = δ ^ 2 * X := by
        have : δ * Real.sqrt X * (δ * Real.sqrt X) = δ ^ 2 * (Real.sqrt X * Real.sqrt X) := by ring
        rw [this, hsX]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h8 hs0.le
    calc Real.sqrt X ≤ Real.sqrt X * (δ * Real.sqrt X) / 8 := by linarith
      _ = δ / 8 * (Real.sqrt X * Real.sqrt X) := by ring
      _ = δ / 8 * X := by rw [hsX]
  have hB1 : (#B1 : ℝ) ≤ δ / 8 * X := by
    refine (squarefull_count Y X (by omega)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 8 / δ ≤ (Y : ℝ) := by linarith
    rw [div_le_iff₀ hδ] at this
    nlinarith
  have hBc : ∀ a : ℕ, Odd a → (#(Bc a) : ℝ) ≤ δ / 8 * X := by
    intro a ha
    have hprime : ∀ p ∈ Aset X a, p.Prime := fun p hp => (mem_Aset.1 hp).2.1
    have hS := hApos a ha
    have h := second_moment (Aset X a) hprime X hη hS
    refine h.trans ?_
    have hcardA : ((Aset X a).card : ℝ) ≤ X := by
      have : (Aset X a).card ≤ X := by
        calc (Aset X a).card ≤ (Ioc (t1par Y) (Nat.sqrt X)).card := card_filter_le _ _
          _ ≤ (Ioc 0 X).card := card_le_card (Ioc_subset_Ioc (Nat.zero_le _) (Nat.sqrt_le_self X))
          _ = X := by simp
      exact_mod_cast this
    have hSr : ρ * r ≤ ∑ p ∈ Aset X a, 1 / (p : ℝ) := hAodd a ha
    have hr24 : 24 / (δ * η ^ 2 * ρ) ≤ r := hrge _ hc1 (by linarith)
    rw [div_le_iff₀ (mul_pos (by positivity) (show 0 < ∑ p ∈ Aset X a, 1 / (p : ℝ) from hS))]
    have h1 : (X : ℝ) + 2 * (Aset X a).card ≤ 3 * X := by linarith
    have h2 : 24 ≤ δ * η ^ 2 * ρ * r := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hr24
    have h3 : δ / 8 * X * (η ^ 2 * (ρ * r)) ≤ δ / 8 * X * (η ^ 2 * ∑ p ∈ Aset X a, 1 / (p : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul_of_nonneg_left hSr (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ X / 8 by positivity)
    linarith
  have hBS : (#BS : ℝ) ≤ δ / 8 * X := by
    have hprime : ∀ p ∈ Aall X, p.Prime := fun p hp => Aall_prime hp
    have hm := markov_count (fun N => (scount Y (Aall X) N : ℝ)) X
      (show 0 < η * (ρ * r) by positivity) (fun N => Nat.cast_nonneg _)
    have hsp := spoiled_sum (Aall X) hprime Y X
    have htot := spoil_total hBT hX3 hY2
    refine hm.trans ?_
    rw [div_le_iff₀ (by positivity)]
    have hE : ∑ N ∈ Ioc 0 X, (scount Y (Aall X) N : ℝ) ≤ X * (2 * K0 + 8 * (6 + 6 * u) ^ 2 / Y) :=
      hsp.trans (mul_le_mul_of_nonneg_left htot (Nat.cast_nonneg _))
    -- `8 (6 + 6u)² / Y ≤ 2304 r / log u`
    have hY' : u * Real.log u ^ 2 / 2 ≤ (Y : ℝ) := by
      have := Nat.sub_one_lt_floor (u * Real.log u ^ 2)
      have hul : 2 ≤ u * Real.log u ^ 2 / 2 := by
        have : (4 : ℝ) ≤ Real.log u ^ 2 := by nlinarith
        have : (1 : ℝ) ≤ u := by
          have := Real.exp_one_gt_d9; have := Real.log_two_gt_d9; linarith
        nlinarith
      have hYf : (Y : ℝ) = (⌊u * Real.log u ^ 2⌋₊ : ℝ) := rfl
      rw [hYf]; linarith
    have hu1 : 1 ≤ u := by
      have := Real.exp_one_gt_d9; have := Real.log_two_gt_d9; linarith
    have hlu0 : 0 < Real.log u := by linarith
    have h288 : 8 * (6 + 6 * u) ^ 2 / Y ≤ 2304 * r / Real.log u := by
      have hYpos : (0 : ℝ) < Y := by linarith
      rw [div_le_iff₀ hYpos, hrdef]
      have e : 2304 * (u / Real.log u) / Real.log u * Y ≥
          2304 * (u / Real.log u) / Real.log u * (u * Real.log u ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hY' (by positivity)
      have e2 : 2304 * (u / Real.log u) / Real.log u * (u * Real.log u ^ 2 / 2) = 1152 * u ^ 2 := by
        field_simp <;> norm_num
      have h6 : (6 + 6 * u) ^ 2 ≤ (12 * u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
    have hrl : 2304 * 16 / (δ * η * ρ) ≤ Real.log u := by linarith
    have hrk : 32 * K0 / (δ * η * ρ) ≤ r := hrge _ hc2 (by linarith)
    have hA1 : 2 * K0 ≤ δ / 16 * (η * (ρ * r)) := by
      rw [div_le_iff₀ (by positivity)] at hrk
      linarith
    have hA2 : 2304 * r / Real.log u ≤ δ / 16 * (η * (ρ * r)) := by
      rw [div_le_iff₀ hlu0]
      rw [div_le_iff₀ (by positivity)] at hrl
      have := mul_le_mul_of_nonneg_left hrl hr0.le
      linarith
    have : X * (2 * K0 + 8 * (6 + 6 * u) ^ 2 / Y) ≤ δ / 8 * X * (η * (ρ * r)) := by
      have h : 2 * K0 + 8 * (6 + 6 * u) ^ 2 / Y ≤ δ / 8 * (η * (ρ * r)) := by linarith
      calc (X : ℝ) * (2 * K0 + 8 * (6 + 6 * u) ^ 2 / Y) ≤ X * (δ / 8 * (η * (ρ * r))) :=
            mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = δ / 8 * X * (η * (ρ * r)) := by ring
    exact hE.trans this
  have hB3 := hBc 3 (by decide)
  have hB5 := hBc 5 (by decide)
  have hB7 := hBc 7 (by decide)
  have hGX : (#G : ℝ) = #{N ∈ Ioc 0 X | Egood ε N} := rfl
  rw [← hGX]
  linarith [hX', hB0, hB1, hB3, hB5, hB7, hBS]

/-- `R δ ≤ 1` for every nonzero binary cyclic code. -/
lemma rate_relDist_le_one {N : ℕ} [NeZero N] (C : CyclicCode N) (hC : C.IsNonzero) :
    C.rate * C.relDist ≤ 1 := by
  have := isolation_bound (N := N) ∅ (by simp) C hC
  simpa using this

open Classical in
/-- **Theorem 2 of the paper (density-one asymptotic badness), conditional on the cited inputs.**
For every `ε > 0` the set `𝓔_ε` has natural density `1`. -/
theorem density_one (hM : MertensThird) (hSW : SiegelWalfisz) (hBT : BrunTitchmarsh)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun X : ℕ => (#{N ∈ Icc 1 X | Egood ε N} : ℝ) / X) atTop (𝓝 1) := by
  classical
  have hIcc : ∀ X : ℕ, Icc 1 X = Ioc 0 X := fun X => by ext N; simp; omega
  have hlow : ∀ δ > 0, ∀ᶠ X : ℕ in atTop, (1 - δ) * X ≤ (#{N ∈ Icc 1 X | Egood ε N} : ℝ) := by
    intro δ hδ
    simp_rw [hIcc]
    rcases lt_or_ge ε cStar with hεc | hεc
    · exact density_main hM hSW hBT hε hεc hδ
    · -- every `N ≥ 16` is in `𝓔_ε`
      have hall : ∀ N, 16 ≤ N → Egood ε N := by
        intro N hN
        refine ⟨hN, fun C hC => (rate_relDist_le_one C hC).trans ?_⟩
        apply Real.one_le_exp
        have hN' : (16 : ℝ) ≤ N := by exact_mod_cast hN
        have h1 : 1 < Real.log N := log_gt_one_of_three_le (by linarith)
        have hl16 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
        have h2 : 1 < Real.log (Real.log N) := by
          rw [Real.lt_log_iff_exp_lt (by linarith)]
          have : Real.log 16 ≤ Real.log N := Real.log_le_log (by norm_num) hN'
          have h3 : Real.exp 1 < Real.log 16 := by
            have e : Real.log 16 = 4 * Real.log 2 := by
              rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
            have := Real.log_two_gt_d9
            have := Real.exp_one_lt_d9
            rw [e]; linarith
          linarith
        have h3 : 0 < Real.log (Real.log (Real.log N)) := Real.log_pos h2
        have : 0 ≤ Real.log (Real.log N) / Real.log (Real.log (Real.log N)) := by positivity
        exact mul_nonneg (by linarith) this
      filter_upwards [eventually_ge_atTop ⌈16 / δ⌉₊] with X hX
      have hsub : Ioc 15 X ⊆ (Ioc 0 X).filter (Egood ε) := by
        intro N hN
        have := mem_Ioc.1 hN
        exact mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, this.2⟩, hall N (by omega)⟩
      have h1 := card_le_card hsub
      have h2 : (#(Ioc 15 X) : ℝ) = X - 15 ∨ X < 15 := by
        rcases le_or_gt 15 X with h | h
        · left; simp; rw [Nat.cast_sub h]; norm_num
        · right; exact h
      have hXd : 16 / δ ≤ (X : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hX)
      have h16 : 16 ≤ δ * X := by rwa [div_le_iff₀ hδ, mul_comm] at hXd
      have h1r : (#(Ioc 15 X) : ℝ) ≤ #((Ioc 0 X).filter (Egood ε)) := by exact_mod_cast h1
      rcases h2 with h2 | h2
      · rw [h2] at h1r; linarith
      · have : (X : ℝ) < 15 := by exact_mod_cast h2
        have : (0 : ℝ) ≤ #((Ioc 0 X).filter (Egood ε)) := Nat.cast_nonneg _
        nlinarith
  rw [tendsto_order]
  constructor
  · intro a ha
    set δ := (1 - a) / 2 with hδ
    have hδ0 : 0 < δ := by linarith
    filter_upwards [hlow δ hδ0, eventually_gt_atTop 0] with X h hX
    have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
    rw [lt_div_iff₀ hX0]
    have e : (1 - δ) * X = a * X + δ * X := by rw [hδ]; ring
    linarith [mul_pos hδ0 hX0]
  · intro b hb
    filter_upwards [eventually_gt_atTop 0] with X hX
    have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
    rw [div_lt_iff₀ hX0]
    have : #{N ∈ Icc 1 X | Egood ε N} ≤ X := by
      calc #{N ∈ Icc 1 X | Egood ε N} ≤ #(Icc 1 X) := card_filter_le _ _
        _ = X := by simp
    have : (#{N ∈ Icc 1 X | Egood ε N} : ℝ) ≤ X := by exact_mod_cast this
    have := mul_lt_mul_of_pos_right hb hX0
    linarith

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
