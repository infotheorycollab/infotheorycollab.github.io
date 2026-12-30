import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Abel

/-! Step 2 of Theorem 3: counting over `N ∈ {1, …, X}`.

* The second-moment (Chebyshev) bound for `f_A(N) = #{p ∈ A : p ∣ N}`.
* The collision count for spoiled primes, reduced to sums over progressions
  `p ≡ 1 (mod ℓ)`, and Markov's inequality.
* The count of `N` divisible by `q²` for some prime `q > Y`. -/

noncomputable section

open Real Finset

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

open Classical in
/-- `f_A(N)`: the number of primes of `A` dividing `N`. -/
def fcount (A : Finset ℕ) (N : ℕ) : ℕ := #{p ∈ A | p ∣ N}

/-- A prime `p ∣ N` is spoiled (at level `Y`) if some other prime `q ∣ N` shares with it a
prime `ℓ > Y` dividing both `p - 1` and `q - 1`. -/
def Spoiled (Y N p : ℕ) : Prop :=
  ∃ q, q.Prime ∧ q ∣ N ∧ q ≠ p ∧ ∃ ℓ, ℓ.Prime ∧ Y < ℓ ∧ ℓ ∣ p - 1 ∧ ℓ ∣ q - 1

open Classical in
/-- `S_spoil(N)`: the number of spoiled primes of `A` dividing `N`. -/
def scount (Y : ℕ) (A : Finset ℕ) (N : ℕ) : ℕ := #{p ∈ A | p ∣ N ∧ Spoiled Y N p}

lemma card_dvd_le (X d : ℕ) : (#{N ∈ Ioc 0 X | d ∣ N} : ℝ) ≤ (X : ℝ) / d := by
  rw [Nat.Ioc_filter_dvd_card_eq_div]; exact Nat.cast_div_le

lemma card_dvd_ge (X d : ℕ) : (X : ℝ) / d - 1 ≤ #{N ∈ Ioc 0 X | d ∣ N} := by
  rw [Nat.Ioc_filter_dvd_card_eq_div, ← Nat.floor_div_eq_div (K := ℝ)]
  exact (Nat.sub_one_lt_floor _).le

lemma fcount_eq (A : Finset ℕ) (N : ℕ) :
    (fcount A N : ℝ) = ∑ p ∈ A, (if p ∣ N then (1 : ℝ) else 0) := by
  classical
  unfold fcount
  rw [card_filter]; push_cast; rfl

/-- **Second moment.** For a finite set `A` of primes with `S = ∑_{p ∈ A} 1/p > 0`,
`#{N ≤ X : f_A(N) ≤ (1 - η) S} ≤ (X + 2|A|)/(η² S)`. -/
theorem second_moment (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (X : ℕ) {η : ℝ} (hη : 0 < η)
    (hS : 0 < ∑ p ∈ A, 1 / (p : ℝ)) :
    (#{N ∈ Ioc 0 X | (fcount A N : ℝ) ≤ (1 - η) * ∑ p ∈ A, 1 / (p : ℝ)} : ℝ)
      ≤ ((X : ℝ) + 2 * A.card) / (η ^ 2 * ∑ p ∈ A, 1 / (p : ℝ)) := by
  classical
  set S := ∑ p ∈ A, 1 / (p : ℝ) with hSdef
  have hpos : ∀ p ∈ A, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hA p hp).pos
  -- first moment
  have hsum1 : (X : ℝ) * S - A.card ≤ ∑ N ∈ Ioc 0 X, (fcount A N : ℝ) := by
    simp_rw [fcount_eq]
    rw [sum_comm]
    have : ∀ p ∈ A, (X : ℝ) / p - 1 ≤ ∑ N ∈ Ioc 0 X, (if p ∣ N then (1 : ℝ) else 0) := by
      intro p _; rw [sum_boole]; exact card_dvd_ge X p
    calc (X : ℝ) * S - A.card = ∑ p ∈ A, ((X : ℝ) / p - 1) := by
          rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hSdef, mul_sum]
          congr 1
          exact sum_congr rfl fun p _ => by ring
      _ ≤ _ := sum_le_sum this
  -- second moment
  have hsum2 : ∑ N ∈ Ioc 0 X, (fcount A N : ℝ) ^ 2 ≤ (X : ℝ) * S + X * S ^ 2 := by
    have hre : ∑ N ∈ Ioc 0 X, (fcount A N : ℝ) ^ 2 = ∑ p ∈ A, ∑ q ∈ A, ∑ N ∈ Ioc 0 X,
        (if p ∣ N then (1 : ℝ) else 0) * (if q ∣ N then (1 : ℝ) else 0) := by
      simp_rw [fcount_eq, sq, sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
    rw [hre]
    have hterm : ∀ p ∈ A, ∀ q ∈ A,
        ∑ N ∈ Ioc 0 X, (if p ∣ N then (1 : ℝ) else 0) * (if q ∣ N then (1 : ℝ) else 0)
          ≤ (if q = p then (X : ℝ) / p else 0) + (X : ℝ) / p * (1 / q) := by
      intro p hp q hq
      have hcnt : ∑ N ∈ Ioc 0 X, (if p ∣ N then (1 : ℝ) else 0) * (if q ∣ N then (1 : ℝ) else 0)
          = (#{N ∈ Ioc 0 X | p ∣ N ∧ q ∣ N} : ℝ) := by
        rw [← sum_boole]; refine sum_congr rfl fun N _ => ?_
        by_cases h1 : p ∣ N <;> by_cases h2 : q ∣ N <;> simp [h1, h2]
      rw [hcnt]
      have hnn : (0 : ℝ) ≤ (X : ℝ) / p * (1 / q) := by
        have := hpos p hp; have := hpos q hq; positivity
      by_cases hqp : q = p
      · subst hqp
        rw [if_pos rfl]
        have : #{N ∈ Ioc 0 X | q ∣ N ∧ q ∣ N} = #{N ∈ Ioc 0 X | q ∣ N} := by
          congr 1; ext N; simp
        rw [this]
        linarith [card_dvd_le X q]
      · rw [if_neg hqp, zero_add]
        have hcop : Nat.Coprime p q :=
          (Nat.coprime_primes (hA p hp) (hA q hq)).2 (Ne.symm hqp)
        have : #{N ∈ Ioc 0 X | p ∣ N ∧ q ∣ N} = #{N ∈ Ioc 0 X | p * q ∣ N} := by
          congr 1; ext N
          simp only [mem_filter]
          constructor
          · rintro ⟨h, h1, h2⟩; exact ⟨h, hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
          · rintro ⟨h, h1⟩
            exact ⟨h, (dvd_mul_right p q).trans h1, (dvd_mul_left q p).trans h1⟩
        rw [this]
        refine (card_dvd_le X (p * q)).trans (le_of_eq ?_)
        have := hpos p hp; have := hpos q hq
        push_cast; field_simp
    calc ∑ p ∈ A, ∑ q ∈ A, ∑ N ∈ Ioc 0 X,
          (if p ∣ N then (1 : ℝ) else 0) * (if q ∣ N then (1 : ℝ) else 0)
        ≤ ∑ p ∈ A, ∑ q ∈ A, ((if q = p then (X : ℝ) / p else 0) + (X : ℝ) / p * (1 / q)) :=
          sum_le_sum fun p hp => sum_le_sum fun q hq => hterm p hp q hq
      _ = ∑ p ∈ A, ((X : ℝ) / p + (X : ℝ) / p * S) := by
          refine sum_congr rfl fun p hp => ?_
          rw [sum_add_distrib, sum_ite_eq' A p, if_pos hp, ← mul_sum]
      _ = (X : ℝ) * S + X * S ^ 2 := by
          have hXS : ∑ p ∈ A, (X : ℝ) / p = X * S := by
            rw [hSdef, mul_sum]; exact sum_congr rfl fun p _ => by ring
          rw [sum_add_distrib, ← sum_mul, hXS]
          ring
  -- variance
  have hcardX : (#(Ioc 0 X) : ℝ) = X := by simp
  have hvar : ∑ N ∈ Ioc 0 X, ((fcount A N : ℝ) - S) ^ 2 ≤ (X : ℝ) * S + 2 * S * A.card := by
    have : ∑ N ∈ Ioc 0 X, ((fcount A N : ℝ) - S) ^ 2
        = ∑ N ∈ Ioc 0 X, (fcount A N : ℝ) ^ 2 - 2 * S * ∑ N ∈ Ioc 0 X, (fcount A N : ℝ)
          + X * S ^ 2 := by
      rw [← hcardX]
      simp_rw [sub_sq]
      rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sum]
      congr 1; congr 1
      refine sum_congr rfl fun N _ => by ring
    rw [this]
    nlinarith
  -- Chebyshev
  set B := (Ioc 0 X).filter (fun N => (fcount A N : ℝ) ≤ (1 - η) * S)
  have hB : (B.card : ℝ) * (η ^ 2 * S ^ 2) ≤ ∑ N ∈ Ioc 0 X, ((fcount A N : ℝ) - S) ^ 2 := by
    calc (B.card : ℝ) * (η ^ 2 * S ^ 2) = ∑ N ∈ B, η ^ 2 * S ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ N ∈ B, ((fcount A N : ℝ) - S) ^ 2 := by
          refine sum_le_sum fun N hN => ?_
          have h := (mem_filter.1 hN).2
          have h1 : η * S ≤ S - fcount A N := by linarith
          have h2 : 0 ≤ η * S := by positivity
          nlinarith
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun _ _ _ => sq_nonneg _)
  rw [le_div_iff₀ (by positivity)]
  have : (B.card : ℝ) * (η ^ 2 * S) * S ≤ ((X : ℝ) + 2 * A.card) * S := by nlinarith
  exact le_of_mul_le_mul_right this hS

/-- **Collisions.** The total number of spoiled primes over `N ≤ X` is at most
`X ∑_{Y < ℓ ≤ X} (∑_{p ≤ X, p ≡ 1 (ℓ)} 1/p)²`. -/
theorem spoiled_sum (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (Y X : ℕ) :
    ∑ N ∈ Ioc 0 X, (scount Y A N : ℝ) ≤
      X * ∑ ℓ ∈ Ioc Y X with ℓ.Prime,
        (∑ p ∈ Ioc 0 X with p.Prime ∧ p ≡ 1 [MOD ℓ], 1 / (p : ℝ)) ^ 2 := by
  classical
  set L := (Ioc Y X).filter Nat.Prime
  let P : ℕ → Finset ℕ := fun ℓ => (Ioc 0 X).filter (fun p => p.Prime ∧ p ≡ 1 [MOD ℓ])
  let G : ℕ → ℕ → ℕ → ℝ := fun N ℓ p =>
    ∑ q ∈ P ℓ, (if q ≠ p ∧ p ∣ N ∧ q ∣ N then (1 : ℝ) else 0)
  have hGnn : ∀ N ℓ p, 0 ≤ G N ℓ p := fun N ℓ p =>
    sum_nonneg fun q _ => by split_ifs <;> norm_num
  have hmemP : ∀ {ℓ p : ℕ}, p.Prime → p ≤ X → ℓ ∣ p - 1 → p ∈ P ℓ := by
    intro ℓ p hp hpX hd
    simp only [P, mem_filter, mem_Ioc]
    exact ⟨⟨hp.pos, hpX⟩, hp, ((Nat.modEq_iff_dvd' hp.one_le).2 hd).symm⟩
  -- pointwise bound
  have hpt : ∀ N ∈ Ioc 0 X, (scount Y A N : ℝ) ≤ ∑ ℓ ∈ L, ∑ p ∈ P ℓ, G N ℓ p := by
    intro N hN
    have hN0 : 0 < N := (mem_Ioc.1 hN).1
    have hNX : N ≤ X := (mem_Ioc.1 hN).2
    unfold scount
    rw [card_filter]; push_cast
    have h1 : ∀ p ∈ A, (if p ∣ N ∧ Spoiled Y N p then (1 : ℝ) else 0) ≤
        ∑ ℓ ∈ L, (if p ∈ P ℓ then G N ℓ p else 0) := by
      intro p hpA
      split_ifs with hc
      · obtain ⟨hpN, q, hq, hqN, hqp, ℓ, hℓ, hYℓ, hℓp, hℓq⟩ := hc
        have hpX : p ≤ X := (Nat.le_of_dvd hN0 hpN).trans hNX
        have hqX : q ≤ X := (Nat.le_of_dvd hN0 hqN).trans hNX
        have hq2 := hq.two_le
        have hℓX : ℓ ≤ X := by
          have : ℓ ≤ q - 1 := Nat.le_of_dvd (by omega) hℓq
          omega
        have hp' : p.Prime := hA p hpA
        have hpP : p ∈ P ℓ := hmemP hp' hpX hℓp
        have hqP : q ∈ P ℓ := hmemP hq hqX hℓq
        have hℓL : ℓ ∈ L := by
          simp only [L, mem_filter, mem_Ioc]; exact ⟨⟨hYℓ, hℓX⟩, hℓ⟩
        calc (1 : ℝ) = if q ≠ p ∧ p ∣ N ∧ q ∣ N then (1 : ℝ) else 0 := by
              rw [if_pos ⟨hqp, hpN, hqN⟩]
          _ ≤ G N ℓ p := single_le_sum (f := fun q => if q ≠ p ∧ p ∣ N ∧ q ∣ N then (1 : ℝ) else 0)
              (fun q _ => by split_ifs <;> norm_num) hqP
          _ = if p ∈ P ℓ then G N ℓ p else 0 := by rw [if_pos hpP]
          _ ≤ ∑ ℓ ∈ L, (if p ∈ P ℓ then G N ℓ p else 0) :=
              single_le_sum (f := fun ℓ => if p ∈ P ℓ then G N ℓ p else 0)
                (fun ℓ _ => by split_ifs; exacts [hGnn N ℓ p, le_rfl]) hℓL
      · exact sum_nonneg fun ℓ _ => by split_ifs; exacts [hGnn N ℓ p, le_rfl]
    calc ∑ p ∈ A, (if p ∣ N ∧ Spoiled Y N p then (1 : ℝ) else 0)
        ≤ ∑ p ∈ A, ∑ ℓ ∈ L, (if p ∈ P ℓ then G N ℓ p else 0) := sum_le_sum h1
      _ = ∑ ℓ ∈ L, ∑ p ∈ A, (if p ∈ P ℓ then G N ℓ p else 0) := sum_comm
      _ ≤ ∑ ℓ ∈ L, ∑ p ∈ P ℓ, G N ℓ p := by
          refine sum_le_sum fun ℓ _ => ?_
          rw [← sum_filter]
          exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.1 hp).2)
            (fun p _ _ => hGnn N ℓ p)
  calc ∑ N ∈ Ioc 0 X, (scount Y A N : ℝ)
      ≤ ∑ N ∈ Ioc 0 X, ∑ ℓ ∈ L, ∑ p ∈ P ℓ, G N ℓ p := sum_le_sum hpt
    _ = ∑ ℓ ∈ L, ∑ p ∈ P ℓ, ∑ q ∈ P ℓ,
          ∑ N ∈ Ioc 0 X, (if q ≠ p ∧ p ∣ N ∧ q ∣ N then (1 : ℝ) else 0) := by
        rw [sum_comm]; refine sum_congr rfl fun ℓ _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun p _ => ?_
        rw [sum_comm]
    _ ≤ ∑ ℓ ∈ L, ∑ p ∈ P ℓ, ∑ q ∈ P ℓ, (X : ℝ) * ((1 / (p : ℝ)) * (1 / (q : ℝ))) := by
        refine sum_le_sum fun ℓ _ => sum_le_sum fun p hp => sum_le_sum fun q hq => ?_
        have hpp : p.Prime := (mem_filter.1 hp).2.1
        have hqq : q.Prime := (mem_filter.1 hq).2.1
        have hp0 : (0 : ℝ) < p := by exact_mod_cast hpp.pos
        have hq0 : (0 : ℝ) < q := by exact_mod_cast hqq.pos
        rw [sum_boole]
        by_cases hqp : q = p
        · have : #{N ∈ Ioc 0 X | q ≠ p ∧ p ∣ N ∧ q ∣ N} = 0 := by
            rw [card_eq_zero, filter_eq_empty_iff]; intro N _ h; exact h.1 hqp
          rw [this, Nat.cast_zero]; positivity
        · have hcop : Nat.Coprime p q := (Nat.coprime_primes hpp hqq).2 (Ne.symm hqp)
          have : #{N ∈ Ioc 0 X | q ≠ p ∧ p ∣ N ∧ q ∣ N} = #{N ∈ Ioc 0 X | p * q ∣ N} := by
            congr 1; ext N
            simp only [mem_filter]
            constructor
            · rintro ⟨h, _, h1, h2⟩; exact ⟨h, hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
            · rintro ⟨h, h1⟩
              exact ⟨h, hqp, (dvd_mul_right p q).trans h1, (dvd_mul_left q p).trans h1⟩
          rw [this]
          refine (card_dvd_le X (p * q)).trans (le_of_eq ?_)
          push_cast; field_simp
    _ = X * ∑ ℓ ∈ L, (∑ p ∈ P ℓ, 1 / (p : ℝ)) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun ℓ _ => ?_
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun p _ => ?_
        rw [mul_sum]

/-- **Markov's inequality** for counts. -/
theorem markov_count (f : ℕ → ℝ) (X : ℕ) {c : ℝ} (hc : 0 < c) (hf : ∀ N, 0 ≤ f N) :
    (#{N ∈ Ioc 0 X | c ≤ f N} : ℝ) ≤ (∑ N ∈ Ioc 0 X, f N) / c := by
  classical
  rw [le_div_iff₀ hc]
  calc (#{N ∈ Ioc 0 X | c ≤ f N} : ℝ) * c = ∑ N ∈ (Ioc 0 X).filter (fun N => c ≤ f N), c := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ N ∈ (Ioc 0 X).filter (fun N => c ≤ f N), f N := sum_le_sum fun N hN => (mem_filter.1 hN).2
    _ ≤ ∑ N ∈ Ioc 0 X, f N := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun N _ _ => hf N)

open Classical in
/-- **Squarefull part.** `#{N ≤ X : q² ∣ N for some prime q > Y} ≤ X / Y`. -/
theorem squarefull_count (Y X : ℕ) (hY : 0 < Y) :
    (#{N ∈ Ioc 0 X | ∃ q, q.Prime ∧ Y < q ∧ q ^ 2 ∣ N} : ℝ) ≤ (X : ℝ) / Y := by
  classical
  have hsub : (Ioc 0 X).filter (fun N => ∃ q, q.Prime ∧ Y < q ∧ q ^ 2 ∣ N) ⊆
      (Ioc Y X).biUnion (fun q => (Ioc 0 X).filter (fun N => q ^ 2 ∣ N)) := by
    intro N hN
    obtain ⟨hN', q, hq, hYq, hqN⟩ := mem_filter.1 hN
    have hN0 := (mem_Ioc.1 hN').1
    have hqX : q ≤ X := by
      have h1 : q ^ 2 ≤ N := Nat.le_of_dvd hN0 hqN
      have h2 : q ≤ q ^ 2 := by nlinarith [hq.one_lt]
      exact h2.trans (h1.trans (mem_Ioc.1 hN').2)
    exact mem_biUnion.2 ⟨q, mem_Ioc.2 ⟨hYq, hqX⟩, mem_filter.2 ⟨hN', hqN⟩⟩
  have hcard := (card_le_card hsub).trans card_biUnion_le
  have hYr : (0 : ℝ) < Y := by exact_mod_cast hY
  calc (#{N ∈ Ioc 0 X | ∃ q, q.Prime ∧ Y < q ∧ q ^ 2 ∣ N} : ℝ)
      ≤ ∑ q ∈ Ioc Y X, (#{N ∈ Ioc 0 X | q ^ 2 ∣ N} : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ q ∈ Ioc Y X, (X : ℝ) * ((q : ℝ) ^ 2)⁻¹ := by
        refine sum_le_sum fun q _ => (card_dvd_le X (q ^ 2)).trans (le_of_eq ?_)
        push_cast; ring
    _ = (X : ℝ) * ∑ q ∈ Ioc Y X, ((q : ℝ) ^ 2)⁻¹ := by rw [mul_sum]
    _ ≤ (X : ℝ) * (1 / (Y : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rcases le_or_gt Y X with hYX | hYX
        · have := sum_Ioc_inv_sq_le_sub (α := ℝ) hY.ne' hYX
          have : (0 : ℝ) ≤ (X : ℝ)⁻¹ := by positivity
          rw [one_div]; linarith
        · rw [Ioc_eq_empty (by omega), sum_empty]; positivity
    _ = (X : ℝ) / Y := by ring

/-- `#{N ≤ X : N ≤ √X} ≤ √X`. -/
theorem small_count (X : ℕ) : (#{N ∈ Ioc 0 X | N ≤ Nat.sqrt X} : ℝ) ≤ Real.sqrt X := by
  classical
  have h1 : #{N ∈ Ioc 0 X | N ≤ Nat.sqrt X} ≤ Nat.sqrt X := by
    calc #{N ∈ Ioc 0 X | N ≤ Nat.sqrt X} ≤ #(Ioc 0 (Nat.sqrt X)) := by
          apply card_le_card; intro N hN
          obtain ⟨h1, h2⟩ := mem_filter.1 hN
          exact mem_Ioc.2 ⟨(mem_Ioc.1 h1).1, h2⟩
      _ = Nat.sqrt X := by simp
  have h2 : (Nat.sqrt X : ℝ) ≤ Real.sqrt X := Real.nat_sqrt_le_real_sqrt
  calc (#{N ∈ Ioc 0 X | N ≤ Nat.sqrt X} : ℝ) ≤ Nat.sqrt X := by exact_mod_cast h1
    _ ≤ _ := h2

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
