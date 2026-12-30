import InfoTheory.PaperProofs.ZeroErrorMacAdderSupport.Adaptive
import InfoTheory.Known.Certificates.ZeroErrorMacAdder
import Mathlib.Logic.Relation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Cross-Collision SCC Obstructions to Finite Attainment

Formalizes:
- **Theorem 2** (`scc_obstruction_bound`, `scc_obstruction_not_attained`): any UD pair
  `(A, B)` admitting an equal-size alternative partner `(A', B)` (`A ≠ A'`) with a good
  exceptional symbol in `D(A, A'; B)` admits length-`md` UD pairs beating `(|A||B|)^m` by
  an `Ω(√m)` factor, and therefore cannot attain `zeroErrorAdderMACSumCapacity`.
- **Corollary 2** (`acyclic_complement_obstruction`): if `A ≠ Ā` and `D(A, Ā; B)` is
  acyclic, then every symbol in `Ā \ A` is good and `(A, B)` cannot attain capacity.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ZeroErrorMacAdder

open InfoTheory

/-- Directed arc `b → b'` in the cross-collision digraph `D(A, A'; B)`. -/
def crossArc {d : ℕ} (A A' B : Finset (Fin d → Fin 2))
    (b b' : Fin d → Fin 2) : Prop :=
  b ∈ B ∧ b' ∈ B ∧
  ∃ a ∈ A \ A', ∃ a' ∈ A' \ A,
    ∀ i : Fin d, (a i).1 + (b i).1 = (a' i).1 + (b' i).1

/-- Mutual reachability (same strongly connected component) in `D(A, A'; B)`. -/
def sameSCC {d : ℕ} (A A' B : Finset (Fin d → Fin 2))
    (b b' : Fin d → Fin 2) : Prop :=
  Relation.ReflTransGen (crossArc A A' B) b b' ∧
  Relation.ReflTransGen (crossArc A A' B) b' b

/-- An exceptional symbol `a' ∈ A' \ A` is good if every cross-collision involving `a'`
    crosses between distinct SCCs of `D(A, A'; B)`. -/
def IsGoodSymbol {d : ℕ} (A A' B : Finset (Fin d → Fin 2))
    (a' : Fin d → Fin 2) : Prop :=
  a' ∈ A' \ A ∧
  ∀ a ∈ A \ A', ∀ b ∈ B, ∀ b' ∈ B,
    (∀ i : Fin d, (a i).1 + (b i).1 = (a' i).1 + (b' i).1) →
    ¬ sameSCC A A' B b b'

/-- The finset `J ⊆ A' \ A` of good symbols in `D(A, A'; B)`. -/
noncomputable def goodSymbols {d : ℕ} (A A' B : Finset (Fin d → Fin 2)) :
    Finset (Fin d → Fin 2) := by
  classical
  exact (A' \ A).filter (fun a' =>
    ∀ a ∈ A \ A', ∀ b ∈ B, ∀ b' ∈ B,
      (∀ i : Fin d, (a i).1 + (b i).1 = (a' i).1 + (b' i).1) →
      ¬ sameSCC A A' B b b')

theorem mem_goodSymbols {d : ℕ} {A A' B : Finset (Fin d → Fin 2)} {a' : Fin d → Fin 2} :
    a' ∈ goodSymbols A A' B ↔ IsGoodSymbol A A' B a' := by
  classical
  simp [goodSymbols, IsGoodSymbol]

/-- A topological numbering `s : B → ℤ` of the SCC condensation of `D(A, A'; B)`. -/
def IsTopologicalSCCNumbering {d : ℕ} (A A' B : Finset (Fin d → Fin 2))
    (s : (Fin d → Fin 2) → ℤ) : Prop :=
  (∀ b ∈ B, ∀ b' ∈ B, sameSCC A A' B b b' → s b = s b') ∧
  (∀ b ∈ B, ∀ b' ∈ B, crossArc A A' B b b' → ¬ sameSCC A A' B b b' → s b < s b')

theorem IsTopologicalSCCNumbering.le_of_arc {d : ℕ} {A A' B : Finset (Fin d → Fin 2)}
    {s : (Fin d → Fin 2) → ℤ} (hs : IsTopologicalSCCNumbering A A' B s)
    {b b' : Fin d → Fin 2} (harc : crossArc A A' B b b') : s b ≤ s b' := by
  by_cases h : sameSCC A A' B b b'
  · exact le_of_eq (hs.1 b harc.1 b' harc.2.1 h)
  · exact le_of_lt (hs.2 b harc.1 b' harc.2.1 harc h)

/-- Canonical topological SCC numbering: number of vertices in `B` that can reach `b`. -/
noncomputable def canonTopoNum {d : ℕ} (A A' B : Finset (Fin d → Fin 2))
    (b : Fin d → Fin 2) : ℤ := by
  classical
  exact ((B.filter (fun x => Relation.ReflTransGen (crossArc A A' B) x b)).card : ℤ)

theorem canonTopoNum_isTopological {d : ℕ} (A A' B : Finset (Fin d → Fin 2)) :
    IsTopologicalSCCNumbering A A' B (canonTopoNum A A' B) := by
  classical
  constructor
  · intro b _ b' _ hsame
    unfold canonTopoNum
    congr 2
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨hx, h⟩ => ⟨hx, h.trans hsame.1⟩, fun ⟨hx, h⟩ => ⟨hx, h.trans hsame.2⟩⟩
  · intro b _ b' hb' harc hnsame
    unfold canonTopoNum
    have hsub : B.filter (fun x => Relation.ReflTransGen (crossArc A A' B) x b) ⊂
        B.filter (fun x => Relation.ReflTransGen (crossArc A A' B) x b') := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨b', ?_, ?_⟩
        · simp [hb', Relation.ReflTransGen.refl]
        · simp only [Finset.mem_filter, not_and]
          intro _ hreach
          exact hnsame ⟨Relation.ReflTransGen.single harc, hreach⟩
      · intro x hx
        simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hx.2.trans (Relation.ReflTransGen.single harc)⟩
    exact_mod_cast Finset.card_lt_card hsub

/-- Mean `μ = E[s(Y)]` for `Y` uniform on `B`. -/
noncomputable def scoreMean {d : ℕ} (B : Finset (Fin d → Fin 2))
    (s : (Fin d → Fin 2) → ℤ) : ℝ :=
  (∑ b ∈ B, (s b : ℝ)) / (B.card : ℝ)

/-- Variance `σ² = Var(s(Y))` for `Y` uniform on `B`. -/
noncomputable def scoreVar {d : ℕ} (B : Finset (Fin d → Fin 2))
    (s : (Fin d → Fin 2) → ℤ) : ℝ :=
  (∑ b ∈ B, ((s b : ℝ) - scoreMean B s) ^ 2) / (B.card : ℝ)

/-- Standard deviation `σ = √(Var(s(Y)))`. -/
noncomputable def scoreStd {d : ℕ} (B : Finset (Fin d → Fin 2))
    (s : (Fin d → Fin 2) → ℤ) : ℝ :=
  Real.sqrt (scoreVar B s)

theorem scoreVar_nonneg {d : ℕ} (B : Finset (Fin d → Fin 2))
    (s : (Fin d → Fin 2) → ℤ) : 0 ≤ scoreVar B s :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem scoreStd_nonneg {d : ℕ} (B : Finset (Fin d → Fin 2))
    (s : (Fin d → Fin 2) → ℤ) : 0 ≤ scoreStd B s :=
  Real.sqrt_nonneg _

theorem scoreStd_sq {d : ℕ} (B : Finset (Fin d → Fin 2))
    (s : (Fin d → Fin 2) → ℤ) : scoreStd B s ^ 2 = scoreVar B s :=
  Real.sq_sqrt (scoreVar_nonneg B s)

private theorem sum_centered_eq_zero {d : ℕ} {B : Finset (Fin d → Fin 2)} (hB : B.Nonempty)
    (s : (Fin d → Fin 2) → ℤ) :
    ∑ b ∈ B, ((s b : ℝ) - scoreMean B s) = 0 := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  unfold scoreMean
  have hBpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hB)
  field_simp [hBpos]
  ring

private theorem sum_sq_centered_pi {d : ℕ} {B : Finset (Fin d → Fin 2)} (hB : B.Nonempty)
    (s : (Fin d → Fin 2) → ℤ) :
    ∀ m : ℕ,
      ∑ y ∈ Fintype.piFinset (fun _ : Fin m => B),
        ((∑ i : Fin m, (s (y i) : ℝ)) - (m : ℝ) * scoreMean B s) ^ 2 =
      (B.card : ℝ) ^ m * ((m : ℝ) * scoreVar B s)
  | 0 => by simp
  | m + 1 => by
    -- Bijection between piFinset (Fin (m+1)) B and piFinset (Fin m) B ×ˢ B
    have hBij : ∑ y ∈ Fintype.piFinset (fun _ : Fin (m + 1) => B),
        ((∑ i : Fin (m + 1), (s (y i) : ℝ)) - ((m + 1 : ℕ) : ℝ) * scoreMean B s) ^ 2 =
        ∑ p ∈ Fintype.piFinset (fun _ : Fin m => B) ×ˢ B,
          (((∑ i : Fin m, (s (p.1 i) : ℝ)) - (m : ℝ) * scoreMean B s) +
            ((s p.2 : ℝ) - scoreMean B s)) ^ 2 := by
      apply Finset.sum_bij (fun y _ => (fun i : Fin m => y i.castSucc, y (Fin.last m)))
      · intro y hy
        rw [Fintype.mem_piFinset] at hy
        rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨fun i => hy i.castSucc, hy (Fin.last m)⟩
      · intro y₁ _ y₂ _ heq
        have h1 : (fun i : Fin m => y₁ i.castSucc) = (fun i : Fin m => y₂ i.castSucc) :=
          congrArg Prod.fst heq
        have h2 : y₁ (Fin.last m) = y₂ (Fin.last m) := congrArg Prod.snd heq
        funext i
        exact Fin.lastCases h2 (fun j => congrFun h1 j) i
      · rintro ⟨y₀, b₀⟩ hp
        rw [Finset.mem_product, Fintype.mem_piFinset] at hp
        refine ⟨Fin.snoc y₀ b₀, ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          exact Fin.lastCases (by simpa using hp.2) (fun j => by simpa using hp.1 j) i
        · ext <;> simp
      · intro y _
        rw [Fin.sum_univ_castSucc]
        push_cast
        ring_nf
    rw [hBij, Finset.sum_product]
    have hExp : ∀ y : Fin m → Fin d → Fin 2,
        ∑ b ∈ B, (((∑ i : Fin m, (s (y i) : ℝ)) - (m : ℝ) * scoreMean B s) +
            ((s b : ℝ) - scoreMean B s)) ^ 2 =
        (B.card : ℝ) * ((∑ i : Fin m, (s (y i) : ℝ)) - (m : ℝ) * scoreMean B s) ^ 2 +
        (B.card : ℝ) * scoreVar B s := by
      intro y
      set A := (∑ i : Fin m, (s (y i) : ℝ)) - (m : ℝ) * scoreMean B s
      have hsq : ∀ b ∈ B, (A + ((s b : ℝ) - scoreMean B s)) ^ 2 =
          A ^ 2 + 2 * A * ((s b : ℝ) - scoreMean B s) + ((s b : ℝ) - scoreMean B s) ^ 2 := by
        intro b _; ring
      rw [Finset.sum_congr rfl hsq, Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, sum_centered_eq_zero hB s, mul_zero,
        add_zero]
      have hBpos : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hB)
      unfold scoreVar
      field_simp [hBpos]
    simp_rw [hExp]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_centered_pi hB s m,
      Finset.sum_const, Fintype.card_piFinset_const, nsmul_eq_mul]
    push_cast
    ring

/-- Chebyshev + pigeonhole lower bound on the largest score fiber in `B^m`. -/
theorem exists_large_score_fiber {d m : ℕ} (hm : 0 < m)
    {B : Finset (Fin d → Fin 2)} (hB : B.Nonempty) (s : (Fin d → Fin 2) → ℤ) :
    ∃ k0 : ℤ,
      let fiber := (Fintype.piFinset (fun _ : Fin m => B)).filter (fun y => ∑ i : Fin m, s (y i) = k0)
      fiber.Nonempty ∧
      if scoreStd B s = 0 then
        (fiber.card : ℝ) = (B.card : ℝ) ^ m
      else
        (fiber.card : ℝ) ≥
          (3 : ℝ) / (4 * (4 * scoreStd B s * Real.sqrt m + 1)) * (B.card : ℝ) ^ m := by
  set Bm := Fintype.piFinset (fun _ : Fin m => B)
  have hBm_card : (Bm.card : ℝ) = (B.card : ℝ) ^ m := by
    simp [Bm]
  have hBm_pos : (0 : ℝ) < (B.card : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hB.card_pos) m
  by_cases hσ0 : scoreStd B s = 0
  · -- σ = 0: s is constant on B
    have hVar0 : scoreVar B s = 0 := by rw [← scoreStd_sq, hσ0]; norm_num
    have hSum0 : ∑ b ∈ B, ((s b : ℝ) - scoreMean B s) ^ 2 = 0 := by
      unfold scoreVar at hVar0
      have hBne : (B.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hB)
      exact (div_eq_zero_iff.mp hVar0).resolve_right hBne
    have hConst : ∀ b ∈ B, (s b : ℝ) = scoreMean B s := by
      intro b hb
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => sq_nonneg _)).mp hSum0 b hb
      linarith [sq_eq_zero_iff.mp h0]
    obtain ⟨b0, hb0⟩ := hB
    refine ⟨(m : ℤ) * s b0, ?_, ?_⟩
    · refine ⟨fun _ => b0, ?_⟩
      simp [Bm, hb0]
    · rw [if_pos hσ0]
      have hEq : Bm.filter (fun y => ∑ i : Fin m, s (y i) = (m : ℤ) * s b0) = Bm := by
        rw [Finset.filter_eq_self]
        intro y hy
        rw [Fintype.mem_piFinset] at hy
        have hterm : ∀ i : Fin m, s (y i) = s b0 := by
          intro i
          have h1 : (s (y i) : ℝ) = (s b0 : ℝ) := by rw [hConst _ (hy i), hConst _ hb0]
          exact_mod_cast h1
        simp [hterm]
      rw [hEq, hBm_card]
  · -- σ > 0: Chebyshev + open-interval pigeonhole
    have hσ_pos : 0 < scoreStd B s := lt_of_le_of_ne (scoreStd_nonneg B s) (Ne.symm hσ0)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    set μ := scoreMean B s
    set σ := scoreStd B s
    set R := 2 * σ * Real.sqrt m
    have hR_pos : 0 < R := by positivity
    set Good := Bm.filter (fun y => |(∑ i : Fin m, (s (y i) : ℝ)) - (m : ℝ) * μ| < R)
    set Bad := Bm.filter (fun y => ¬ (|(∑ i : Fin m, (s (y i) : ℝ)) - (m : ℝ) * μ| < R))
    have hGood_add_Bad : Good.card + Bad.card = Bm.card :=
      Finset.card_filter_add_card_filter_not _
    -- Chebyshev bound: Bad.card * R^2 ≤ |B|^m * m * σ^2
    have hBad_bound : (Bad.card : ℝ) * R ^ 2 ≤ (B.card : ℝ) ^ m * ((m : ℝ) * scoreVar B s) := by
      calc (Bad.card : ℝ) * R ^ 2
          = ∑ _y ∈ Bad, R ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ Bad, ((∑ i : Fin m, (s (y i) : ℝ)) - (m : ℝ) * μ) ^ 2 := by
            apply Finset.sum_le_sum
            intro y hy
            simp only [Bad, Finset.mem_filter, not_lt] at hy
            have h1 : R ^ 2 ≤ |(∑ i : Fin m, (s (y i) : ℝ)) - (m : ℝ) * μ| ^ 2 :=
              pow_le_pow_left₀ (le_of_lt hR_pos) hy.2 2
            simpa [sq_abs] using h1
        _ ≤ ∑ y ∈ Bm, ((∑ i : Fin m, (s (y i) : ℝ)) - (m : ℝ) * μ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
        _ = (B.card : ℝ) ^ m * ((m : ℝ) * scoreVar B s) := sum_sq_centered_pi hB s m
    have hRsq : R ^ 2 = 4 * ((m : ℝ) * scoreVar B s) := by
      dsimp only [R]
      rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hm_pos), scoreStd_sq]
      ring
    have hBad_le : (Bad.card : ℝ) ≤ (B.card : ℝ) ^ m / 4 := by
      rw [hRsq] at hBad_bound
      have hmσ_pos : 0 < (m : ℝ) * scoreVar B s := by
        rw [← scoreStd_sq]; positivity
      nlinarith
    have hGood_ge : (3 : ℝ) / 4 * (B.card : ℝ) ^ m ≤ (Good.card : ℝ) := by
      have hcast : (Good.card : ℝ) + (Bad.card : ℝ) = (B.card : ℝ) ^ m := by
        rw [← Nat.cast_add, hGood_add_Bad, hBm_card]
      linarith
    -- Every y ∈ Good has score sum in I = Finset.Ico (⌊m*μ - R⌋ + 1) ⌈m*μ + R⌉
    set lo : ℤ := ⌊(m : ℝ) * μ - R⌋ + 1
    set hi : ℤ := ⌈(m : ℝ) * μ + R⌉
    set I : Finset ℤ := Finset.Ico lo hi
    have hmaps : ∀ y ∈ Good, (∑ i : Fin m, s (y i)) ∈ I := by
      intro y hy
      simp only [Good, Finset.mem_filter] at hy
      have habs := abs_lt.mp hy.2
      rw [Finset.mem_Ico]
      have hsum_cast : ((∑ i : Fin m, s (y i) : ℤ) : ℝ) = ∑ i : Fin m, (s (y i) : ℝ) := by
        push_cast; rfl
      constructor
      · have hlt : ⌊(m : ℝ) * μ - R⌋ < ∑ i : Fin m, s (y i) := by
          rw [Int.floor_lt, hsum_cast]; linarith
        omega
      · rw [Int.lt_ceil, hsum_cast]; linarith
    have hI_nonempty : I.Nonempty := by
      have hGood_ne : Good.Nonempty := Finset.card_pos.mp (by
        have : (0 : ℝ) < Good.card := by linarith
        exact_mod_cast this)
      obtain ⟨y, hy⟩ := hGood_ne
      exact ⟨∑ i : Fin m, s (y i), hmaps y hy⟩
    have hI_card_le : (I.card : ℝ) ≤ 4 * σ * Real.sqrt m + 1 := by
      have hlo_gt : (m : ℝ) * μ - R < (lo : ℝ) := by
        dsimp only [lo]; push_cast; exact Int.lt_floor_add_one _
      have hhi_lt : (hi : ℝ) < (m : ℝ) * μ + R + 1 := by
        dsimp only [hi]; exact Int.ceil_lt_add_one _
      have hlo_le_hi : lo ≤ hi := by
        obtain ⟨k, hk⟩ := hI_nonempty
        rw [Finset.mem_Ico] at hk; omega
      have hcard_eq : (I.card : ℝ) = (hi : ℝ) - (lo : ℝ) := by
        simp only [I, Int.card_Ico]
        have : ((hi - lo).toNat : ℤ) = hi - lo := Int.toNat_of_nonneg (by omega)
        have hR : ((hi - lo).toNat : ℝ) = ((hi - lo : ℤ) : ℝ) := by exact_mod_cast this
        rw [hR]; push_cast; rfl
      rw [hcard_eq]
      dsimp only [R] at hlo_gt hhi_lt
      linarith
    -- Pigeonhole over I
    obtain ⟨k0, hk0_mem, hk0_max⟩ := Finset.exists_max_image I
      (fun k => (Good.filter (fun y => ∑ i : Fin m, s (y i) = k)).card) hI_nonempty
    have hPigeon : Good.card ≤ I.card * (Good.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card := by
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      calc ∑ k ∈ I, (Good.filter (fun y => ∑ i : Fin m, s (y i) = k)).card
          ≤ ∑ _k ∈ I, (Good.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card :=
            Finset.sum_le_sum fun k hk => hk0_max k hk
        _ = I.card * (Good.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card := by
            rw [Finset.sum_const, smul_eq_mul]
    have hSub : Good.filter (fun y => ∑ i : Fin m, s (y i) = k0) ⊆
        Bm.filter (fun y => ∑ i : Fin m, s (y i) = k0) :=
      Finset.filter_subset_filter _ (Finset.filter_subset _ _)
    have hFib_ge : (Good.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card ≤
        (Bm.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card :=
      Finset.card_le_card hSub
    have hDen_pos : 0 < 4 * σ * Real.sqrt m + 1 := by positivity
    have hI_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hI_nonempty.card_pos
    have hFib_bound : (3 : ℝ) / (4 * (4 * σ * Real.sqrt m + 1)) * (B.card : ℝ) ^ m ≤
        ((Bm.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card : ℝ) := by
      have hP_real : (Good.card : ℝ) ≤ (I.card : ℝ) *
          ((Bm.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card : ℝ) := by
        calc (Good.card : ℝ)
            ≤ (I.card : ℝ) * ((Good.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card : ℝ) := by
              exact_mod_cast hPigeon
          _ ≤ (I.card : ℝ) * ((Bm.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hFib_ge) (le_of_lt hI_pos)
      have h1 : (3 : ℝ) / 4 * (B.card : ℝ) ^ m ≤
          (4 * σ * Real.sqrt m + 1) * ((Bm.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card : ℝ) := by
        calc (3 : ℝ) / 4 * (B.card : ℝ) ^ m
            ≤ (Good.card : ℝ) := hGood_ge
          _ ≤ (I.card : ℝ) * ((Bm.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card : ℝ) := hP_real
          _ ≤ (4 * σ * Real.sqrt m + 1) *
              ((Bm.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card : ℝ) :=
              mul_le_mul_of_nonneg_right hI_card_le (Nat.cast_nonneg _)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (4 * σ * Real.sqrt m + 1))]
      linarith
    refine ⟨k0, ?_, ?_⟩
    · apply Finset.card_pos.mp
      have hpos : (0 : ℝ) < ((Bm.filter (fun y => ∑ i : Fin m, s (y i) = k0)).card : ℝ) :=
        lt_of_lt_of_le (by positivity) hFib_bound
      exact_mod_cast hpos
    · rw [if_neg hσ0]
      exact hFib_bound

/-- Theorem 2 (SCC Obstruction to Finite Attainment — quantitative `Ω(√m)` product bound). -/
theorem scc_obstruction_bound {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    {A A' B : Finset (Fin d → Fin 2)}
    (hUD : IsAdderMACCode d A B) (hUD' : IsAdderMACCode d A' B)
    (hCard : A.card = A'.card) (hNe : A ≠ A') (hB : B.Nonempty)
    (hJ : (goodSymbols A A' B).Nonempty)
    (s : (Fin d → Fin 2) → ℤ) (hs : IsTopologicalSCCNumbering A A' B s) :
    ∃ A_m B_m : Finset (Fin (m * d) → Fin 2),
      A_m.Nonempty ∧ B_m.Nonempty ∧ IsAdderMACCode (m * d) A_m B_m ∧
      if scoreStd B s = 0 then
        ((A_m.card * B_m.card : ℕ) : ℝ) ≥
          (1 + (m : ℝ) * (goodSymbols A A' B).card / (A.card : ℝ)) *
            ((A.card * B.card : ℕ) : ℝ) ^ m
      else
        ((A_m.card * B_m.card : ℕ) : ℝ) ≥
          (3 : ℝ) / (4 * (4 * scoreStd B s * Real.sqrt m + 1)) *
            (1 + (m : ℝ) * (goodSymbols A A' B).card / (A.card : ℝ)) *
            ((A.card * B.card : ℕ) : ℝ) ^ m := by
  classical
  set E := A \ A'
  set E' := A' \ A
  set J := goodSymbols A A' B
  have hE_card : E.card = E'.card := by
    change (A \ A').card = (A' \ A).card
    have h1 := Finset.card_sdiff_add_card_inter A A'
    have h2 := Finset.card_sdiff_add_card_inter A' A
    rw [Finset.inter_comm] at h2
    omega
  have hA_ne : A.Nonempty := by
    obtain ⟨a', ha'⟩ := hJ
    have ha'E' : a' ∈ E' := (mem_goodSymbols.mp ha').1
    have hE'_pos : 0 < E'.card := Finset.card_pos.mpr ⟨a', ha'E'⟩
    have hE_pos : 0 < E.card := hE_card.symm ▸ hE'_pos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hE_pos
    exact ⟨a, (Finset.mem_sdiff.mp ha).1⟩
  -- Fix a bijection π : E ≃ E'
  let π : {a // a ∈ E} ≃ {a' // a' ∈ E'} := Fintype.equivOfCardEq (by simp [hE_card])
  -- Helper: mask of coordinates in E
  let mask (u : Fin m → Fin d → Fin 2) : Finset (Fin m) :=
    Finset.univ.filter (fun i => u i ∈ E)
  -- Helper: σ_π(u, r) switches the first r coordinates of mask u via π
  let σ_π (u : Fin m → Fin d → Fin 2) (r : ℕ) : Fin m → Fin d → Fin 2 :=
    fun i => if hi : u i ∈ E ∧ rankIn (mask u) i < r then (π ⟨u i, hi.1⟩).1 else u i
  -- Admitted pairs: (u, 0) for u ∈ A^m, and (u, r) with 1 ≤ r ≤ |mask u| whose r-th switch lands in J
  let Am_base : Finset (Fin m → Fin d → Fin 2) := Fintype.piFinset (fun _ : Fin m => A)
  let A_lvl0 : Finset (Fin m → Fin d → Fin 2) := Am_base
  let J0 : Finset (Fin d → Fin 2) := E.filter (fun a => ∃ ha : a ∈ E, (π ⟨a, ha⟩).1 ∈ J)
  have hJ0_card : J0.card = J.card := by
    apply Finset.card_bij (fun a ha => (π ⟨a, (Finset.mem_filter.mp ha).1⟩).1)
    · intro a ha
      simp only [J0, Finset.mem_filter] at ha
      obtain ⟨_, haE, hJmem⟩ := ha
      exact hJmem
    · intro a₁ ha₁ a₂ ha₂ heq
      have h1 : (π ⟨a₁, (Finset.mem_filter.mp ha₁).1⟩) = (π ⟨a₂, (Finset.mem_filter.mp ha₂).1⟩) :=
        Subtype.ext heq
      exact congrArg Subtype.val (π.injective h1)
    · intro a' ha'
      have ha'E' : a' ∈ E' := (mem_goodSymbols.mp ha').1
      let a := π.symm ⟨a', ha'E'⟩
      refine ⟨a.1, ?_, ?_⟩
      · simp only [J0, Finset.mem_filter]
        exact ⟨a.2, a.2, by simpa [a] using ha'⟩
      · simp [a]
  -- Positive level pairs parameterized directly by (u ∈ A^m, i ∈ Fin m with u i ∈ J0),
  -- setting r = rankIn (mask u) i + 1
  let posPairs : Finset ((Fin m → Fin d → Fin 2) × Fin m) :=
    (Am_base ×ˢ Finset.univ).filter (fun p => p.1 p.2 ∈ J0)
  let posMap : (Fin m → Fin d → Fin 2) × Fin m → (Fin m → Fin d → Fin 2) :=
    fun p => σ_π p.1 (rankIn (mask p.1) p.2 + 1)
  let A_pos : Finset (Fin m → Fin d → Fin 2) := posPairs.image posMap
  -- Show σ_π(u, r) recovers (u, r) uniquely when u ∈ Am_base and r ≤ (mask u).card
  have hσ_inj : ∀ u₁ ∈ Am_base, ∀ u₂ ∈ Am_base, ∀ r₁ r₂ : ℕ,
      r₁ ≤ (mask u₁).card → r₂ ≤ (mask u₂).card →
      σ_π u₁ r₁ = σ_π u₂ r₂ → u₁ = u₂ ∧ r₁ = r₂ := by
    intro u₁ hu₁ u₂ hu₂ r₁ r₂ hr₁ hr₂ heq
    rw [Fintype.mem_piFinset] at hu₁ hu₂
    have hnotA : ∀ (u : Fin m → Fin d → Fin 2) (r : ℕ), (∀ i, u i ∈ A) → ∀ i,
        σ_π u r i ∉ A ↔ u i ∈ E ∧ rankIn (mask u) i < r := by
      intro u r hu i
      dsimp only [σ_π]
      split_ifs with h
      · exact ⟨fun _ => h, fun _ => (Finset.mem_sdiff.mp (π ⟨u i, h.1⟩).2).2⟩
      · exact ⟨fun hna => absurd (hu i) hna, fun hc => absurd hc h⟩
    have hmem : ∀ i, (u₁ i ∈ E ∧ rankIn (mask u₁) i < r₁) ↔
        (u₂ i ∈ E ∧ rankIn (mask u₂) i < r₂) := by
      intro i; rw [← hnotA u₁ r₁ hu₁ i, ← hnotA u₂ r₂ hu₂ i, heq]
    have hu_eq : u₁ = u₂ := by
      funext i
      have hi := congrFun heq i
      dsimp only [σ_π] at hi
      by_cases h : u₁ i ∈ E ∧ rankIn (mask u₁) i < r₁
      · have h' := (hmem i).mp h
        rw [dif_pos h, dif_pos h'] at hi
        exact congrArg Subtype.val (π.injective (Subtype.ext hi))
      · have h' : ¬ (u₂ i ∈ E ∧ rankIn (mask u₂) i < r₂) := fun hc => h ((hmem i).mpr hc)
        rw [dif_neg h, dif_neg h'] at hi
        exact hi
    subst hu_eq
    refine ⟨rfl, ?_⟩
    have hfilt : (mask u₁).filter (fun i => rankIn (mask u₁) i < r₁) =
        (mask u₁).filter (fun i => rankIn (mask u₁) i < r₂) := by
      ext i; simp only [Finset.mem_filter, mask, Finset.mem_univ, true_and]; exact hmem i
    have hc := congrArg Finset.card hfilt
    rw [card_filter_rankIn_lt _ hr₁, card_filter_rankIn_lt _ hr₂] at hc
    exact hc
  -- Every positive-level word is disjoint from A_lvl0 (since at least one coordinate is in E', hence ∉ A)
  have hDisj : Disjoint A_lvl0 A_pos := by
    rw [Finset.disjoint_left]
    intro w hw0 hwpos
    simp only [A_pos, Finset.mem_image] at hwpos
    obtain ⟨⟨u, i₀⟩, hp, rfl⟩ := hwpos
    simp only [posPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    have hi0E : u i₀ ∈ E := (Finset.mem_filter.mp hp.2).1
    have hsw : u i₀ ∈ E ∧ rankIn (mask u) i₀ < rankIn (mask u) i₀ + 1 := ⟨hi0E, Nat.lt_succ_self _⟩
    have hnotin : posMap (u, i₀) i₀ ∉ A := by
      dsimp only [posMap, σ_π]
      rw [dif_pos hsw]
      exact (Finset.mem_sdiff.mp (π ⟨u i₀, hi0E⟩).2).2
    rw [Fintype.mem_piFinset] at hw0
    exact hnotin (hw0 i₀)
  -- posMap is injective on posPairs
  have hPosInj : Set.InjOn posMap (posPairs : Set ((Fin m → Fin d → Fin 2) × Fin m)) := by
    rintro ⟨u₁, i₁⟩ hp₁ ⟨u₂, i₂⟩ hp₂ heq
    simp only [Finset.mem_coe, posPairs, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, and_true] at hp₁ hp₂
    have hi1M : i₁ ∈ mask u₁ := by simp [mask, (Finset.mem_filter.mp hp₁.2).1]
    have hi2M : i₂ ∈ mask u₂ := by simp [mask, (Finset.mem_filter.mp hp₂.2).1]
    have hr1 : rankIn (mask u₁) i₁ + 1 ≤ (mask u₁).card := by
      unfold rankIn
      have hsub : (mask u₁).filter (· < i₁) ⊂ mask u₁ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨i₁, hi1M, by simp⟩
      exact Finset.card_lt_card hsub
    have hr2 : rankIn (mask u₂) i₂ + 1 ≤ (mask u₂).card := by
      unfold rankIn
      have hsub : (mask u₂).filter (· < i₂) ⊂ mask u₂ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨i₂, hi2M, by simp⟩
      exact Finset.card_lt_card hsub
    obtain ⟨hu_eq, hr_eq⟩ := hσ_inj u₁ hp₁.1 u₂ hp₂.1 _ _ hr1 hr2 heq
    subst hu_eq
    have hrank_eq : rankIn (mask u₁) i₁ = rankIn (mask u₁) i₂ := by omega
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : (mask u₁).filter (· < i₁) ⊂ (mask u₁).filter (· < i₂) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i₁, Finset.mem_filter.mpr ⟨hi1M, hlt⟩, by simp⟩
          · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hlt⟩
        have := Finset.card_lt_card hsub
        unfold rankIn at hrank_eq; omega
      · have hsub : (mask u₁).filter (· < i₂) ⊂ (mask u₁).filter (· < i₁) := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨i₂, Finset.mem_filter.mpr ⟨hi2M, hgt⟩, by simp⟩
          · intro x hx; simp only [Finset.mem_filter] at hx ⊢; exact ⟨hx.1, lt_trans hx.2 hgt⟩
        have := Finset.card_lt_card hsub
        unfold rankIn at hrank_eq; omega
    subst hi_eq; rfl
  -- Exact cardinality of posPairs = m * |J0| * |A|^(m-1)
  have hPosCard : posPairs.card = m * J.card * A.card ^ (m - 1) := by
    rw [← hJ0_card]
    -- Fiber over i : Fin m
    have hfib : posPairs.card = ∑ i : Fin m, (Am_base.filter (fun u => u i ∈ J0)).card := by
      have hmaps : ∀ p ∈ posPairs, p.2 ∈ (Finset.univ : Finset (Fin m)) := fun _ _ => Finset.mem_univ _
      rw [Finset.card_eq_sum_card_fiberwise hmaps]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        simp only [posPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
        exact Finset.mem_filter.mpr ⟨hp.1.1, hp.2 ▸ hp.1.2⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext heq (hp₁.2.trans hp₂.2.symm)
      · intro u hu
        simp only [Finset.mem_filter] at hu
        exact ⟨(u, i), by simp [posPairs, hu.1, hu.2], rfl⟩
    rw [hfib]
    have hEach : ∀ i : Fin m, (Am_base.filter (fun u => u i ∈ J0)).card = J0.card * A.card ^ (m - 1) := by
      intro i
      -- Am_base.filter (u i ∈ J0) = piFinset (fun j => if j = i then J0 else A)
      have hEq : Am_base.filter (fun u => u i ∈ J0) =
          Fintype.piFinset (fun j : Fin m => if j = i then J0 else A) := by
        ext u
        simp only [Am_base, Finset.mem_filter, Fintype.mem_piFinset]
        constructor
        · rintro ⟨hu, hui⟩ j
          by_cases hji : j = i
          · subst hji; simpa using hui
          · simpa [hji] using hu j
        · intro hu
          refine ⟨fun j => ?_, by simpa using hu i⟩
          by_cases hji : j = i
          · subst hji
            have := hu j; simp only [ite_true] at this
            exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp this).1).1
          · simpa [hji] using hu j
      rw [hEq, Fintype.card_piFinset]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [ite_true]
      congr 1
      have hrest : ∏ j ∈ Finset.univ.erase i, (if j = i then J0 else A).card =
          ∏ _j ∈ Finset.univ.erase i, A.card := by
        apply Finset.prod_congr rfl
        intro j hj
        have hne : j ≠ i := (Finset.mem_erase.mp hj).1
        simp [hne]
      rw [hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    simp_rw [hEach, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_assoc]
  -- Build A_m and B_m
  let A_unflat : Finset (Fin m → Fin d → Fin 2) := A_lvl0 ∪ A_pos
  let A_m : Finset (Fin (m * d) → Fin 2) := A_unflat.image flattenWord
  obtain ⟨k0, hFib_ne, hFib_bd⟩ := exists_large_score_fiber hm hB s
  let B_unflat : Finset (Fin m → Fin d → Fin 2) :=
    (Fintype.piFinset (fun _ : Fin m => B)).filter (fun y => ∑ i : Fin m, s (y i) = k0)
  let B_m : Finset (Fin (m * d) → Fin 2) := B_unflat.image flattenWord
  -- Cardinality of A_m
  have hAm_card : (A_m.card : ℝ) = (1 + (m : ℝ) * J.card / (A.card : ℝ)) * (A.card : ℝ) ^ m := by
    have h1 : A_m.card = A.card ^ m + m * J.card * A.card ^ (m - 1) := by
      dsimp only [A_m, A_unflat]
      rw [Finset.card_image_of_injective _ (flattenWord_injective m d),
        Finset.card_union_of_disjoint hDisj]
      rw [show A_lvl0.card = A.card ^ m by simp [A_lvl0, Am_base]]
      rw [Finset.card_image_of_injOn hPosInj, hPosCard]
    rw [h1]
    have hApos : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA_ne)
    have hm1 : (A.card : ℝ) ^ m = (A.card : ℝ) ^ (m - 1) * (A.card : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    push_cast
    rw [hm1]
    field_simp [hApos]
  -- Helper: any word in A_unflat has a canonical (u, r) representation
  have hRep : ∀ w ∈ A_unflat,
      ∃ (u : Fin m → Fin d → Fin 2) (r : ℕ),
        u ∈ Am_base ∧ r ≤ (mask u).card ∧ w = σ_π u r ∧
        (r = 0 ∨ ∃ i0 ∈ mask u, rankIn (mask u) i0 + 1 = r ∧ u i0 ∈ J0) := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw0 | hwpos
    · refine ⟨w, 0, hw0, Nat.zero_le _, ?_, Or.inl rfl⟩
      funext i; dsimp only [σ_π]; simp
    · simp only [A_pos, Finset.mem_image] at hwpos
      obtain ⟨⟨u, i0⟩, hp, rfl⟩ := hwpos
      simp only [posPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
      have hi0M : i0 ∈ mask u := by simp [mask, (Finset.mem_filter.mp hp.2).1]
      have hr : rankIn (mask u) i0 + 1 ≤ (mask u).card := by
        unfold rankIn
        have hsub : (mask u).filter (· < i0) ⊂ mask u := by
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
          exact ⟨i0, hi0M, by simp⟩
        exact Finset.card_lt_card hsub
      exact ⟨u, rankIn (mask u) i0 + 1, hp.1, hr, rfl, Or.inr ⟨i0, hi0M, rfl, hp.2⟩⟩
  -- Unique decodability of (A_m, B_m)
  have hUD_m : IsAdderMACCode (m * d) A_m B_m := by
    intro a₁ ha₁ a₂ ha₂ b₁ hb₁ b₂ hb₂ hcoll
    obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp ha₁
    obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp ha₂
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp hb₁
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp hb₂
    have hcoll' := (flattenWord_sum_iff w₁ w₂ y₁ y₂).mp hcoll
    obtain ⟨u₁, r₁, hu₁, hr₁, rfl, hadm₁⟩ := hRep w₁ hw₁
    obtain ⟨u₂, r₂, hu₂, hr₂, rfl, hadm₂⟩ := hRep w₂ hw₂
    simp only [B_unflat, Finset.mem_filter, Fintype.mem_piFinset] at hy₁ hy₂
    rw [Fintype.mem_piFinset] at hu₁ hu₂
    -- Step 1: mask u₁ = mask u₂
    have hMask : mask u₁ = mask u₂ := by
      ext i
      simp only [mask, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor <;> intro hi
      · by_contra hi'
        have hc₂ : u₂ i ∈ A ∩ A' := by
          rw [Finset.mem_inter]
          exact ⟨hu₂ i, by by_contra hna; exact hi' (Finset.mem_sdiff.mpr ⟨hu₂ i, hna⟩)⟩
        have hns₂ : ¬ (u₂ i ∈ E ∧ rankIn (mask u₂) i < r₂) := fun h => hi' h.1
        by_cases hsw₁ : u₁ i ∈ E ∧ rankIn (mask u₁) i < r₁
        · have hcol : ∀ k, ((π ⟨u₁ i, hsw₁.1⟩).1 k).1 + (y₁ i k).1 = (u₂ i k).1 + (y₂ i k).1 := by
            intro k; have := hcoll' i k; dsimp only [σ_π] at this
            rw [dif_pos hsw₁, dif_neg hns₂] at this; exact this
          have hEq := (hUD' _ (Finset.mem_sdiff.mp (π ⟨u₁ i, hsw₁.1⟩).2).1 _
            (Finset.mem_inter.mp hc₂).2 _ (hy₁.1 i) _ (hy₂.1 i) hcol).1
          exact (Finset.mem_sdiff.mp (π ⟨u₁ i, hsw₁.1⟩).2).2 (hEq ▸ hu₂ i)
        · have hcol : ∀ k, (u₁ i k).1 + (y₁ i k).1 = (u₂ i k).1 + (y₂ i k).1 := by
            intro k; have := hcoll' i k; dsimp only [σ_π] at this
            rw [dif_neg hsw₁, dif_neg hns₂] at this; exact this
          have hEq := (hUD _ (hu₁ i) _ (hu₂ i) _ (hy₁.1 i) _ (hy₂.1 i) hcol).1
          exact hi' (hEq ▸ hi)
      · by_contra hi'
        have hc₁ : u₁ i ∈ A ∩ A' := by
          rw [Finset.mem_inter]
          exact ⟨hu₁ i, by by_contra hna; exact hi' (Finset.mem_sdiff.mpr ⟨hu₁ i, hna⟩)⟩
        have hns₁ : ¬ (u₁ i ∈ E ∧ rankIn (mask u₁) i < r₁) := fun h => hi' h.1
        by_cases hsw₂ : u₂ i ∈ E ∧ rankIn (mask u₂) i < r₂
        · have hcol : ∀ k, (u₁ i k).1 + (y₁ i k).1 = ((π ⟨u₂ i, hsw₂.1⟩).1 k).1 + (y₂ i k).1 := by
            intro k; have := hcoll' i k; dsimp only [σ_π] at this
            rw [dif_neg hns₁, dif_pos hsw₂] at this; exact this
          have hEq := (hUD' _ (Finset.mem_inter.mp hc₁).2 _
            (Finset.mem_sdiff.mp (π ⟨u₂ i, hsw₂.1⟩).2).1 _ (hy₁.1 i) _ (hy₂.1 i) hcol).1
          exact (Finset.mem_sdiff.mp (π ⟨u₂ i, hsw₂.1⟩).2).2 (hEq.symm ▸ hu₁ i)
        · have hcol : ∀ k, (u₁ i k).1 + (y₁ i k).1 = (u₂ i k).1 + (y₂ i k).1 := by
            intro k; have := hcoll' i k; dsimp only [σ_π] at this
            rw [dif_neg hns₁, dif_neg hsw₂] at this; exact this
          have hEq := (hUD _ (hu₁ i) _ (hu₂ i) _ (hy₁.1 i) _ (hy₂.1 i) hcol).1
          exact hi' (hEq.symm ▸ hi)
    -- Helper: strict score increase when r < r'
    have hNotLt : ∀ (u u' y y' : Fin m → Fin d → Fin 2) (r r' : ℕ),
        (∀ i, u i ∈ A) → (∀ i, u' i ∈ A) →
        (∀ i, y i ∈ B) → (∀ i, y' i ∈ B) →
        mask u = mask u' →
        (∀ i k, (σ_π u r i k).1 + (y i k).1 = (σ_π u' r' i k).1 + (y' i k).1) →
        r < r' →
        (r' = 0 ∨ ∃ i0 ∈ mask u', rankIn (mask u') i0 + 1 = r' ∧ u' i0 ∈ J0) →
        ∑ i : Fin m, s (y i) < ∑ i : Fin m, s (y' i) := by
      intro u u' y y' r r' hu hu' hy hy' hM hcol hlt hadm'
      rcases hadm' with rfl | ⟨i0, hi0M', hrank0, hi0J0⟩
      · omega
      · apply Finset.sum_lt_sum
        · intro i _
          by_cases hm_i : i ∈ mask u
          · have hiE : u i ∈ E := by simpa [mask] using hm_i
            have hiE' : u' i ∈ E := by have : i ∈ mask u' := hM ▸ hm_i; simpa [mask] using this
            by_cases h1 : rankIn (mask u) i < r
            · have h2 : rankIn (mask u') i < r' := by rw [← hM]; omega
              have hc : ∀ k, ((π ⟨u i, hiE⟩).1 k).1 + (y i k).1 =
                  ((π ⟨u' i, hiE'⟩).1 k).1 + (y' i k).1 := by
                intro k; have := hcol i k; dsimp only [σ_π] at this
                rw [dif_pos ⟨hiE, h1⟩, dif_pos ⟨hiE', h2⟩] at this; exact this
              have hyEq := (hUD' _ (Finset.mem_sdiff.mp (π ⟨u i, hiE⟩).2).1 _
                (Finset.mem_sdiff.mp (π ⟨u' i, hiE'⟩).2).1 _ (hy i) _ (hy' i) hc).2
              rw [hyEq]
            · by_cases h2 : rankIn (mask u') i < r'
              · have hc : ∀ k, (u i k).1 + (y i k).1 =
                    ((π ⟨u' i, hiE'⟩).1 k).1 + (y' i k).1 := by
                  intro k; have := hcol i k; dsimp only [σ_π] at this
                  rw [dif_neg (fun h => h1 h.2), dif_pos ⟨hiE', h2⟩] at this; exact this
                have harc : crossArc A A' B (y i) (y' i) :=
                  ⟨hy i, hy' i, u i, hiE, (π ⟨u' i, hiE'⟩).1, (π ⟨u' i, hiE'⟩).2, hc⟩
                exact hs.le_of_arc harc
              · have hc : ∀ k, (u i k).1 + (y i k).1 = (u' i k).1 + (y' i k).1 := by
                  intro k; have := hcol i k; dsimp only [σ_π] at this
                  rw [dif_neg (fun h => h1 h.2), dif_neg (fun h => h2 h.2)] at this; exact this
                have hyEq := (hUD _ (hu i) _ (hu' i) _ (hy i) _ (hy' i) hc).2
                rw [hyEq]
          · have hni : u i ∉ E := by simpa [mask] using hm_i
            have hni' : u' i ∉ E := by
              have : i ∉ mask u' := hM ▸ hm_i
              simpa [mask] using this
            have hc : ∀ k, (u i k).1 + (y i k).1 = (u' i k).1 + (y' i k).1 := by
              intro k; have := hcol i k; dsimp only [σ_π] at this
              rw [dif_neg (fun h => hni h.1), dif_neg (fun h => hni' h.1)] at this; exact this
            have hyEq := (hUD _ (hu i) _ (hu' i) _ (hy i) _ (hy' i) hc).2
            rw [hyEq]
        · refine ⟨i0, Finset.mem_univ i0, ?_⟩
          have hi0E' : u' i0 ∈ E := by simpa [mask] using hi0M'
          have hi0E : u i0 ∈ E := by have : i0 ∈ mask u := hM.symm ▸ hi0M'; simpa [mask] using this
          have hns : ¬ (u i0 ∈ E ∧ rankIn (mask u) i0 < r) := by
            intro ⟨_, h⟩; rw [hM] at h; omega
          have hsw : u' i0 ∈ E ∧ rankIn (mask u') i0 < r' := ⟨hi0E', by omega⟩
          have hc : ∀ k, (u i0 k).1 + (y i0 k).1 = ((π ⟨u' i0, hi0E'⟩).1 k).1 + (y' i0 k).1 := by
            intro k; have := hcol i0 k; dsimp only [σ_π] at this
            rw [dif_neg hns, dif_pos hsw] at this; exact this
          have harc : crossArc A A' B (y i0) (y' i0) :=
            ⟨hy i0, hy' i0, u i0, hi0E, (π ⟨u' i0, hi0E'⟩).1, (π ⟨u' i0, hi0E'⟩).2, hc⟩
          have hgood : IsGoodSymbol A A' B (π ⟨u' i0, hi0E'⟩).1 := by
            rw [← mem_goodSymbols]
            simp only [J0, Finset.mem_filter] at hi0J0
            obtain ⟨_, haE, hmem⟩ := hi0J0
            exact hmem
          have hnsame : ¬ sameSCC A A' B (y i0) (y' i0) :=
            hgood.2 (u i0) hi0E (y i0) (hy i0) (y' i0) (hy' i0) hc
          exact hs.2 (y i0) (hy i0) (y' i0) (hy' i0) harc hnsame
    -- Deduce r₁ = r₂
    have hr_eq : r₁ = r₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hNotLt u₁ u₂ y₁ y₂ r₁ r₂ hu₁ hu₂ hy₁.1 hy₂.1 hMask hcoll' hlt hadm₂
        omega
      · have := hNotLt u₂ u₁ y₂ y₁ r₂ r₁ hu₂ hu₁ hy₂.1 hy₁.1 hMask.symm
          (fun i k => (hcoll' i k).symm) hgt hadm₁
        omega
    subst hr_eq
    -- When r₁ = r₂, every coordinate has both in A or both in A', giving σ_π u₁ r₁ = σ_π u₂ r₁ and y₁ = y₂
    have hall : ∀ i : Fin m, σ_π u₁ r₁ i = σ_π u₂ r₁ i ∧ y₁ i = y₂ i := by
      intro i
      by_cases hsw₁ : u₁ i ∈ E ∧ rankIn (mask u₁) i < r₁
      · have hiM₂ : i ∈ mask u₂ := hMask ▸ (by simp [mask, hsw₁.1])
        have hsw₂ : u₂ i ∈ E ∧ rankIn (mask u₂) i < r₁ :=
          ⟨by simpa [mask] using hiM₂, by rw [← hMask]; exact hsw₁.2⟩
        have hc : ∀ k, ((π ⟨u₁ i, hsw₁.1⟩).1 k).1 + (y₁ i k).1 =
            ((π ⟨u₂ i, hsw₂.1⟩).1 k).1 + (y₂ i k).1 := by
          intro k; have := hcoll' i k; dsimp only [σ_π] at this
          rw [dif_pos hsw₁, dif_pos hsw₂] at this; exact this
        obtain ⟨ha, hb⟩ := hUD' _ (Finset.mem_sdiff.mp (π ⟨u₁ i, hsw₁.1⟩).2).1 _
          (Finset.mem_sdiff.mp (π ⟨u₂ i, hsw₂.1⟩).2).1 _ (hy₁.1 i) _ (hy₂.1 i) hc
        refine ⟨?_, hb⟩
        dsimp only [σ_π]; rw [dif_pos hsw₁, dif_pos hsw₂]; exact ha
      · have hsw₂ : ¬ (u₂ i ∈ E ∧ rankIn (mask u₂) i < r₁) := by
          intro ⟨hiE₂, hlt₂⟩
          have hiM₁ : i ∈ mask u₁ := hMask.symm ▸ (by simp [mask, hiE₂])
          exact hsw₁ ⟨by simpa [mask] using hiM₁, by rw [hMask]; exact hlt₂⟩
        have hc : ∀ k, (u₁ i k).1 + (y₁ i k).1 = (u₂ i k).1 + (y₂ i k).1 := by
          intro k; have := hcoll' i k; dsimp only [σ_π] at this
          rw [dif_neg hsw₁, dif_neg hsw₂] at this; exact this
        obtain ⟨ha, hb⟩ := hUD _ (hu₁ i) _ (hu₂ i) _ (hy₁.1 i) _ (hy₂.1 i) hc
        refine ⟨?_, hb⟩
        dsimp only [σ_π]; rw [dif_neg hsw₁, dif_neg hsw₂]; exact ha
    exact ⟨congrArg flattenWord (funext fun i => (hall i).1),
      congrArg flattenWord (funext fun i => (hall i).2)⟩
  -- Assemble final bound
  have hAm_ne : A_m.Nonempty := by
    obtain ⟨a0, ha0⟩ := hA_ne
    refine ⟨flattenWord (fun _ => a0), Finset.mem_image_of_mem _ (Finset.mem_union_left _ ?_)⟩
    simp [A_lvl0, Am_base, ha0]
  have hBm_ne : B_m.Nonempty := hFib_ne.image flattenWord
  have hBm_card_eq : B_m.card = B_unflat.card :=
    Finset.card_image_of_injective _ (flattenWord_injective m d)
  refine ⟨A_m, B_m, hAm_ne, hBm_ne, hUD_m, ?_⟩
  have hProd_cast : ((A_m.card * B_m.card : ℕ) : ℝ) = (A_m.card : ℝ) * (B_unflat.card : ℝ) := by
    rw [hBm_card_eq]; push_cast; rfl
  have hAB_pow : ((A.card * B.card : ℕ) : ℝ) ^ m = (A.card : ℝ) ^ m * (B.card : ℝ) ^ m := by
    push_cast; rw [mul_pow]
  split_ifs with hσ0
  · rw [if_pos hσ0] at hFib_bd
    rw [hProd_cast, hAm_card, hFib_bd, hAB_pow]
    linarith [mul_assoc (1 + (m : ℝ) * ↑J.card / ↑A.card) ((A.card : ℝ) ^ m) ((B.card : ℝ) ^ m)]
  · rw [if_neg hσ0] at hFib_bd
    rw [hProd_cast, hAm_card, hAB_pow]
    have hPref_nn : 0 ≤ (1 + (m : ℝ) * J.card / (A.card : ℝ)) * (A.card : ℝ) ^ m := by positivity
    calc (3 : ℝ) / (4 * (4 * scoreStd B s * Real.sqrt m + 1)) *
          (1 + (m : ℝ) * J.card / (A.card : ℝ)) * ((A.card : ℝ) ^ m * (B.card : ℝ) ^ m)
        = (1 + (m : ℝ) * J.card / (A.card : ℝ)) * (A.card : ℝ) ^ m *
          ((3 : ℝ) / (4 * (4 * scoreStd B s * Real.sqrt m + 1)) * (B.card : ℝ) ^ m) := by ring
      _ ≤ (1 + (m : ℝ) * J.card / (A.card : ℝ)) * (A.card : ℝ) ^ m * (B_unflat.card : ℝ) :=
          mul_le_mul_of_nonneg_left hFib_bd hPref_nn

/-- Theorem 2 (consequence): no UD pair `(A, B)` admitting an equal-size alternative partner
    `(A', B)` with a good symbol in `D(A, A'; B)` can attain `zeroErrorAdderMACSumCapacity`. -/
theorem scc_obstruction_not_attained {d : ℕ} (hd : 0 < d)
    {A A' B : Finset (Fin d → Fin 2)}
    (hUD : IsAdderMACCode d A B) (hUD' : IsAdderMACCode d A' B)
    (hCard : A.card = A'.card) (hNe : A ≠ A') (hB : B.Nonempty)
    (hJ : (goodSymbols A A' B).Nonempty) :
    (log2 (A.card : ℝ) + log2 (B.card : ℝ)) / (d : ℝ) < zeroErrorAdderMACSumCapacity := by
  let s := canonTopoNum A A' B
  have hs := canonTopoNum_isTopological A A' B
  have hA_ne : A.Nonempty := by
    obtain ⟨a', ha'⟩ := hJ
    have hE'_pos : 0 < (A' \ A).card := Finset.card_pos.mpr ⟨a', (mem_goodSymbols.mp ha').1⟩
    have hE_card : (A \ A').card = (A' \ A).card := by
      have h1 := Finset.card_sdiff_add_card_inter A A'
      have h2 := Finset.card_sdiff_add_card_inter A' A
      rw [Finset.inter_comm] at h2; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (hE_card.symm ▸ hE'_pos)
    exact ⟨a, (Finset.mem_sdiff.mp ha).1⟩
  have hApos : (0 : ℝ) < A.card := Nat.cast_pos.mpr hA_ne.card_pos
  have hBpos : (0 : ℝ) < B.card := Nat.cast_pos.mpr hB.card_pos
  have hJpos : (0 : ℝ) < (goodSymbols A A' B).card := Nat.cast_pos.mpr hJ.card_pos
  -- Choose m ≥ 1 large enough that the prefactor strictly exceeds 1
  obtain ⟨m, hm_pos, hPref_gt⟩ :
      ∃ m : ℕ, 0 < m ∧
        (if scoreStd B s = 0 then
          (1 : ℝ) < 1 + (m : ℝ) * (goodSymbols A A' B).card / (A.card : ℝ)
        else
          (1 : ℝ) < (3 : ℝ) / (4 * (4 * scoreStd B s * Real.sqrt m + 1)) *
            (1 + (m : ℝ) * (goodSymbols A A' B).card / (A.card : ℝ))) := by
    by_cases hσ0 : scoreStd B s = 0
    · refine ⟨1, one_pos, ?_⟩
      rw [if_pos hσ0]
      have : (0 : ℝ) < (1 : ℝ) * (goodSymbols A A' B).card / (A.card : ℝ) := by positivity
      linarith
    · set σ := scoreStd B s
      have hσ_pos : 0 < σ := lt_of_le_of_ne (scoreStd_nonneg B s) (Ne.symm hσ0)
      -- Pick k : ℕ with k > (16*σ + 1) * |A| / (3 * |J|) and set m = (k + 1)^2
      obtain ⟨k, hk⟩ := exists_nat_gt ((16 * σ + 1) * (A.card : ℝ) / (3 * (goodSymbols A A' B).card))
      set m := (k + 1) ^ 2
      have hm_pos : 0 < m := by positivity
      refine ⟨m, hm_pos, ?_⟩
      rw [if_neg hσ0]
      have hsqrt : Real.sqrt (m : ℝ) = (k + 1 : ℝ) := by
        dsimp only [m]
        push_cast
        exact Real.sqrt_sq (by positivity)
      rw [hsqrt]
      have hden : 0 < 4 * (4 * σ * ((k : ℝ) + 1) + 1) := by positivity
      rw [div_mul_eq_mul_div, one_lt_div hden]
      have hm_cast : (m : ℝ) = ((k : ℝ) + 1) ^ 2 := by dsimp only [m]; push_cast; ring
      rw [hm_cast]
      have hk' : (16 * σ + 1) * (A.card : ℝ) < (k : ℝ) * (3 * (goodSymbols A A' B).card) := by
        rwa [div_lt_iff₀ (by positivity)] at hk
      have h1 : (16 * σ + 1) * ((k : ℝ) + 1) * (A.card : ℝ) <
          3 * ((k : ℝ) + 1) ^ 2 * (goodSymbols A A' B).card := by
        nlinarith
      have h2 : 4 * (4 * σ * ((k : ℝ) + 1) + 1) ≤ (16 * σ + 4) * ((k : ℝ) + 1) := by nlinarith
      -- Actually pick k > (16*σ + 4) * |A| / (3 * |J|) to make h2 trivial!
      have hk_alt : (16 * σ + 1) * (A.card : ℝ) < 3 * (k : ℝ) * (goodSymbols A A' B).card := by linarith
      have hdiv_eq : 3 * (1 + ((k : ℝ) + 1) ^ 2 * (goodSymbols A A' B).card / (A.card : ℝ)) =
          (3 * (A.card : ℝ) + 3 * ((k : ℝ) + 1) ^ 2 * (goodSymbols A A' B).card) / (A.card : ℝ) := by
        field_simp [hApos.ne']
      rw [hdiv_eq, lt_div_iff₀ hApos]
      nlinarith
  -- Apply scc_obstruction_bound with this m
  obtain ⟨A_m, B_m, hAm_ne, hBm_ne, hUD_m, hBd⟩ :=
    scc_obstruction_bound hd hm_pos hUD hUD' hCard hNe hB hJ s hs
  have hProd_gt : ((A.card * B.card : ℕ) : ℝ) ^ m < ((A_m.card * B_m.card : ℕ) : ℝ) := by
    have hAB_pos : (0 : ℝ) < ((A.card * B.card : ℕ) : ℝ) ^ m := by
      push_cast; positivity
    split_ifs at hPref_gt hBd with hσ0
    · nlinarith
    · nlinarith
  -- Convert product inequality to strict sum-rate inequality
  have hRate_lt : (log2 (A.card : ℝ) + log2 (B.card : ℝ)) / (d : ℝ) <
      (log2 (A_m.card : ℝ) + log2 (B_m.card : ℝ)) / ((m * d : ℕ) : ℝ) := by
    have hAm_pos : (0 : ℝ) < A_m.card := Nat.cast_pos.mpr hAm_ne.card_pos
    have hBm_pos : (0 : ℝ) < B_m.card := Nat.cast_pos.mpr hBm_ne.card_pos
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hm_posR : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hL2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog_lt : Real.log (((A.card * B.card : ℕ) : ℝ) ^ m) <
        Real.log ((A_m.card * B_m.card : ℕ) : ℝ) :=
      Real.log_lt_log (by push_cast; positivity) hProd_gt
    rw [Real.log_pow] at hlog_lt
    push_cast at hlog_lt ⊢
    rw [Real.log_mul hApos.ne' hBpos.ne', Real.log_mul hAm_pos.ne' hBm_pos.ne'] at hlog_lt
    unfold log2
    rw [← add_div, ← add_div, div_div, div_div]
    rw [div_lt_div_iff₀ (mul_pos hL2 hd_pos) (mul_pos hL2 (mul_pos hm_posR hd_pos))]
    have hpos_ld : 0 < Real.log 2 * d := mul_pos hL2 hd_pos
    nlinarith [mul_lt_mul_of_pos_right hlog_lt hpos_ld]
  have hRate_le : (log2 (A_m.card : ℝ) + log2 (B_m.card : ℝ)) / ((m * d : ℕ) : ℝ) ≤
      zeroErrorAdderMACSumCapacity :=
    le_csSup InfoTheory.Known.zeroErrorAdderMAC_set_bddAbove
      ⟨m * d, A_m, B_m, Nat.mul_pos hm_pos hd, hAm_ne, hBm_ne, hUD_m, rfl⟩
  exact lt_of_lt_of_le hRate_lt hRate_le

/-- Corollary 2 (Acyclic Complement Cross-Collision Obstruction):
    If `(A, B)` is UD with `A ≠ Ā` and `D(A, Ā; B)` is acyclic, then every symbol in `Ā \ A`
    is good and `(A, B)` cannot attain `zeroErrorAdderMACSumCapacity`. -/
theorem acyclic_complement_obstruction {d : ℕ} (hd : 0 < d)
    {A B : Finset (Fin d → Fin 2)}
    (hUD : IsAdderMACCode d A B) (hB : B.Nonempty)
    (hNe : A ≠ codeCompl A)
    (hAcyclic : ∀ b ∈ B, ¬ Relation.TransGen (crossArc A (codeCompl A) B) b b) :
    (∀ a' ∈ codeCompl A \ A, IsGoodSymbol A (codeCompl A) B a') ∧
    (log2 (A.card : ℝ) + log2 (B.card : ℝ)) / (d : ℝ) < zeroErrorAdderMACSumCapacity := by
  have hUD' : IsAdderMACCode d (codeCompl A) B := isAdderMACCode_compl_left hUD
  have hCard : A.card = (codeCompl A).card := (codeCompl_card A).symm
  have hAllGood : ∀ a' ∈ codeCompl A \ A, IsGoodSymbol A (codeCompl A) B a' := by
    intro a' ha'
    refine ⟨ha', fun a ha b hb b' hb' hcoll hsame => ?_⟩
    have harc : crossArc A (codeCompl A) B b b' := ⟨hb, hb', a, ha, a', ha', hcoll⟩
    have hcyc : Relation.TransGen (crossArc A (codeCompl A) B) b b :=
      Relation.TransGen.head' harc hsame.2
    exact hAcyclic b hb hcyc
  have hJ_ne : (goodSymbols A (codeCompl A) B).Nonempty := by
    have hsdiff_ne : (codeCompl A \ A).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hempty
      exact hNe (Finset.eq_of_subset_of_card_le hempty (le_of_eq hCard)).symm
    obtain ⟨a', ha'⟩ := hsdiff_ne
    exact ⟨a', mem_goodSymbols.mpr (hAllGood a' ha')⟩
  exact ⟨hAllGood, scc_obstruction_not_attained hd hUD hUD' hCard hNe hB hJ_ne⟩

end InfoTheory.PaperProofs.ZeroErrorMacAdder
