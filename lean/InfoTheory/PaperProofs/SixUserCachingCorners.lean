import InfoTheory.PaperProofs.CachingSixCorners

/-! # Exact Rates for Six-User Coded Caching at One-Third Library Memory

Guarded entry module exposing all numbered statements of
`paper/six-user-caching-corners/main.tex` in exact correspondence with the
manuscript's equations and definitions:

- **Theorem 1** (`theorem1_eq1_six`, `theorem1_eq2_eight`, `theorem1_eq3_nine`):
  Cleared-denominator supporting lines (1)–(3) for arbitrary deterministic
  (possibly coded) cache placement and delivery with $K = 6$ users and
  $N \in \{6, 8, 9\}$ files, together with the normalized Table 2 forms
  (`theorem1_normalized_six`, `theorem1_normalized_eight`, `theorem1_normalized_nine`).
- **Corollary 1** (`corollary1`, `corollary1_six`, `corollary1_eight`, `corollary1_nine`):
  Exact optimal peak broadcast rate $R_N^*(N/3) = 4/3$ for $N \in \{6, 8, 9\}$,
  matching the Maddah-Ali–Niesen $t = 2$ construction (`man_achievable`).
-/

namespace InfoTheory.PaperProofs.SixUserCachingCorners

open InfoTheory.Problems.CodedCachingExactTradeoff
open InfoTheory.PaperProofs.CachingSixAchievable
open InfoTheory.PaperProofs.CachingSixConverse
open InfoTheory.PaperProofs.CachingSixCorners

/-- Theorem 1, eq. (1): for $N = 6$ files and $K = 6$ users, every achievable
    pair $(M, R)$ satisfies $12R + 9M \ge 34$. -/
theorem theorem1_eq1_six {M R : ℝ} (h : IsCodedCachingAchievable 6 6 M R) :
    34 ≤ 12 * R + 9 * M := by
  linarith only [converse_six h]

/-- Theorem 1, eq. (2): for $N = 8$ files and $K = 6$ users, every achievable
    pair $(M, R)$ satisfies $9045R + 6483M \ge 29348$. -/
theorem theorem1_eq2_eight {M R : ℝ} (h : IsCodedCachingAchievable 8 6 M R) :
    29348 ≤ 9045 * R + 6483 * M := by
  linarith only [converse_eight h]

/-- Theorem 1, eq. (3): for $N = 9$ files and $K = 6$ users, every achievable
    pair $(M, R)$ satisfies $24906R + 13353M \ge 73267$. -/
theorem theorem1_eq3_nine {M R : ℝ} (h : IsCodedCachingAchievable 9 6 M R) :
    73267 ≤ 24906 * R + 13353 * M := by
  linarith only [converse_nine h]

/-- Table 2 normalized form of Theorem 1 for $N = 6$: $R + (3/4) M \ge 17/6$. -/
theorem theorem1_normalized_six {M R : ℝ} (h : IsCodedCachingAchievable 6 6 M R) :
    17 / 6 ≤ R + (3 / 4) * M :=
  converse_six h

/-- Table 2 normalized form of Theorem 1 for $N = 8$: $R + (2161/3015) M \ge 29348/9045$. -/
theorem theorem1_normalized_eight {M R : ℝ} (h : IsCodedCachingAchievable 8 6 M R) :
    29348 / 9045 ≤ R + (2161 / 3015) * M :=
  converse_eight h

/-- Table 2 normalized form of Theorem 1 for $N = 9$: $R + (4451/8302) M \ge 73267/24906$. -/
theorem theorem1_normalized_nine {M R : ℝ} (h : IsCodedCachingAchievable 9 6 M R) :
    73267 / 24906 ≤ R + (4451 / 8302) * M :=
  converse_nine h

/-- Maddah-Ali–Niesen $t = 2$ achievability for $K = 6$ users and any $N$ files. -/
theorem man_achievable_t2 (N : ℕ) :
    IsCodedCachingAchievable N 6 ((N : ℝ) / 3) (4 / 3) :=
  man_achievable N

/-- Corollary 1 ($N = 6$): $R_6^*(2) = 4/3$. -/
theorem corollary1_six : codedCachingOptimalRate 6 6 2 = 4 / 3 :=
  six_files

/-- Corollary 1 ($N = 8$): $R_8^*(8/3) = 4/3$. -/
theorem corollary1_eight : codedCachingOptimalRate 8 6 (8 / 3) = 4 / 3 :=
  eight_files

/-- Corollary 1 ($N = 9$): $R_9^*(3) = 4/3$. -/
theorem corollary1_nine : codedCachingOptimalRate 9 6 3 = 4 / 3 :=
  nine_files

/-- Corollary 1 (unified statement): for $N \in \{6, 8, 9\}$, $R_N^*(N/3) = 4/3$. -/
theorem corollary1 :
    ∀ N ∈ ({6, 8, 9} : Finset ℕ), codedCachingOptimalRate N 6 ((N : ℝ) / 3) = 4 / 3 := by
  intro N hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hN
  rcases hN with rfl | rfl | rfl
  · norm_num; exact six_files
  · norm_num; exact eight_files
  · norm_num; exact nine_files

run_cmd do
  for result in #[
      ``theorem1_eq1_six,
      ``theorem1_eq2_eight,
      ``theorem1_eq3_nine,
      ``theorem1_normalized_six,
      ``theorem1_normalized_eight,
      ``theorem1_normalized_nine,
      ``man_achievable_t2,
      ``corollary1_six,
      ``corollary1_eight,
      ``corollary1_nine,
      ``corollary1] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.SixUserCachingCorners
