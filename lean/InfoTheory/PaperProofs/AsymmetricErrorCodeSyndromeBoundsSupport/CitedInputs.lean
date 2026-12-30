import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Bitwise

/-!
# Cited published inputs (explicit hypotheses)

The asymptotic parts of the paper use three published results. None is assumed as an axiom:
each is stated here as a `Prop` and appears as an explicit hypothesis of every theorem that uses
it. Each statement is no stronger than its source, and we prove a nontrivial instance of each
where one is within reach of kernel computation.

* `ShortIntervalPrimes`: for every `ε > 0`, every large `x` has a prime in `(x, (1+ε)x]`.
  This is a consequence of the prime number theorem (Hoheisel 1930; Baker–Harman–Pintz 2001
  give a prime in `[x - x^{0.525}, x]` for large `x`). Instance: `ε = 1` holds for all `x ≥ 1`
  by Bertrand's postulate (`shortIntervalPrimes_one`).
* `BMOR_theta_4_1`: Bennett, Martin, O'Bryant and Rechnitzer, *Explicit bounds for primes in
  arithmetic progressions*, Illinois J. Math. 62 (2018) 427–532, Theorem 1.2 with
  `(q, a) = (4, 1)`, using `c_θ(4) ≤ c₀(4) = 1/840 ≤ 1/160` and `x_θ(4) ≤ x₀(4) = 8·10⁹`
  (eqs. (1.10)–(1.11)); we state the weaker constant `1/160` of the paper's abstract. Its range
  `x ≥ 8·10⁹` is beyond kernel computation, so no instance is proved.
* `PreparataCodes`: for every `k ≥ 2` there is a binary code of length `4^k`, size
  `2^{4^k - 4k}` and minimum Hamming distance `6` (Preparata 1968, the extended Preparata codes
  of length `2^{m+1}`, `m = 2k-1` odd). Instance: `k = 2`, the Nordstrom–Robinson code,
  checked by kernel computation (`preparataCodes_two`).
-/

open Finset Real

namespace InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds

/-- Primes in short intervals (consequence of the prime number theorem). -/
def ShortIntervalPrimes : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x →
    ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ (1 + ε) * x

/-- Instance `ε = 1` of `ShortIntervalPrimes` (Bertrand's postulate). -/
theorem shortIntervalPrimes_one :
    ∃ X0 : ℝ, ∀ x : ℝ, X0 ≤ x → ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ (1 + 1) * x := by
  refine ⟨1, fun x hx => ?_⟩
  have hn : ⌊x⌋₊ ≠ 0 := by
    have := Nat.floor_pos.2 hx; omega
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul ⌊x⌋₊ hn
  refine ⟨p, hp, ?_, ?_⟩
  · have := Nat.lt_floor_add_one x
    have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ p := by exact_mod_cast hlt
    linarith
  · have h1 : (p : ℝ) ≤ 2 * ⌊x⌋₊ := by exact_mod_cast hle
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    linarith

/-- `θ(x; 4, 1) = ∑_{p ≤ x, p ≡ 1 (mod 4)} log p`. -/
noncomputable def theta41 (x : ℝ) : ℝ :=
  ∑ p ∈ (range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 4 = 1), Real.log p

/-- Bennett–Martin–O'Bryant–Rechnitzer (2018), Theorem 1.2 for `(q, a) = (4, 1)`. -/
def BMOR_theta_4_1 : Prop :=
  ∀ x : ℝ, 8 * 10 ^ 9 ≤ x → |theta41 x - x / 2| < x / (160 * Real.log x)

/-! ### Preparata codes -/

/-- Existence of the extended Preparata codes (Preparata 1968). Words of length `N` are subsets
of `Fin N`; the Hamming distance is the size of the symmetric difference. -/
def PreparataCodes : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ C : Finset (Finset (Fin (4 ^ k))),
    C.card = 2 ^ (4 ^ k - 4 * k) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 6 ≤ (symmDiff x y).card

/-- Hamming distance between the low `N` bits of two naturals. -/
def hd : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, w, v => (if w % 2 = v % 2 then 0 else 1) + hd k (w / 2) (v / 2)

theorem hd_eq_sum : ∀ N w v, hd N w v =
    ∑ i ∈ range N, if w.testBit i = v.testBit i then 0 else 1
  | 0, _, _ => by simp [hd]
  | N + 1, w, v => by
    rw [hd, hd_eq_sum N, sum_range_succ', add_comm]
    congr 1
    · refine sum_congr rfl fun i _ => ?_
      rw [Nat.testBit_succ, Nat.testBit_succ]
    · simp only [Nat.testBit_zero]
      have h1 := Nat.mod_two_eq_zero_or_one w
      have h2 := Nat.mod_two_eq_zero_or_one v
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]

/-- The word of length `N` whose support is the set of `1` bits of `w`. -/
def bitsF (N w : ℕ) : Finset (Fin N) := univ.filter (fun i => w.testBit i)

theorem card_symmDiff_bitsF (N w v : ℕ) :
    (symmDiff (bitsF N w) (bitsF N v)).card = hd N w v := by
  have : symmDiff (bitsF N w) (bitsF N v) =
      univ.filter (fun i : Fin N => ¬ (w.testBit i = v.testBit i)) := by
    ext i
    simp only [mem_symmDiff, bitsF, mem_filter, mem_univ, true_and]
    cases w.testBit i <;> cases v.testBit i <;> simp
  rw [this, card_filter, hd_eq_sum,
    Fin.sum_univ_eq_sum_range (fun i => if ¬ (w.testBit i = v.testBit i) then 1 else 0) N]
  refine sum_congr rfl fun i _ => ?_
  split_ifs <;> simp_all

/-- The Nordstrom–Robinson code (Gray image of the octacode), `256` words of length `16`. -/
def nrCode : List ℕ := [
  0, 473, 742, 831, 1118, 1460, 1675, 1889, 2221, 2375, 2680, 2962, 3315, 3370, 3605, 4044,
  4247, 4466, 4685, 5032, 5177, 5615, 5840, 5894, 6346, 6428, 6691, 7157, 7268, 7553, 7870, 8027,
  8299, 8590, 8881, 9044, 9413, 9491, 9772, 10234, 10294, 10720, 10975, 11017, 11416, 11645, 11842, 12199,
  12540, 12581, 12826, 13251, 13474, 13640, 13943, 14237, 14417, 14779, 14980, 15214, 15375, 15830, 16105, 16176,
  16570, 16748, 16979, 17285, 17447, 17858, 18173, 18200, 18644, 18737, 18958, 19435, 19529, 19871, 20128, 20342,
  20705, 20747, 21044, 21470, 21644, 21845, 22122, 22451, 22655, 22950, 23193, 23360, 23570, 24056, 24263, 24365,
  24605, 25079, 25288, 25378, 25712, 26025, 26262, 26447, 26755, 26970, 27237, 27580, 27886, 27908, 28219, 28625,
  28742, 29072, 29359, 29561, 29915, 30014, 30209, 30692, 30760, 31181, 31474, 31511, 31925, 32099, 32348, 32650,
  32885, 33187, 33436, 33610, 34024, 34061, 34354, 34775, 34843, 35326, 35521, 35620, 35974, 36176, 36463, 36793,
  36910, 37316, 37627, 37649, 37955, 38298, 38565, 38780, 39088, 39273, 39510, 39823, 40157, 40247, 40456, 40930,
  41170, 41272, 41479, 41965, 42175, 42342, 42585, 42880, 43084, 43413, 43690, 43891, 44065, 44491, 44788, 44830,
  45193, 45407, 45664, 46006, 46100, 46577, 46798, 46891, 47335, 47362, 47677, 48088, 48250, 48556, 48787, 48965,
  49359, 49430, 49705, 50160, 50321, 50555, 50756, 51118, 51298, 51592, 51895, 52061, 52284, 52709, 52954, 52995,
  53336, 53693, 53890, 54119, 54518, 54560, 54815, 55241, 55301, 55763, 56044, 56122, 56491, 56654, 56945, 57236,
  57508, 57665, 57982, 58267, 58378, 58844, 59107, 59189, 59641, 59695, 59920, 60358, 60503, 60850, 61069, 61288,
  61491, 61930, 62165, 62220, 62573, 62855, 63160, 63314, 63646, 63860, 64075, 64417, 64704, 64793, 65062, 65535]

theorem nrCode_pairwise : nrCode.Pairwise (fun w v => 6 ≤ hd 16 w v) := by decide +kernel

theorem nrCode_length : nrCode.length = 256 := by decide +kernel

/-- Instance `k = 2` of `PreparataCodes`: the Nordstrom–Robinson code. -/
theorem preparataCodes_two : ∃ C : Finset (Finset (Fin (4 ^ 2))),
    C.card = 2 ^ (4 ^ 2 - 4 * 2) ∧ ∀ x ∈ C, ∀ y ∈ C, x ≠ y → 6 ≤ (symmDiff x y).card := by
  have hne : ∀ w v, 6 ≤ hd 16 w v → bitsF 16 w ≠ bitsF 16 v := by
    intro w v h he
    rw [← card_symmDiff_bitsF, he, symmDiff_self] at h
    simp at h
  have hnd : (nrCode.map (bitsF 16)).Nodup :=
    List.Pairwise.map _ (fun w v h => hne w v h) nrCode_pairwise
  refine ⟨(nrCode.map (bitsF 16)).toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hnd, List.length_map, nrCode_length]; rfl
  · intro x hx y hy hxy
    simp only [List.mem_toFinset, List.mem_map] at hx hy
    obtain ⟨w, hw, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    have hwv : w ≠ v := by rintro rfl; exact hxy rfl
    have hsymm : ∀ w v, 6 ≤ hd 16 w v → 6 ≤ hd 16 v w := by
      intro w v h
      rw [hd_eq_sum] at h ⊢
      simpa only [eq_comm] using h
    haveI : Std.Symm (fun w v => 6 ≤ hd 16 w v) := ⟨fun a b h => hsymm a b h⟩
    have := nrCode_pairwise.forall hw hv hwv
    rw [← card_symmDiff_bitsF] at this
    exact this

end InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds
