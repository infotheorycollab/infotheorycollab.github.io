import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Uniform-Marginal Short-Translate Coupling (Lemma 3)

Formalizes Lemma 3 (`lem:coupling`) of the paper:
for any two cycle lengths `d, e ≥ 1` with `g = gcd(d, e)`, there exist strictly positive
rational weights `ω(t) > 0` on `0 ≤ t < d + e - g` summing to `1` whose marginals mod `d`
and mod `e` are uniform (`1/d` and `1/e`), and whose support is connected in each residue
class mod `g` so that agreement of two periodic indicators on `0 ≤ t < d + e - g` implies
agreement for all `t : ℕ`.
-/

namespace InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Coupling

open scoped BigOperators

/-- Overlap length `|I_i ∩ J_k|` of `I_i = [i*v, (i+1)*v)` and `J_k = [k*u, (k+1)*u)`. -/
def overlapLen (u v i k : ℕ) : ℕ :=
  min ((i + 1) * v) ((k + 1) * u) - max (i * v) (k * u)

/-- Signed shift index `s(i, k) = i * v - k * u + v - 1` in `ℤ`. -/
def shiftInt (u v i k : ℕ) : ℤ :=
  (i : ℤ) * v - (k : ℤ) * u + v - 1

lemma nat_div_eq_of_le_of_lt {x v i : ℕ} (hv : 0 < v) (h1 : i * v ≤ x) (h2 : x < (i + 1) * v) :
    x / v = i := by
  have hle : i ≤ x / v := (Nat.le_div_iff_mul_le hv).mpr h1
  have hlt : x / v < i + 1 := Nat.div_lt_of_lt_mul (by linarith)
  omega

lemma overlapLen_pos_iff (u v i k : ℕ) :
    0 < overlapLen u v i k ↔ i * v < (k + 1) * u ∧ k * u < (i + 1) * v := by
  by_cases hu : u = 0
  · subst hu; simp [overlapLen]
  by_cases hv : v = 0
  · subst hv; simp [overlapLen]
  simp only [overlapLen, Nat.sub_pos_iff_lt, max_lt_iff, lt_min_iff]
  have h1 : (i + 1) * v = i * v + v := by ring
  have h2 : (k + 1) * u = k * u + u := by ring
  rw [h1, h2]
  omega

lemma overlapLen_pos_iff_shiftInt (u v i k : ℕ) (hu : 1 ≤ u) (hv : 1 ≤ v) :
    0 < overlapLen u v i k ↔ 0 ≤ shiftInt u v i k ∧ shiftInt u v i k < (u + v - 1 : ℕ) := by
  rw [overlapLen_pos_iff]
  unfold shiftInt
  have h1 : (i + 1) * v = i * v + v := by ring
  have h2 : (k + 1) * u = k * u + u := by ring
  rw [h1, h2]
  omega

lemma overlapLen_eq_card_filter (u v i k : ℕ) (hi : i < u) (hk : k < v) :
    overlapLen u v i k =
      ((Finset.range (u * v)).filter fun x => x / v = i ∧ x / u = k).card := by
  have hv : 0 < v := Nat.pos_of_ne_zero (by omega)
  have hu : 0 < u := Nat.pos_of_ne_zero (by omega)
  have hset :
      (Finset.range (u * v)).filter (fun x => x / v = i ∧ x / u = k) =
        Finset.Ico (max (i * v) (k * u)) (min ((i + 1) * v) ((k + 1) * u)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, max_le_iff, lt_min_iff]
    constructor
    · rintro ⟨_, h1, h2⟩
      have h1a : i * v ≤ x := by
        have := Nat.div_mul_le_self x v
        rw [h1] at this; exact this
      have h1b : x < (i + 1) * v := by
        have := Nat.lt_mul_div_succ x hv
        rw [h1] at this; linarith
      have h2a : k * u ≤ x := by
        have := Nat.div_mul_le_self x u
        rw [h2] at this; exact this
      have h2b : x < (k + 1) * u := by
        have := Nat.lt_mul_div_succ x hu
        rw [h2] at this; linarith
      exact ⟨⟨h1a, h2a⟩, ⟨h1b, h2b⟩⟩
    · rintro ⟨⟨h1a, h2a⟩, ⟨h1b, h2b⟩⟩
      refine ⟨?_, ?_, ?_⟩
      · calc x < (i + 1) * v := h1b
          _ ≤ u * v := Nat.mul_le_mul_right v hi
      · exact nat_div_eq_of_le_of_lt hv h1a h1b
      · exact nat_div_eq_of_le_of_lt hu h2a h2b
  rw [hset, Nat.card_Ico]
  rfl

lemma sum_overlapLen_right (u v i : ℕ) (hi : i < u) (hv : 1 ≤ v) :
    ∑ k ∈ Finset.range v, overlapLen u v i k = v := by
  have hu : 0 < u := by omega
  have hv0 : 0 < v := by omega
  have h1 : ∑ k ∈ Finset.range v, overlapLen u v i k =
      ∑ k ∈ Finset.range v, ((Finset.range (u * v)).filter fun x => x / v = i ∧ x / u = k).card := by
    apply Finset.sum_congr rfl
    intro k hk
    exact overlapLen_eq_card_filter u v i k hi (Finset.mem_range.mp hk)
  rw [h1, ← Finset.card_biUnion]
  · have hEq : (Finset.range v).biUnion (fun k => (Finset.range (u * v)).filter fun x => x / v = i ∧ x / u = k) =
        Finset.Ico (i * v) ((i + 1) * v) := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · rintro ⟨k, _, _, h1, _⟩
        constructor
        · have := Nat.div_mul_le_self x v; rw [h1] at this; exact this
        · have := Nat.lt_mul_div_succ x hv0; rw [h1] at this; linarith
      · rintro ⟨h1a, h1b⟩
        have hlt : x < u * v := lt_of_lt_of_le h1b (Nat.mul_le_mul_right v hi)
        refine ⟨x / u, ?_, hlt, ?_, rfl⟩
        · exact Nat.div_lt_of_lt_mul (by linarith)
        · exact nat_div_eq_of_le_of_lt hv0 h1a h1b
    rw [hEq, Nat.card_Ico]
    have : (i + 1) * v = i * v + v := by ring
    omega
  · intro k1 _ k2 _ hne
    simp only [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter] at hx1 hx2
    exact hne (hx1.2.2.symm.trans hx2.2.2)

lemma sum_overlapLen_left (u v k : ℕ) (hk : k < v) (hu : 1 ≤ u) :
    ∑ i ∈ Finset.range u, overlapLen u v i k = u := by
  have h1 : ∀ i, overlapLen u v i k = overlapLen v u k i := by
    intro i; unfold overlapLen; rw [min_comm, max_comm]
  simp_rw [h1]
  exact sum_overlapLen_right v u k hk hu

/-- Injectivity of `shiftInt u v` on `Finset.range u ×ˢ Finset.range v` when `Nat.Coprime u v`. -/
lemma shiftInt_inj {u v i1 k1 i2 k2 : ℕ} (hcop : Nat.Coprime u v)
    (hi1 : i1 < u) (hi2 : i2 < u) (hk1 : k1 < v) (hk2 : k2 < v)
    (heq : shiftInt u v i1 k1 = shiftInt u v i2 k2) :
    i1 = i2 ∧ k1 = k2 := by
  unfold shiftInt at heq
  have hmul : ((i1 : ℤ) - i2) * v = ((k1 : ℤ) - k2) * u := by linarith
  have hdvd : (u : ℤ) ∣ ((i1 : ℤ) - i2) * v := ⟨(k1 : ℤ) - k2, by linarith⟩
  have hcopZ : IsCoprime (u : ℤ) (v : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hdvd' : (u : ℤ) ∣ ((i1 : ℤ) - i2) := hcopZ.dvd_of_dvd_mul_right hdvd
  obtain ⟨c, hc⟩ := hdvd'
  have hc0 : c = 0 := by nlinarith
  have hi_z : (i1 : ℤ) - i2 = 0 := by rw [hc, hc0, mul_zero]
  have hi : i1 = i2 := by omega
  subst hi
  have hv0 : (v : ℤ) ≠ 0 := by omega
  have hk : k1 = k2 := by nlinarith
  exact ⟨rfl, hk⟩

/-- Step property of the sweep `x ↦ (x / v, x / u)` on `0 ≤ x < u * v`:
    when `gcd(u, v) = 1`, at each step `x → x + 1 < u * v`, at most one of `x / v` and `x / u`
    increases (and by at most `1`). -/
lemma sweep_step {u v x : ℕ} (hcop : Nat.Coprime u v) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hx : x + 1 < u * v) :
    ((x + 1) / v = x / v ∧ (x + 1) / u = x / u) ∨
    ((x + 1) / v = x / v + 1 ∧ (x + 1) / u = x / u) ∨
    ((x + 1) / v = x / v ∧ (x + 1) / u = x / u + 1) := by
  have hstep : ∀ m : ℕ, 1 ≤ m → (x + 1) / m = x / m ∨ ((x + 1) / m = x / m + 1 ∧ m ∣ (x + 1)) := by
    intro m hm
    by_cases hd : m ∣ (x + 1)
    · right
      refine ⟨?_, hd⟩
      obtain ⟨q, hq⟩ := hd
      have hq1 : 1 ≤ q := by nlinarith
      have hx1 : x = m * (q - 1) + (m - 1) := by
        have : m * q = m * (q - 1) + m := by
          conv_lhs => rw [show q = (q - 1) + 1 by omega, mul_add, mul_one]
        omega
      rw [hq, Nat.mul_div_cancel_left q (by omega)]
      rw [hx1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega)]
      omega
    · left
      have hmod : (x + 1) % m ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      have hlt : x % m + 1 < m := by
        have h1 := Nat.mod_lt x (by omega : 0 < m)
        by_contra hge
        have hEq : x % m + 1 = m := by omega
        have hdiv := Nat.div_add_mod x m
        have hx1 : x + 1 = m * (x / m + 1) := by
          calc x + 1 = m * (x / m) + (x % m + 1) := by omega
            _ = m * (x / m) + m := by rw [hEq]
            _ = m * (x / m + 1) := by ring
        have : (x + 1) % m = 0 := by rw [hx1, Nat.mul_mod_right]
        exact hmod this
      have hdiv := Nat.div_add_mod x m
      have h1 : x + 1 = m * (x / m) + (x % m + 1) := by omega
      rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt, add_zero]
  rcases hstep v hv with h1 | ⟨h1, hd1⟩ <;> rcases hstep u hu with h2 | ⟨h2, hd2⟩
  · left; exact ⟨h1, h2⟩
  · right; right; exact ⟨h1, h2⟩
  · right; left; exact ⟨h1, h2⟩
  · exfalso
    have hmul : u * v ∣ (x + 1) := hcop.mul_dvd_of_dvd_of_dvd hd2 hd1
    have hle : u * v ≤ x + 1 := Nat.le_of_dvd (by omega) hmul
    omega

/-- Existence of an overlapping pair `(i, k)` with `shiftInt u v i k = s` for every
    `0 ≤ s < u + v - 1`, proved via cardinality of the sweep image. -/
lemma exists_overlap_of_shift {u v s : ℕ} (hcop : Nat.Coprime u v) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : s < u + v - 1) :
    ∃ i < u, ∃ k < v, 0 < overlapLen u v i k ∧ shiftInt u v i k = s := by
  -- Every value `0 ≤ m ≤ u + v - 2` is hit by `x / v + x / u` for some `x < u * v`.
  have hhit : ∀ m ≤ u + v - 2, ∃ x < u * v, x / v + x / u = m := by
    -- Induction downward or upward: we prove a discrete IVT for `f x = x / v + x / u`.
    have hlast : (u * v - 1) / v + (u * v - 1) / u = u + v - 2 := by
      have h1 : (u * v - 1) / v = u - 1 := by
        have hEq : u * v - 1 = v * (u - 1) + (v - 1) := by
          have : u * v = v * (u - 1) + v := by
            conv_lhs => rw [show u = (u - 1) + 1 by omega, add_mul, one_mul, mul_comm]
          omega
        rw [hEq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have h2 : (u * v - 1) / u = v - 1 := by
        have hEq : u * v - 1 = u * (v - 1) + (u - 1) := by
          have : u * v = u * (v - 1) + u := by
            conv_lhs => rw [show v = (v - 1) + 1 by omega, mul_add, mul_one]
          omega
        rw [hEq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      omega
    have hstep_le : ∀ x, x + 1 < u * v →
        (x + 1) / v + (x + 1) / u ≤ x / v + x / u + 1 := by
      intro x hx
      rcases sweep_step hcop hu hv hx with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    -- Standard discrete IVT from `0` to `u * v - 1`
    intro m hm
    have haux : ∀ N < u * v, ∀ target ≤ N / v + N / u, ∃ x ≤ N, x / v + x / u = target := by
      intro N
      induction N with
      | zero =>
        intro _ target ht
        simp at ht
        exact ⟨0, le_rfl, by simp [ht]⟩
      | succ N ih =>
        intro hN target ht
        by_cases hle : target ≤ N / v + N / u
        · obtain ⟨x, hx, hfx⟩ := ih (by omega) target hle
          exact ⟨x, by omega, hfx⟩
        · have hs' := hstep_le N hN
          exact ⟨N + 1, le_rfl, by omega⟩
    have huv : 1 ≤ u * v := by nlinarith
    obtain ⟨x, hx, hfx⟩ := haux (u * v - 1) (by omega) m (by omega)
    exact ⟨x, by omega, hfx⟩
  -- Define the set `P` of overlapping pairs in `range u ×ˢ range v`.
  let P : Finset (ℕ × ℕ) :=
    (Finset.range u ×ˢ Finset.range v).filter fun p => 0 < overlapLen u v p.1 p.2
  -- `P` has at least `u + v - 1` elements (one for each sum `i + k ∈ {0, ..., u + v - 2}`).
  have hP_card_ge : u + v - 1 ≤ P.card := by
    have hsub : Finset.range (u + v - 1) ⊆ P.image (fun p => p.1 + p.2) := by
      intro m hm
      rw [Finset.mem_range] at hm
      obtain ⟨x, hx, hfx⟩ := hhit m (by omega)
      rw [Finset.mem_image]
      refine ⟨(x / v, x / u), ?_, hfx⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      have hi : x / v < u := Nat.div_lt_of_lt_mul (by linarith)
      have hk : x / u < v := Nat.div_lt_of_lt_mul (by linarith)
      refine ⟨⟨hi, hk⟩, ?_⟩
      rw [overlapLen_eq_card_filter u v (x / v) (x / u) hi hk]
      exact Finset.card_pos.mpr ⟨x, by simp [hx]⟩
    calc u + v - 1 = (Finset.range (u + v - 1)).card := (Finset.card_range _).symm
      _ ≤ (P.image (fun p => p.1 + p.2)).card := Finset.card_le_card hsub
      _ ≤ P.card := Finset.card_image_le
  -- `p ↦ (shiftInt u v p.1 p.2).toNat` maps `P` injectively into `Finset.range (u + v - 1)`.
  let f : ℕ × ℕ → ℕ := fun p => (shiftInt u v p.1 p.2).toNat
  have hf_maps : ∀ p ∈ P, f p ∈ Finset.range (u + v - 1) := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have hsh := (overlapLen_pos_iff_shiftInt u v p.1 p.2 hu hv).mp hp.2
    simp only [Finset.mem_range, f]
    omega
  have hf_inj : Set.InjOn f P := by
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp1 hp2
    have hsh1 := (overlapLen_pos_iff_shiftInt u v p1.1 p1.2 hu hv).mp hp1.2
    have hsh2 := (overlapLen_pos_iff_shiftInt u v p2.1 p2.2 hu hv).mp hp2.2
    have hEqInt : shiftInt u v p1.1 p1.2 = shiftInt u v p2.1 p2.2 := by
      simp only [f] at heq; omega
    have hpair := shiftInt_inj hcop hp1.1.1 hp2.1.1 hp1.1.2 hp2.1.2 hEqInt
    exact Prod.ext hpair.1 hpair.2
  -- Therefore `P.image f = Finset.range (u + v - 1)`.
  have hImg : P.image f = Finset.range (u + v - 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      exact hf_maps p hp
    · rw [Finset.card_image_of_injOn hf_inj, Finset.card_range]
      exact hP_card_ge
  have hs_mem : s ∈ P.image f := hImg.symm ▸ Finset.mem_range.mpr hs
  rcases Finset.mem_image.mp hs_mem with ⟨⟨i, k⟩, hp, hfeq⟩
  simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  have hsh := (overlapLen_pos_iff_shiftInt u v i k hu hv).mp hp.2
  refine ⟨i, hp.1.1, k, hp.1.2, hp.2, ?_⟩
  simp only [f] at hfeq
  omega

/-- Reduced overlap weight on `s ∈ {0, ..., u + v - 2}` for coprime `u, v ≥ 1`. -/
def ovWeight (u v s : ℕ) : ℚ :=
  ∑ i ∈ Finset.range u, ∑ k ∈ Finset.range v,
    if shiftInt u v i k = (s : ℤ) then (overlapLen u v i k : ℚ) / ((u * v : ℕ) : ℚ) else 0

/-- The rational coupling weight `ω(t)` for cycle lengths `d, e ≥ 1`. -/
def couplingWeight (d e t : ℕ) : ℚ :=
  let g := Nat.gcd d e
  if t < d + e - g then ovWeight (d / g) (e / g) (t / g) / (g : ℚ) else 0

lemma ovWeight_pos {u v s : ℕ} (hcop : Nat.Coprime u v) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hs : s < u + v - 1) : 0 < ovWeight u v s := by
  obtain ⟨i0, hi0, k0, hk0, hov, hsh⟩ := exists_overlap_of_shift hcop hu hv hs
  unfold ovWeight
  have hterm_nonneg : ∀ i ∈ Finset.range u,
      0 ≤ ∑ k ∈ Finset.range v,
        if shiftInt u v i k = (s : ℤ) then (overlapLen u v i k : ℚ) / ((u * v : ℕ) : ℚ) else 0 := by
    intro i _
    apply Finset.sum_nonneg
    intro k _
    split_ifs
    · positivity
    · exact le_rfl
  have hsingle : 0 < ∑ k ∈ Finset.range v,
      if shiftInt u v i0 k = (s : ℤ) then (overlapLen u v i0 k : ℚ) / ((u * v : ℕ) : ℚ) else 0 := by
    have hk_nonneg : ∀ k ∈ Finset.range v,
        0 ≤ (if shiftInt u v i0 k = (s : ℤ) then (overlapLen u v i0 k : ℚ) / ((u * v : ℕ) : ℚ) else 0) := by
      intro k _; split_ifs <;> positivity
    have hpos : 0 < (if shiftInt u v i0 k0 = (s : ℤ) then (overlapLen u v i0 k0 : ℚ) / ((u * v : ℕ) : ℚ) else 0) := by
      rw [if_pos hsh]
      have h1 : (0 : ℚ) < (overlapLen u v i0 k0 : ℚ) := Nat.cast_pos.mpr hov
      have h2 : (0 : ℚ) < ((u * v : ℕ) : ℚ) := Nat.cast_pos.mpr (by nlinarith)
      exact div_pos h1 h2
    exact lt_of_lt_of_le hpos (Finset.single_le_sum hk_nonneg (Finset.mem_range.mpr hk0))
  exact lt_of_lt_of_le hsingle (Finset.single_le_sum hterm_nonneg (Finset.mem_range.mpr hi0))

lemma couplingWeight_pos {d e t : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e)
    (ht : t < d + e - Nat.gcd d e) : 0 < couplingWeight d e t := by
  unfold couplingWeight
  simp only [ht, ↓reduceIte]
  set g := Nat.gcd d e
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left e (by omega)
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d e
  have hg_dvd_e : g ∣ e := Nat.gcd_dvd_right d e
  have hu : 1 ≤ d / g := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_d) (by omega)
  have hv : 1 ≤ e / g := Nat.div_pos (Nat.le_of_dvd (by omega) hg_dvd_e) (by omega)
  have hcop : Nat.Coprime (d / g) (e / g) := Nat.coprime_div_gcd_div_gcd (by omega)
  have hbound : d + e - g = g * (d / g + e / g - 1) := by
    have h1 : g * (d / g) = d := Nat.mul_div_cancel' hg_dvd_d
    have h2 : g * (e / g) = e := Nat.mul_div_cancel' hg_dvd_e
    zify [show g ≤ d + e by omega, show 1 ≤ d / g + e / g by omega]
    have h1z : (g : ℤ) * (d / g : ℕ) = d := by exact_mod_cast h1
    have h2z : (g : ℤ) * (e / g : ℕ) = e := by exact_mod_cast h2
    linarith
  have hs : t / g < d / g + e / g - 1 := by
    rw [hbound] at ht
    exact Nat.div_lt_of_lt_mul (by linarith)
  exact div_pos (ovWeight_pos hcop hu hv hs) (Nat.cast_pos.mpr (by omega))

lemma shiftInt_mod_u (u v i k : ℕ) (_hu : 1 ≤ u) :
    (shiftInt u v i k) % (u : ℤ) = ((((i + 1 : ℕ) : ℤ) * v - 1) % (u : ℤ)) := by
  unfold shiftInt
  have h : (i : ℤ) * v - (k : ℤ) * u + v - 1 = (((i + 1 : ℕ) : ℤ) * v - 1) + (-(k : ℤ)) * u := by
    push_cast; ring
  rw [h, Int.add_mul_emod_self_right]

lemma shiftInt_mod_v (u v i k : ℕ) (_hv : 1 ≤ v) :
    (shiftInt u v i k) % (v : ℤ) = ((-(k : ℤ) * u - 1) % (v : ℤ)) := by
  unfold shiftInt
  have h : (i : ℤ) * v - (k : ℤ) * u + v - 1 = (-(k : ℤ) * u - 1) + ((i : ℤ) + 1) * v := by
    ring
  rw [h, Int.add_mul_emod_self_right]

/-- Helper: for coprime `u, v ≥ 1` and any `a0 < u`, there is a unique `i0 < u` such that
    `((i0 + 1) * v - 1) % u = a0`. -/
lemma exists_unique_left_residue {u v a0 : ℕ} (hcop : Nat.Coprime u v) (hu : 1 ≤ u) (_hv : 1 ≤ v)
    (ha0 : a0 < u) :
    ∃! i0, i0 < u ∧ ((((i0 + 1 : ℕ) : ℤ) * v - 1) % (u : ℤ)) = (a0 : ℤ) := by
  have : NeZero u := ⟨by omega⟩
  let vZ : ZMod u := (v : ZMod u)
  have hunit : IsUnit vZ := (ZMod.isUnit_iff_coprime v u).mpr hcop.symm
  obtain ⟨w, hw⟩ := hunit.exists_left_inv
  let target : ZMod u := w * ((a0 + 1 : ℕ) : ZMod u) - 1
  let i0 : ℕ := target.val
  have hi0 : i0 < u := ZMod.val_lt target
  have hcast : ((i0 + 1 : ℕ) : ZMod u) * vZ = ((a0 + 1 : ℕ) : ZMod u) := by
    have : ((i0 : ZMod u) + 1) = w * ((a0 + 1 : ℕ) : ZMod u) := by
      simp [i0, target]
    calc ((i0 + 1 : ℕ) : ZMod u) * vZ = ((i0 : ZMod u) + 1) * vZ := by push_cast; rfl
      _ = (w * ((a0 + 1 : ℕ) : ZMod u)) * vZ := by rw [this]
      _ = (w * vZ) * ((a0 + 1 : ℕ) : ZMod u) := by ring
      _ = ((a0 + 1 : ℕ) : ZMod u) := by rw [hw, one_mul]
  have hEqMod : ((((i0 + 1 : ℕ) : ℤ) * v - 1) % (u : ℤ)) = (a0 : ℤ) := by
    have hZ : (((((i0 + 1 : ℕ) : ℤ) * v - 1 : ℤ)) : ZMod u) = ((a0 : ℤ) : ZMod u) := by
      push_cast
      have : ((i0 : ZMod u) + 1) * (v : ZMod u) = ((a0 : ZMod u) + 1) := by
        simpa [vZ] using hcast
      linear_combination this
    have hdvd : (u : ℤ) ∣ ((((i0 + 1 : ℕ) : ℤ) * v - 1) - (a0 : ℤ)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hZ.symm
    have hmod_eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨i0, ⟨hi0, hEqMod⟩, ?_⟩
  intro i1 ⟨hi1, hEq1⟩
  have hsub : (u : ℤ) ∣ ((i1 : ℤ) - i0) * v := by
    have h1 : (((((i1 + 1 : ℕ) : ℤ) * v - 1) - ((((i0 + 1 : ℕ) : ℤ) * v - 1)))) % (u : ℤ) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hEq1.trans hEqMod.symm)
    have h2 : ((((i1 + 1 : ℕ) : ℤ) * v - 1) - ((((i0 + 1 : ℕ) : ℤ) * v - 1))) = ((i1 : ℤ) - i0) * v := by
      push_cast; ring
    rw [h2] at h1
    exact Int.dvd_of_emod_eq_zero h1
  have hcopZ : IsCoprime (u : ℤ) (v : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have hdvd' : (u : ℤ) ∣ ((i1 : ℤ) - i0) := hcopZ.dvd_of_dvd_mul_right hsub
  obtain ⟨c, hc⟩ := hdvd'
  have hc0 : c = 0 := by nlinarith
  have hdiff : (i1 : ℤ) - i0 = 0 := by rw [hc, hc0, mul_zero]
  omega

/-- Helper: for coprime `u, v ≥ 1` and any `b0 < v`, there is a unique `k0 < v` such that
    `(-k0 * u - 1) % v = b0`. -/
lemma exists_unique_right_residue {u v b0 : ℕ} (hcop : Nat.Coprime u v) (_hu : 1 ≤ u) (hv : 1 ≤ v)
    (hb0 : b0 < v) :
    ∃! k0, k0 < v ∧ ((-(k0 : ℤ) * u - 1) % (v : ℤ)) = (b0 : ℤ) := by
  have : NeZero v := ⟨by omega⟩
  let uZ : ZMod v := (u : ZMod v)
  have hunit : IsUnit uZ := (ZMod.isUnit_iff_coprime u v).mpr hcop
  obtain ⟨w, hw⟩ := hunit.exists_left_inv
  let target : ZMod v := -(w * ((b0 + 1 : ℕ) : ZMod v))
  let k0 : ℕ := target.val
  have hk0 : k0 < v := ZMod.val_lt target
  have hZ : ((-(k0 : ℤ) * u - 1 : ℤ) : ZMod v) = ((b0 : ℤ) : ZMod v) := by
    push_cast
    have hk0Z : (k0 : ZMod v) = -(w * ((b0 : ZMod v) + 1)) := by
      simp [k0, target]
    rw [hk0Z]
    have hw' : w * (u : ZMod v) = 1 := hw
    linear_combination ((b0 : ZMod v) + 1) * hw'
  have hEqMod : ((-(k0 : ℤ) * u - 1) % (v : ℤ)) = (b0 : ℤ) := by
    have hdvd : (v : ℤ) ∣ ((-(k0 : ℤ) * u - 1) - (b0 : ℤ)) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hZ.symm
    have hmod_eq := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd)
    rw [hmod_eq, Int.emod_eq_of_lt (by omega) (by omega)]
  refine ⟨k0, ⟨hk0, hEqMod⟩, ?_⟩
  intro k1 ⟨hk1, hEq1⟩
  have hsub : (v : ℤ) ∣ ((k0 : ℤ) - k1) * u := by
    have h1 : ((-(k1 : ℤ) * u - 1) - (-(k0 : ℤ) * u - 1)) % (v : ℤ) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hEq1.trans hEqMod.symm)
    have h2 : ((-(k1 : ℤ) * u - 1) - (-(k0 : ℤ) * u - 1)) = ((k0 : ℤ) - k1) * u := by ring
    rw [h2] at h1
    exact Int.dvd_of_emod_eq_zero h1
  have hcopZ : IsCoprime (v : ℤ) (u : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
  have hdvd' : (v : ℤ) ∣ ((k0 : ℤ) - k1) := hcopZ.dvd_of_dvd_mul_right hsub
  obtain ⟨c, hc⟩ := hdvd'
  have hc0 : c = 0 := by nlinarith
  have hdiff : (k0 : ℤ) - k1 = 0 := by rw [hc, hc0, mul_zero]
  omega

/-- Left marginal of `ovWeight`: summing `ovWeight u v s` over `s < u + v - 1` with `s % u = a0`
    equals `1 / u`. -/
lemma sum_ovWeight_mod_left {u v a0 : ℕ} (hcop : Nat.Coprime u v) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (ha0 : a0 < u) :
    ∑ s ∈ (Finset.range (u + v - 1)).filter (· % u = a0), ovWeight u v s = 1 / (u : ℚ) := by
  obtain ⟨i0, ⟨hi0, hEq0⟩, huniq⟩ := exists_unique_left_residue hcop hu hv ha0
  unfold ovWeight
  rw [Finset.sum_comm]
  have hinner : ∀ i ∈ Finset.range u,
      ∑ s ∈ (Finset.range (u + v - 1)).filter (· % u = a0),
        ∑ k ∈ Finset.range v,
          (if shiftInt u v i k = (s : ℤ) then (overlapLen u v i k : ℚ) / ((u * v : ℕ) : ℚ) else 0) =
      if i = i0 then 1 / (u : ℚ) else 0 := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.sum_comm]
    split_ifs with hEqI
    · subst i
      have hk : ∀ k ∈ Finset.range v,
          ∑ s ∈ (Finset.range (u + v - 1)).filter (· % u = a0),
            (if shiftInt u v i0 k = (s : ℤ) then (overlapLen u v i0 k : ℚ) / ((u * v : ℕ) : ℚ) else 0) =
          (overlapLen u v i0 k : ℚ) / ((u * v : ℕ) : ℚ) := by
        intro k _
        by_cases hov : 0 < overlapLen u v i0 k
        · have hsh := (overlapLen_pos_iff_shiftInt u v i0 k hu hv).mp hov
          set s0 : ℕ := (shiftInt u v i0 k).toNat
          have hs0_eq : (s0 : ℤ) = shiftInt u v i0 k := by omega
          have hs0_lt : s0 < u + v - 1 := by omega
          have hs0_mod : s0 % u = a0 := by
            have h1 : ((s0 % u : ℕ) : ℤ) = (s0 : ℤ) % (u : ℤ) := by norm_cast
            rw [hs0_eq, shiftInt_mod_u u v i0 k hu, hEq0] at h1
            exact_mod_cast h1
          rw [Finset.sum_eq_single s0]
          · rw [if_pos hs0_eq.symm]
          · intro s _ hne
            rw [if_neg]
            omega
          · intro hnot
            exfalso
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs0_lt, hs0_mod⟩)
        · have hov0 : overlapLen u v i0 k = 0 := by omega
          simp [hov0]
      rw [Finset.sum_congr rfl hk, ← Finset.sum_div]
      have hsum : (∑ k ∈ Finset.range v, (overlapLen u v i0 k : ℚ)) = (v : ℚ) := by
        exact_mod_cast sum_overlapLen_right u v i0 hi0 hv
      rw [hsum]
      have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
    · apply Finset.sum_eq_zero
      intro k _
      apply Finset.sum_eq_zero
      intro s hs
      rw [Finset.mem_filter] at hs
      rw [if_neg]
      intro hsh
      have hmod : ((((i + 1 : ℕ) : ℤ) * v - 1) % (u : ℤ)) = (a0 : ℤ) := by
        rw [← shiftInt_mod_u u v i k hu, hsh]
        have : (s : ℤ) % (u : ℤ) = ((s % u : ℕ) : ℤ) := by norm_cast
        rw [this, hs.2]
      exact hEqI (huniq i ⟨hi, hmod⟩)
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range u) i0,
    if_pos (Finset.mem_range.mpr hi0)]

/-- Right marginal of `ovWeight`: summing `ovWeight u v s` over `s < u + v - 1` with `s % v = b0`
    equals `1 / v`. -/
lemma sum_ovWeight_mod_right {u v b0 : ℕ} (hcop : Nat.Coprime u v) (hu : 1 ≤ u) (hv : 1 ≤ v)
    (hb0 : b0 < v) :
    ∑ s ∈ (Finset.range (u + v - 1)).filter (· % v = b0), ovWeight u v s = 1 / (v : ℚ) := by
  obtain ⟨k0, ⟨hk0, hEq0⟩, huniq⟩ := exists_unique_right_residue hcop hu hv hb0
  unfold ovWeight
  have hswap : ∀ s, (∑ i ∈ Finset.range u, ∑ k ∈ Finset.range v,
      if shiftInt u v i k = (s : ℤ) then (overlapLen u v i k : ℚ) / ((u * v : ℕ) : ℚ) else 0) =
      ∑ k ∈ Finset.range v, ∑ i ∈ Finset.range u,
      if shiftInt u v i k = (s : ℤ) then (overlapLen u v i k : ℚ) / ((u * v : ℕ) : ℚ) else 0 :=
    fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  have hinner : ∀ k ∈ Finset.range v,
      ∑ s ∈ (Finset.range (u + v - 1)).filter (· % v = b0),
        ∑ i ∈ Finset.range u,
          (if shiftInt u v i k = (s : ℤ) then (overlapLen u v i k : ℚ) / ((u * v : ℕ) : ℚ) else 0) =
      if k = k0 then 1 / (v : ℚ) else 0 := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.sum_comm]
    split_ifs with hEqK
    · subst k
      have hi : ∀ i ∈ Finset.range u,
          ∑ s ∈ (Finset.range (u + v - 1)).filter (· % v = b0),
            (if shiftInt u v i k0 = (s : ℤ) then (overlapLen u v i k0 : ℚ) / ((u * v : ℕ) : ℚ) else 0) =
          (overlapLen u v i k0 : ℚ) / ((u * v : ℕ) : ℚ) := by
        intro i _
        by_cases hov : 0 < overlapLen u v i k0
        · have hsh := (overlapLen_pos_iff_shiftInt u v i k0 hu hv).mp hov
          set s0 : ℕ := (shiftInt u v i k0).toNat
          have hs0_eq : (s0 : ℤ) = shiftInt u v i k0 := by omega
          have hs0_lt : s0 < u + v - 1 := by omega
          have hs0_mod : s0 % v = b0 := by
            have h1 : ((s0 % v : ℕ) : ℤ) = (s0 : ℤ) % (v : ℤ) := by norm_cast
            rw [hs0_eq, shiftInt_mod_v u v i k0 hv, hEq0] at h1
            exact_mod_cast h1
          rw [Finset.sum_eq_single s0]
          · rw [if_pos hs0_eq.symm]
          · intro s _ hne
            rw [if_neg]; omega
          · intro hnot
            exfalso
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs0_lt, hs0_mod⟩)
        · have hov0 : overlapLen u v i k0 = 0 := by omega
          simp [hov0]
      rw [Finset.sum_congr rfl hi, ← Finset.sum_div]
      have hsum : (∑ i ∈ Finset.range u, (overlapLen u v i k0 : ℚ)) = (u : ℚ) := by
        exact_mod_cast sum_overlapLen_left u v k0 hk0 hu
      rw [hsum]
      have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
    · apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro s hs
      rw [Finset.mem_filter] at hs
      rw [if_neg]
      intro hsh
      have hmod : ((-(k : ℤ) * u - 1) % (v : ℤ)) = (b0 : ℤ) := by
        rw [← shiftInt_mod_v u v i k hv, hsh]
        have : (s : ℤ) % (v : ℤ) = ((s % v : ℕ) : ℤ) := by norm_cast
        rw [this, hs.2]
      exact hEqK (huniq k ⟨hk, hmod⟩)
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range v) k0,
    if_pos (Finset.mem_range.mpr hk0)]

/-- **Lemma 3(1), left marginal:** for every `i < d`, the weights `couplingWeight d e t`
    with `t ≡ i [MOD d]` sum to `1 / d`. -/
theorem couplingWeight_marginal_left {d e i : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hi : i < d) :
    ∑ t ∈ (Finset.range (d + e - Nat.gcd d e)).filter (· % d = i), couplingWeight d e t =
      1 / (d : ℚ) := by
  set g := Nat.gcd d e
  set u := d / g
  set v := e / g
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left e (by omega)
  have hgd : g * u = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have hge : g * v = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hu : 1 ≤ u := by nlinarith
  have hv : 1 ≤ v := by nlinarith
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd (by omega)
  have hg_le : g ≤ d := Nat.gcd_le_left e (by omega)
  have hbound : d + e - g = g * (u + v - 1) := by
    have h1 : g * (u + v - 1) + g = g * u + g * v := by
      have : g * (u + v - 1) + g = g * ((u + v - 1) + 1) := by ring
      rw [this, show u + v - 1 + 1 = u + v by omega, mul_add]
    omega
  set r := i % g
  set a0 := i / g
  have hr : r < g := Nat.mod_lt i (by omega)
  have ha0 : a0 < u := Nat.div_lt_of_lt_mul (by linarith)
  -- Bijection `s ↦ r + g * s` between `(range (u + v - 1)).filter (· % u = a0)` and our filter
  have hbij :
      ∑ t ∈ (Finset.range (d + e - g)).filter (· % d = i), couplingWeight d e t =
      ∑ s ∈ (Finset.range (u + v - 1)).filter (· % u = a0), ovWeight u v s / (g : ℚ) := by
    symm
    apply Finset.sum_nbij (fun s => r + g * s)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
      refine ⟨?_, ?_⟩
      · rw [hbound]
        have : r + g * s < g * (s + 1) := by nlinarith
        exact lt_of_lt_of_le this (Nat.mul_le_mul_left g hs.1)
      · have h1 : (r + g * s) % (g * u) = r + g * (s % u) := by
          have hdiv := Nat.div_add_mod s u
          have hEq : r + g * s = (g * u) * (s / u) + (r + g * (s % u)) := by
            calc r + g * s = r + g * (u * (s / u) + s % u) := by rw [hdiv]
              _ = (g * u) * (s / u) + (r + g * (s % u)) := by ring
          rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt]
          have hlt : s % u < u := Nat.mod_lt s (by omega)
          nlinarith
        rw [← hgd, h1, hs.2]
        have := Nat.div_add_mod i g
        dsimp only [r, a0]; omega
    · intro s1 _ s2 _ heq
      dsimp only at heq
      have : g * s1 = g * s2 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨t / g, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · rw [hbound] at ht; exact Nat.div_lt_of_lt_mul (by linarith)
        · have ht_mod_g : t % g = r := by
            have h1 : (t % d) % g = t % g := Nat.mod_mod_of_dvd t (Nat.gcd_dvd_left d e)
            rw [ht.2] at h1; exact h1.symm
          have ht_eq : t = r + g * (t / g) := by
            have := Nat.div_add_mod t g; omega
          have h1 : (r + g * (t / g)) % (g * u) = r + g * ((t / g) % u) := by
            have hdiv := Nat.div_add_mod (t / g) u
            have hEq : r + g * (t / g) = (g * u) * ((t / g) / u) + (r + g * ((t / g) % u)) := by
              calc r + g * (t / g) = r + g * (u * ((t / g) / u) + (t / g) % u) := by rw [hdiv]
                _ = (g * u) * ((t / g) / u) + (r + g * ((t / g) % u)) := by ring
            rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt]
            have hlt : (t / g) % u < u := Nat.mod_lt _ (by omega)
            nlinarith
          have h2 : r + g * ((t / g) % u) = i := by
            rw [← h1, ← ht_eq, hgd, ht.2]
          have hi_eq : i = r + g * a0 := by
            dsimp only [r, a0]; have := Nat.div_add_mod i g; omega
          have : g * ((t / g) % u) = g * a0 := by omega
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
      · have ht_mod_g : t % g = r := by
          have h1 : (t % d) % g = t % g := Nat.mod_mod_of_dvd t (Nat.gcd_dvd_left d e)
          rw [ht.2] at h1; exact h1.symm
        dsimp only
        have := Nat.div_add_mod t g; omega
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      have hlt : r + g * s < d + e - g := by
        rw [hbound]
        have : r + g * s < g * (s + 1) := by nlinarith
        exact lt_of_lt_of_le this (Nat.mul_le_mul_left g hs.1)
      unfold couplingWeight
      simp only [g, hlt, ↓reduceIte]
      have hdiv : (r + g * s) / g = s := by
        rw [add_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
      rw [hdiv]
  rw [hbij, ← Finset.sum_div, sum_ovWeight_mod_left hcop hu hv ha0]
  have hgdQ : (g : ℚ) * (u : ℚ) = (d : ℚ) := by exact_mod_cast hgd
  have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu0 : (u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hgdQ]
  field_simp

/-- **Lemma 3(1), right marginal:** for every `j < e`, the weights `couplingWeight d e t`
    with `t ≡ j [MOD e]` sum to `1 / e`. -/
theorem couplingWeight_marginal_right {d e j : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) (hj : j < e) :
    ∑ t ∈ (Finset.range (d + e - Nat.gcd d e)).filter (· % e = j), couplingWeight d e t =
      1 / (e : ℚ) := by
  set g := Nat.gcd d e
  set u := d / g
  set v := e / g
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left e (by omega)
  have hgd : g * u = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have hge : g * v = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hu : 1 ≤ u := by nlinarith
  have hv : 1 ≤ v := by nlinarith
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd (by omega)
  have hg_le : g ≤ d := Nat.gcd_le_left e (by omega)
  have hbound : d + e - g = g * (u + v - 1) := by
    have h1 : g * (u + v - 1) + g = g * u + g * v := by
      have : g * (u + v - 1) + g = g * ((u + v - 1) + 1) := by ring
      rw [this, show u + v - 1 + 1 = u + v by omega, mul_add]
    omega
  set r := j % g
  set b0 := j / g
  have hr : r < g := Nat.mod_lt j (by omega)
  have hb0 : b0 < v := Nat.div_lt_of_lt_mul (by linarith)
  have hbij :
      ∑ t ∈ (Finset.range (d + e - g)).filter (· % e = j), couplingWeight d e t =
      ∑ s ∈ (Finset.range (u + v - 1)).filter (· % v = b0), ovWeight u v s / (g : ℚ) := by
    symm
    apply Finset.sum_nbij (fun s => r + g * s)
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
      refine ⟨?_, ?_⟩
      · rw [hbound]
        have : r + g * s < g * (s + 1) := by nlinarith
        exact lt_of_lt_of_le this (Nat.mul_le_mul_left g hs.1)
      · have h1 : (r + g * s) % (g * v) = r + g * (s % v) := by
          have hdiv := Nat.div_add_mod s v
          have hEq : r + g * s = (g * v) * (s / v) + (r + g * (s % v)) := by
            calc r + g * s = r + g * (v * (s / v) + s % v) := by rw [hdiv]
              _ = (g * v) * (s / v) + (r + g * (s % v)) := by ring
          rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt]
          have hlt : s % v < v := Nat.mod_lt s (by omega)
          nlinarith
        rw [← hge, h1, hs.2]
        have := Nat.div_add_mod j g
        dsimp only [r, b0]; omega
    · intro s1 _ s2 _ heq
      dsimp only at heq
      have : g * s1 = g * s2 := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
      refine ⟨t / g, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, ?_⟩
        · rw [hbound] at ht; exact Nat.div_lt_of_lt_mul (by linarith)
        · have ht_mod_g : t % g = r := by
            have h1 : (t % e) % g = t % g := Nat.mod_mod_of_dvd t (Nat.gcd_dvd_right d e)
            rw [ht.2] at h1; exact h1.symm
          have ht_eq : t = r + g * (t / g) := by
            have := Nat.div_add_mod t g; omega
          have h1 : (r + g * (t / g)) % (g * v) = r + g * ((t / g) % v) := by
            have hdiv := Nat.div_add_mod (t / g) v
            have hEq : r + g * (t / g) = (g * v) * ((t / g) / v) + (r + g * ((t / g) % v)) := by
              calc r + g * (t / g) = r + g * (v * ((t / g) / v) + (t / g) % v) := by rw [hdiv]
                _ = (g * v) * ((t / g) / v) + (r + g * ((t / g) % v)) := by ring
            rw [hEq, Nat.mul_add_mod, Nat.mod_eq_of_lt]
            have hlt : (t / g) % v < v := Nat.mod_lt _ (by omega)
            nlinarith
          have h2 : r + g * ((t / g) % v) = j := by
            rw [← h1, ← ht_eq, hge, ht.2]
          have hj_eq : j = r + g * b0 := by
            dsimp only [r, b0]; have := Nat.div_add_mod j g; omega
          have : g * ((t / g) % v) = g * b0 := by omega
          exact Nat.eq_of_mul_eq_mul_left (by omega) this
      · have ht_mod_g : t % g = r := by
          have h1 : (t % e) % g = t % g := Nat.mod_mod_of_dvd t (Nat.gcd_dvd_right d e)
          rw [ht.2] at h1; exact h1.symm
        dsimp only
        have := Nat.div_add_mod t g; omega
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs
      have hlt : r + g * s < d + e - g := by
        rw [hbound]
        have : r + g * s < g * (s + 1) := by nlinarith
        exact lt_of_lt_of_le this (Nat.mul_le_mul_left g hs.1)
      unfold couplingWeight
      simp only [g, hlt, ↓reduceIte]
      have hdiv : (r + g * s) / g = s := by
        rw [add_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, add_zero]
      rw [hdiv]
  rw [hbij, ← Finset.sum_div, sum_ovWeight_mod_right hcop hu hv hb0]
  have hgeQ : (g : ℚ) * (v : ℚ) = (e : ℚ) := by exact_mod_cast hge
  have hg0 : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hv0 : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← hgeQ]
  field_simp

/-- Total weight sums to `1`. -/
theorem couplingWeight_sum {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    ∑ t ∈ Finset.range (d + e - Nat.gcd d e), couplingWeight d e t = 1 := by
  have hpart : ∑ t ∈ Finset.range (d + e - Nat.gcd d e), couplingWeight d e t =
      ∑ i ∈ Finset.range d,
        ∑ t ∈ (Finset.range (d + e - Nat.gcd d e)).filter (· % d = i), couplingWeight d e t := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ℕ => t % d)]
    intro t _
    exact Finset.mem_range.mpr (Nat.mod_lt t (by omega))
  rw [hpart]
  have hcong : ∑ i ∈ Finset.range d,
      ∑ t ∈ (Finset.range (d + e - Nat.gcd d e)).filter (· % d = i), couplingWeight d e t =
      ∑ _i ∈ Finset.range d, (1 / (d : ℚ)) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact couplingWeight_marginal_left hd he (Finset.mem_range.mp hi)
  rw [hcong, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

/-- **Lemma 3(2):** If two periodic indicators of periods `d` and `e` agree on all short
    translates `0 ≤ t < d + e - gcd(d, e)`, then they agree for every `t : ℕ`. -/
theorem coupling_agree_all {α : Type*} {p : α → α} {x y : α} {d e : ℕ}
    (hd : 1 ≤ d) (he : 1 ≤ e)
    (hx : p^[d] x = x) (hy : p^[e] y = y)
    (S : α → Prop)
    (hshort : ∀ t < d + e - Nat.gcd d e, S (p^[t] x) ↔ S (p^[t] y)) :
    ∀ t : ℕ, S (p^[t] x) ↔ S (p^[t] y) := by
  set g := Nat.gcd d e
  set u := d / g
  set v := e / g
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left e (by omega)
  have hgd : g * u = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have hge : g * v = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hu : 1 ≤ u := by nlinarith
  have hv : 1 ≤ v := by nlinarith
  have hcop : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd (by omega)
  have hg_le : g ≤ d := Nat.gcd_le_left e (by omega)
  have hbound : d + e - g = g * (u + v - 1) := by
    have h1 : g * (u + v - 1) + g = g * u + g * v := by
      have : g * (u + v - 1) + g = g * ((u + v - 1) + 1) := by ring
      rw [this, show u + v - 1 + 1 = u + v by omega, mul_add]
    omega
  have hper_x : ∀ t : ℕ, p^[t] x = p^[t % d] x := by
    intro t
    conv_lhs => rw [← Nat.div_add_mod t d]
    rw [add_comm, Function.iterate_add_apply]
    have : ∀ q, p^[d * q] x = x := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hx, ih]
    rw [this]
  have hper_y : ∀ t : ℕ, p^[t] y = p^[t % e] y := by
    intro t
    conv_lhs => rw [← Nat.div_add_mod t e]
    rw [add_comm, Function.iterate_add_apply]
    have : ∀ q, p^[e * q] y = y := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, hy, ih]
    rw [this]
  -- Fix `r = t % g` and show constancy on residue class `r`
  intro t
  set r := t % g
  have hr : r < g := Nat.mod_lt t (by omega)
  let fL : ℕ → Prop := fun i => S (p^[r + g * (((((i + 1 : ℕ) : ℤ) * v - 1) % (u : ℤ)).toNat)] x)
  let fR : ℕ → Prop := fun k => S (p^[r + g * (((-(k : ℤ) * u - 1) % (v : ℤ)).toNat)] y)
  -- On every overlapping pair `(i, k)`, `fL i ↔ fR k`
  have hover : ∀ i < u, ∀ k < v, 0 < overlapLen u v i k → (fL i ↔ fR k) := by
    intro i _ k _ hov
    have hsh := (overlapLen_pos_iff_shiftInt u v i k hu hv).mp hov
    set s : ℕ := (shiftInt u v i k).toNat
    have hs_eq : (s : ℤ) = shiftInt u v i k := by omega
    have hs_lt : s < u + v - 1 := by omega
    have hlt : r + g * s < d + e - g := by
      rw [hbound]
      have : r + g * s < g * (s + 1) := by nlinarith
      exact lt_of_lt_of_le this (Nat.mul_le_mul_left g hs_lt)
    have hagree := hshort (r + g * s) hlt
    have hmod_u : s % u = (((((i + 1 : ℕ) : ℤ) * v - 1) % (u : ℤ))).toNat := by
      have h1 : ((s % u : ℕ) : ℤ) = (s : ℤ) % (u : ℤ) := by norm_cast
      rw [hs_eq, shiftInt_mod_u u v i k hu] at h1
      have hnn : 0 ≤ (((i + 1 : ℕ) : ℤ) * v - 1) % (u : ℤ) := Int.emod_nonneg _ (by omega)
      omega
    have hmod_v : s % v = (((-(k : ℤ) * u - 1) % (v : ℤ))).toNat := by
      have h1 : ((s % v : ℕ) : ℤ) = (s : ℤ) % (v : ℤ) := by norm_cast
      rw [hs_eq, shiftInt_mod_v u v i k hv] at h1
      have hnn : 0 ≤ (-(k : ℤ) * u - 1) % (v : ℤ) := Int.emod_nonneg _ (by omega)
      omega
    have hx_eq : p^[r + g * s] x = p^[r + g * (s % u)] x := by
      rw [hper_x (r + g * s), hper_x (r + g * (s % u))]
      congr 1
      rw [← hgd]
      have hdiv := Nat.div_add_mod s u
      have hEq : r + g * s = (g * u) * (s / u) + (r + g * (s % u)) := by
        calc r + g * s = r + g * (u * (s / u) + s % u) := by rw [hdiv]
          _ = (g * u) * (s / u) + (r + g * (s % u)) := by ring
      rw [hEq, Nat.mul_add_mod]
    have hy_eq : p^[r + g * s] y = p^[r + g * (s % v)] y := by
      rw [hper_y (r + g * s), hper_y (r + g * (s % v))]
      congr 1
      rw [← hge]
      have hdiv := Nat.div_add_mod s v
      have hEq : r + g * s = (g * v) * (s / v) + (r + g * (s % v)) := by
        calc r + g * s = r + g * (v * (s / v) + s % v) := by rw [hdiv]
          _ = (g * v) * (s / v) + (r + g * (s % v)) := by ring
      rw [hEq, Nat.mul_add_mod]
    simpa only [fL, fR, ← hmod_u, ← hmod_v, ← hx_eq, ← hy_eq] using hagree
  -- Sweep induction: `fL (x / v) ↔ fL 0` and `fR (x / u) ↔ fL 0` for all `x < u * v`
  have hsweep : ∀ z < u * v, (fL (z / v) ↔ fL 0) ∧ (fR (z / u) ↔ fL 0) := by
    intro z
    induction z with
    | zero =>
      intro _
      have hov0 : 0 < overlapLen u v 0 0 := by
        rw [overlapLen_pos_iff]; simp; exact ⟨by omega, by omega⟩
      have h0 := hover 0 (by omega) 0 (by omega) hov0
      simp only [Nat.zero_div, iff_self, true_and]
      exact h0.symm
    | succ z ih =>
      intro hz
      obtain ⟨ihL, ihR⟩ := ih (by omega)
      have hi : (z + 1) / v < u := Nat.div_lt_of_lt_mul (by linarith)
      have hk : (z + 1) / u < v := Nat.div_lt_of_lt_mul (by linarith)
      have hov : 0 < overlapLen u v ((z + 1) / v) ((z + 1) / u) := by
        rw [overlapLen_eq_card_filter u v _ _ hi hk]
        exact Finset.card_pos.mpr ⟨z + 1, by simp [hz]⟩
      have hcur := hover _ hi _ hk hov
      rcases sweep_step hcop hu hv hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact ⟨ihL, ihR⟩
      · have hR : fR ((z + 1) / u) ↔ fL 0 := by rw [h2]; exact ihR
        exact ⟨hcur.trans hR, hR⟩
      · have hL : fL ((z + 1) / v) ↔ fL 0 := by rw [h1]; exact ihL
        exact ⟨hL, hcur.symm.trans hL⟩
  -- Deduce `fL i ↔ fL 0` for all `i < u` and `fR k ↔ fL 0` for all `k < v`
  have hL_all : ∀ i < u, fL i ↔ fL 0 := by
    intro i hi
    have hz : i * v < u * v := Nat.mul_lt_mul_of_pos_right hi (by omega)
    have hdiv : (i * v) / v = i := Nat.mul_div_cancel i (by omega)
    simpa [hdiv] using (hsweep (i * v) hz).1
  have hR_all : ∀ k < v, fR k ↔ fL 0 := by
    intro k hk
    have hz : k * u < u * v := by nlinarith
    have hdiv : (k * u) / u = k := Nat.mul_div_cancel k (by omega)
    simpa [hdiv] using (hsweep (k * u) hz).2
  -- Apply to `t = r + g * (t / g)`
  set a0 := (t / g) % u
  set b0 := (t / g) % v
  obtain ⟨i0, ⟨hi0, hEqL⟩, _⟩ := exists_unique_left_residue hcop hu hv (Nat.mod_lt (t / g) (by omega))
  obtain ⟨k0, ⟨hk0, hEqR⟩, _⟩ := exists_unique_right_residue hcop hu hv (Nat.mod_lt (t / g) (by omega))
  have hL_t : S (p^[t] x) ↔ fL i0 := by
    have ht_eq : t = r + g * (t / g) := by have := Nat.div_add_mod t g; omega
    have hx_eq : p^[t] x = p^[r + g * a0] x := by
      rw [ht_eq, hper_x (r + g * (t / g)), hper_x (r + g * a0)]
      congr 1
      rw [← hgd]
      have hdiv := Nat.div_add_mod (t / g) u
      have hEq : r + g * (t / g) = (g * u) * ((t / g) / u) + (r + g * a0) := by
        calc r + g * (t / g) = r + g * (u * ((t / g) / u) + a0) := by rw [hdiv]
          _ = (g * u) * ((t / g) / u) + (r + g * a0) := by ring
      rw [hEq, Nat.mul_add_mod]
    have htoNat : (((((i0 + 1 : ℕ) : ℤ) * v - 1) % (u : ℤ))).toNat = a0 := by
      rw [hEqL, Int.toNat_natCast]
    simp only [fL, htoNat, hx_eq]
  have hR_t : S (p^[t] y) ↔ fR k0 := by
    have ht_eq : t = r + g * (t / g) := by have := Nat.div_add_mod t g; omega
    have hy_eq : p^[t] y = p^[r + g * b0] y := by
      rw [ht_eq, hper_y (r + g * (t / g)), hper_y (r + g * b0)]
      congr 1
      rw [← hge]
      have hdiv := Nat.div_add_mod (t / g) v
      have hEq : r + g * (t / g) = (g * v) * ((t / g) / v) + (r + g * b0) := by
        calc r + g * (t / g) = r + g * (v * ((t / g) / v) + b0) := by rw [hdiv]
          _ = (g * v) * ((t / g) / v) + (r + g * b0) := by ring
      rw [hEq, Nat.mul_add_mod]
    have htoNat : (((-(k0 : ℤ) * u - 1) % (v : ℤ))).toNat = b0 := by
      rw [hEqR, Int.toNat_natCast]
    simp only [fR, htoNat, hy_eq]
  exact hL_t.trans ((hL_all i0 hi0).trans ((hR_all k0 hk0).symm.trans hR_t.symm))

end InfoTheory.PaperProofs.CernyIdempotentFourStateSupport.Coupling
