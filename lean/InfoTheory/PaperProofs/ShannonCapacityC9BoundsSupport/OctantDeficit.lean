import InfoTheory.Known.ZeroError
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Universal Octant-Clique Deficit Inequality (Theorem 4)

Computer-free algebraic proof of Theorem 4 (`thm:octant`) for the entire infinite family
`C_{2^d + 1}^{⊠ (d * k)}` (`d ≥ 2`, `k ≥ 1`):

* `octantPlane_isIndepSet` and `octantPlane_card`: the linear plane
  `P^{(d)} = {x ∈ ZMod (2^d+1)^d : ∑ i, 2^i * x i = 0}` is an independent set of size
  `(2^d + 1)^(d - 1)`.
* `octant_covering_multiplicity`: every outsider `w ∉ P^{(d)}` lies in `K₁(u, ε)` for
  exactly `2^d - 1` pairs `(u, ε) ∈ P^{(d)} × (Fin d → Bool)`.
* `octant_clique_deficit`: for any product `Q = B₁ × ⋯ × B_k` of planes equivalent to `P^{(d)}`
  under `Aut(C_n^{⊠ d})` and any unrestricted independent set `S`,
  `∑ w ∈ S \ Q, ((2^d - 1 : ℝ) / (2^d : ℝ)) ^ |I(w)| ≤ |Q \ S|`.
* `octant_two_block_projection`: for any independent set `X₂ ⊆ (C_n^{⊠ d} \ P^{(d)})^2`,
  `(|X₂| : ℝ) ≤ ((2^d : ℝ) / (2^d - 1 : ℝ)) * ∑ u ∈ P^{(d)}, (a₁^{(d)}(d_u) : ℝ)`.
-/

open scoped BigOperators

namespace InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.OctantDeficit

open InfoTheory InfoTheory.Known

/-! ## Binary representation of `Fin d → Bool` -/

/-- Natural number value of a `d`-bit vector `c : Fin d → Bool`. -/
def natOfBits {d : ℕ} (c : Fin d → Bool) : ℕ :=
  ∑ i : Fin d, if c i then 2 ^ i.val else 0

lemma natOfBits_lt {d : ℕ} (c : Fin d → Bool) : natOfBits c < 2 ^ d := by
  induction d with
  | zero => simp [natOfBits]
  | succ d ih =>
    unfold natOfBits
    rw [Fin.sum_univ_castSucc]
    have h1 : (∑ i : Fin d, if c i.castSucc then 2 ^ i.val else 0) < 2 ^ d :=
      ih (fun i => c i.castSucc)
    have h2 : (if c (Fin.last d) then 2 ^ d else 0) ≤ 2 ^ d := by
      split_ifs <;> omega
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

lemma natOfBits_injective (d : ℕ) : Function.Injective (@natOfBits d) := by
  induction d with
  | zero =>
    intro a b _
    funext i
    exact Fin.elim0 i
  | succ d ih =>
    intro a b h
    unfold natOfBits at h
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
    have ha : (∑ i : Fin d, if a i.castSucc then 2 ^ i.val else 0) < 2 ^ d :=
      natOfBits_lt (fun i => a i.castSucc)
    have hb : (∑ i : Fin d, if b i.castSucc then 2 ^ i.val else 0) < 2 ^ d :=
      natOfBits_lt (fun i => b i.castSucc)
    simp only [Fin.val_castSucc, Fin.val_last] at h
    have hlast : a (Fin.last d) = b (Fin.last d) := by
      cases h1 : a (Fin.last d) <;> cases h2 : b (Fin.last d) <;> simp_all; all_goals omega
    have hrest : (fun i : Fin d => a i.castSucc) = (fun i : Fin d => b i.castSucc) := by
      apply ih
      unfold natOfBits
      dsimp only
      rw [hlast] at h
      omega
    funext i
    refine Fin.lastCases hlast (fun j => congrFun hrest j) i

/-- Bijection between `Fin d → Bool` and `Fin (2 ^ d)`. -/
noncomputable def bitsEquivFin (d : ℕ) : (Fin d → Bool) ≃ Fin (2 ^ d) :=
  Equiv.ofBijective (fun c => ⟨natOfBits c, natOfBits_lt c⟩) <| by
    have hinj : Function.Injective (fun c : Fin d → Bool => (⟨natOfBits c, natOfBits_lt c⟩ : Fin (2 ^ d))) := by
      intro a b h
      exact natOfBits_injective d (congrArg Fin.val h)
    exact (Fintype.bijective_iff_injective_and_card _).2
      ⟨hinj, by simp [Fintype.card_bool, Fintype.card_fin]⟩

/-! ## Syndrome and linear plane `P^{(d)}` in `C_{2^d + 1}^{⊠ d}` -/

/-- The modulus `n = 2^d + 1`. -/
abbrev octMod (d : ℕ) : ℕ := 2 ^ d + 1

instance octMod_neZero (d : ℕ) : NeZero (octMod d) := ⟨by positivity⟩

/-- The single-block graph `C_{2^d + 1}^{⊠ d}`. -/
abbrev blockGraph (d : ℕ) : SimpleGraph (Fin d → ZMod (octMod d)) :=
  strongPower (cycleGraph (octMod d)) d

/-- The syndrome `σ_d(x) = ∑_{i=0}^{d-1} 2^i x_i (mod 2^d + 1)`. -/
def syndrome {d : ℕ} (x : Fin d → ZMod (octMod d)) : ZMod (octMod d) :=
  ∑ i : Fin d, ((2 ^ i.val : ℕ) : ZMod (octMod d)) * x i

lemma syndrome_add {d : ℕ} (x y : Fin d → ZMod (octMod d)) :
    syndrome (x + y) = syndrome x + syndrome y := by
  simp only [syndrome, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma syndrome_sub {d : ℕ} (x y : Fin d → ZMod (octMod d)) :
    syndrome (x - y) = syndrome x - syndrome y := by
  simp only [syndrome, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The reference maximum linear plane `P^{(d)}`. -/
def octantPlane (d : ℕ) : Finset (Fin d → ZMod (octMod d)) :=
  Finset.univ.filter fun x => syndrome x = 0

lemma mem_octantPlane {d : ℕ} {x : Fin d → ZMod (octMod d)} :
    x ∈ octantPlane d ↔ syndrome x = 0 := by
  simp [octantPlane]

/-- Confusability in `C_n`: `a - b ∈ {-1, 0, 1}`. -/
lemma cycleGraph_confusable_iff {n : ℕ} {a b : ZMod n} :
    (a = b ∨ (cycleGraph n).Adj a b) ↔ (a - b = 0 ∨ a - b = 1 ∨ a - b = -1) := by
  constructor
  · rintro (rfl | ⟨_, h | h⟩)
    · exact Or.inl (sub_self a)
    · exact Or.inr (Or.inl h)
    · right; right
      calc a - b = -(b - a) := (neg_sub b a).symm
        _ = -1 := by rw [h]
  · rintro (h | h | h)
    · exact Or.inl (sub_eq_zero.mp h)
    · by_cases hab : a = b
      · exact Or.inl hab
      · exact Or.inr ⟨hab, Or.inl h⟩
    · by_cases hab : a = b
      · exact Or.inl hab
      · refine Or.inr ⟨hab, Or.inr ?_⟩
        calc b - a = -(a - b) := (neg_sub a b).symm
          _ = -(-1) := by rw [h]
          _ = 1 := neg_neg 1

/-- Any `c : Fin d → ℤ` with `c i ∈ {-1, 0, 1}` and `∑ 2^i c_i ≡ 0 (mod 2^d + 1)` is `0`. -/
lemma ternary_syndrome_zero {d : ℕ} (c : Fin d → ℤ)
    (hc : ∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1)
    (hmod : ((∑ i : Fin d, (2 : ℤ) ^ i.val * c i : ℤ) : ZMod (octMod d)) = 0) :
    ∀ i, c i = 0 := by
  have habs_le : ∀ m : ℕ, ∀ f : Fin m → ℤ, (∀ i, |f i| ≤ 1) →
      |∑ i : Fin m, (2 : ℤ) ^ i.val * f i| ≤ (2 : ℤ) ^ m - 1 := by
    intro m
    induction m with
    | zero => intro f _; simp
    | succ m ih =>
      intro f hf
      rw [Fin.sum_univ_castSucc]
      have h1 := ih (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 : |(2 : ℤ) ^ m * f (Fin.last m)| ≤ (2 : ℤ) ^ m := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (hf (Fin.last m))
      calc |(∑ i : Fin m, (2 : ℤ) ^ i.val * f i.castSucc) + (2 : ℤ) ^ m * f (Fin.last m)|
          ≤ |∑ i : Fin m, (2 : ℤ) ^ i.val * f i.castSucc| + |(2 : ℤ) ^ m * f (Fin.last m)| :=
            abs_add_le _ _
        _ ≤ ((2 : ℤ) ^ m - 1) + (2 : ℤ) ^ m := add_le_add h1 h2
        _ = (2 : ℤ) ^ (m + 1) - 1 := by ring
  have hci : ∀ i, |c i| ≤ 1 := fun i => by
    rcases hc i with h | h | h <;> simp [h]
  have hbound : |∑ i : Fin d, (2 : ℤ) ^ i.val * c i| ≤ (2 : ℤ) ^ d - 1 :=
    habs_le d c hci
  have hdvd : ((octMod d : ℕ) : ℤ) ∣ ∑ i : Fin d, (2 : ℤ) ^ i.val * c i :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hmod
  have hsum_zero : ∑ i : Fin d, (2 : ℤ) ^ i.val * c i = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    have hn : ((octMod d : ℕ) : ℤ) = (2 : ℤ) ^ d + 1 := by simp [octMod]
    rw [hn] at hq
    rw [hq, abs_mul, abs_of_nonneg (by positivity)] at hbound
    have hq0 : q = 0 := by
      by_contra hqne
      have h1 : 1 ≤ |q| := Int.one_le_abs hqne
      have h2 : (2 : ℤ) ^ d + 1 ≤ ((2 : ℤ) ^ d + 1) * |q| :=
        le_mul_of_one_le_right (by positivity) h1
      omega
    simp [hq, hq0]
  -- Now prove `c i = 0` by induction on `d` using parity
  clear hmod hbound hdvd
  induction d with
  | zero => intro i; exact Fin.elim0 i
  | succ d ih =>
    rw [Fin.sum_univ_succ] at hsum_zero
    have h0_even : (2 : ℤ) ∣ c 0 := by
      have hrest : (2 : ℤ) ∣ ∑ i : Fin d, (2 : ℤ) ^ (i.val + 1) * c i.succ := by
        refine Finset.dvd_sum fun i _ => ?_
        rw [pow_succ']
        exact dvd_mul_of_dvd_left (dvd_mul_right 2 _) _
      have : c 0 = -(∑ i : Fin d, (2 : ℤ) ^ (i.val + 1) * c i.succ) := by
        simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ] at hsum_zero
        linarith
      rw [this]
      exact dvd_neg.mpr hrest
    have hc0 : c 0 = 0 := by
      rcases hc 0 with h | h | h
      · exact h
      · rw [h] at h0_even; norm_num at h0_even
      · rw [h] at h0_even; norm_num at h0_even
    simp only [Fin.val_zero, pow_zero, one_mul, hc0, zero_add] at hsum_zero
    have hsum_tail : ∑ i : Fin d, (2 : ℤ) ^ i.val * c i.succ = 0 := by
      have h2 : (2 : ℤ) * ∑ i : Fin d, (2 : ℤ) ^ i.val * c i.succ = 0 := by
        rw [Finset.mul_sum]
        convert hsum_zero using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [pow_succ', mul_assoc]
      exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
    intro i
    refine Fin.cases hc0 (fun j => ih (fun k => c k.succ) (fun k => hc k.succ) (fun k => hci k.succ) hsum_tail j) i

/-- `P^{(d)}` is an independent set in `C_{2^d + 1}^{⊠ d}`. -/
theorem octantPlane_isIndepSet (d : ℕ) : IsIndepSet (blockGraph d) (octantPlane d) := by
  intro x hx y hy ⟨hne, hconf⟩
  rw [mem_octantPlane] at hx hy
  have hsub : syndrome (x - y) = 0 := by rw [syndrome_sub, hx, hy, sub_self]
  have hdiff : ∀ i : Fin d, x i - y i = 0 ∨ x i - y i = 1 ∨ x i - y i = -1 := fun i =>
    cycleGraph_confusable_iff.mp (hconf i)
  let c : Fin d → ℤ := fun i =>
    if x i - y i = 0 then 0 else if x i - y i = 1 then 1 else -1
  have hc_val : ∀ i, (c i : ZMod (octMod d)) = x i - y i := fun i => by
    dsimp [c]
    by_cases h0 : x i - y i = 0
    · rw [if_pos h0, h0]; simp
    · by_cases h1 : x i - y i = 1
      · rw [if_neg h0, if_pos h1, h1]; simp
      · rcases hdiff i with h | h | h
        · exact absurd h h0
        · exact absurd h h1
        · rw [if_neg h0, if_neg h1, h]; simp
  have hc_set : ∀ i, c i = 0 ∨ c i = 1 ∨ c i = -1 := fun i => by
    dsimp [c]; split_ifs <;> simp
  have hmod : ((∑ i : Fin d, (2 : ℤ) ^ i.val * c i : ℤ) : ZMod (octMod d)) = 0 := by
    push_cast
    convert hsub using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hc_val i]
    simp
  have hc0 := ternary_syndrome_zero c hc_set hmod
  apply hne
  funext i
  have := hc_val i
  rw [hc0 i, Int.cast_zero] at this
  exact sub_eq_zero.mp this.symm

/-- `|P^{(d)}| = (2^d + 1)^{d - 1}` for all `d ≥ 1`. -/
theorem octantPlane_card {d : ℕ} (hd : 1 ≤ d) :
    (octantPlane d).card = (octMod d) ^ (d - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  -- Bijection `(Fin m → ZMod n) ≃ octantPlane (m + 1)` by solving for coordinate `0`
  let f : (Fin m → ZMod (octMod (m + 1))) → (Fin (m + 1) → ZMod (octMod (m + 1))) :=
    fun y => Fin.cons (-(∑ i : Fin m, ((2 ^ (i.val + 1) : ℕ) : ZMod (octMod (m + 1))) * y i)) y
  have hf_mem : ∀ y, f y ∈ octantPlane (m + 1) := fun y => by
    rw [mem_octantPlane, syndrome, Fin.sum_univ_succ]
    simp [f]
  have hf_inj : Function.Injective f := fun y₁ y₂ h => by
    funext i
    have := congrFun h i.succ
    simpa [f] using this
  have hEq : octantPlane (m + 1) = Finset.univ.image f := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      rw [mem_octantPlane, syndrome, Fin.sum_univ_succ] at hx
      refine ⟨fun i => x i.succ, ?_⟩
      funext j
      refine Fin.cases ?_ (fun i => by simp [f]) j
      simp only [f, Fin.cons_zero]
      simp only [Fin.val_zero, pow_zero, Nat.cast_one, one_mul, Fin.val_succ] at hx
      exact (eq_neg_of_add_eq_zero_left hx).symm
    · rintro ⟨y, rfl⟩
      exact hf_mem y
  rw [hEq, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
    ZMod.card, Fintype.card_fin]

/-! ## Single-block octant cliques and uniform covering multiplicity `2^d - 1` -/

/-- Sign value in `ZMod (2^d + 1)`: `true ↦ 1`, `false ↦ -1`. -/
def signVal {d : ℕ} (b : Bool) : ZMod (octMod d) :=
  if b then 1 else -1

/-- Offset vector determined by sign tuple `ε` and bit vector `c`. -/
def octOffset {d : ℕ} (ε c : Fin d → Bool) : Fin d → ZMod (octMod d) :=
  fun i => if c i then signVal (ε i) else 0

/-- Single-block octant clique `K₁(u, ε) = u + ∏_i {0, ε_i}`. -/
def octantClique1 {d : ℕ} (u : Fin d → ZMod (octMod d)) (ε : Fin d → Bool) :
    Finset (Fin d → ZMod (octMod d)) :=
  Finset.univ.image fun c : Fin d → Bool => u + octOffset ε c

lemma mem_octantClique1 {d : ℕ} {u w : Fin d → ZMod (octMod d)} {ε : Fin d → Bool} :
    w ∈ octantClique1 u ε ↔ ∃ c : Fin d → Bool, w = u + octOffset ε c := by
  simp [octantClique1, eq_comm]

/-- Any two points in `K₁(u, ε)` are confusable in `C_{2^d+1}^{⊠ d}` (it is a clique). -/
lemma octantClique1_confusable {d : ℕ} {u v w : Fin d → ZMod (octMod d)} {ε : Fin d → Bool}
    (hv : v ∈ octantClique1 u ε) (hw : w ∈ octantClique1 u ε) :
    v = w ∨ (blockGraph d).Adj v w := by
  by_cases hvw : v = w
  · exact Or.inl hvw
  · refine Or.inr ⟨hvw, fun i => ?_⟩
    rw [mem_octantClique1] at hv hw
    obtain ⟨c₁, rfl⟩ := hv
    obtain ⟨c₂, rfl⟩ := hw
    rw [cycleGraph_confusable_iff]
    simp only [Pi.add_apply, add_sub_add_left_eq_sub, octOffset, signVal]
    cases c₁ i <;> cases c₂ i <;> cases ε i <;> simp

/-- In particular, `u ∈ K₁(u, ε)`, so any `w ∈ K₁(u, ε)` is confusable with `u`. -/
lemma self_mem_octantClique1 {d : ℕ} (u : Fin d → ZMod (octMod d)) (ε : Fin d → Bool) :
    u ∈ octantClique1 u ε := by
  rw [mem_octantClique1]
  refine ⟨fun _ => false, ?_⟩
  funext i; simp [octOffset]

/-- `M(ε) = ∑_{i : ε_i = false} 2^i`. -/
def negWeight {d : ℕ} (ε : Fin d → Bool) : ℕ :=
  natOfBits (fun i => !ε i)

/-- The shifted bit vector `c'_i = if ε_i then c_i else !c_i`. -/
def shiftBits {d : ℕ} (ε c : Fin d → Bool) : Fin d → Bool :=
  fun i => if ε i then c i else !c i

lemma shiftBits_involutive {d : ℕ} (ε : Fin d → Bool) :
    Function.Involutive (shiftBits ε) := by
  intro c; funext i; simp [shiftBits]; cases ε i <;> simp

/-- Key algebraic identity: `σ_d(octOffset ε c) = natOfBits (shiftBits ε c) - M(ε)` in `ZMod (2^d+1)`. -/
lemma syndrome_octOffset {d : ℕ} (ε c : Fin d → Bool) :
    syndrome (octOffset ε c) =
      (natOfBits (shiftBits ε c) : ZMod (octMod d)) - (negWeight ε : ZMod (octMod d)) := by
  unfold syndrome negWeight natOfBits
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [octOffset, signVal, shiftBits]
  by_cases hε : ε i = true <;> by_cases hc : c i = true <;> simp [hε, hc]

/-- The single residue missed by `σ_d(octOffset ε ·)`: `r_miss(ε) = -(1 + M(ε))`. -/
def missedResidue {d : ℕ} (ε : Fin d → Bool) : ZMod (octMod d) :=
  -((1 + negWeight ε : ℕ) : ZMod (octMod d))

lemma missedResidue_ne_zero {d : ℕ} (ε : Fin d → Bool) : missedResidue ε ≠ 0 := by
  unfold missedResidue
  rw [neg_ne_zero, Ne, ZMod.natCast_eq_zero_iff]
  have hlt : negWeight ε < 2 ^ d := natOfBits_lt _
  intro hdvd
  have hle := Nat.le_of_dvd (by omega) hdvd
  unfold octMod at hle
  omega

lemma missedResidue_injective (d : ℕ) : Function.Injective (@missedResidue d) := by
  intro ε₁ ε₂ h
  unfold missedResidue at h
  have hneg := neg_inj.mp h
  have h1 : 1 + negWeight ε₁ < octMod d := by
    have := natOfBits_lt (fun i => !ε₁ i); unfold octMod negWeight; omega
  have h2 : 1 + negWeight ε₂ < octMod d := by
    have := natOfBits_lt (fun i => !ε₂ i); unfold octMod negWeight; omega
  have hval : (1 + negWeight ε₁) % octMod d = (1 + negWeight ε₂) % octMod d := by
    have h1' := ZMod.val_natCast (n := octMod d) (1 + negWeight ε₁)
    have h2' := ZMod.val_natCast (n := octMod d) (1 + negWeight ε₂)
    rw [← h1', ← h2', hneg]
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
  unfold negWeight at hval
  have heq : (fun i => !ε₁ i) = (fun i => !ε₂ i) :=
    natOfBits_injective d (by omega)
  funext i
  have := congrFun heq i
  cases hε1 : ε₁ i <;> cases hε2 : ε₂ i <;> simp_all

/-- For fixed `ε`, `c ↦ σ_d(octOffset ε c)` is injective on `Fin d → Bool`. -/
lemma syndrome_octOffset_injective {d : ℕ} (ε : Fin d → Bool) :
    Function.Injective (fun c : Fin d → Bool => syndrome (octOffset ε c)) := by
  intro c₁ c₂ h
  dsimp only at h
  rw [syndrome_octOffset, syndrome_octOffset] at h
  have hnat := sub_left_inj.mp h
  have h1 : natOfBits (shiftBits ε c₁) < octMod d := by
    have := natOfBits_lt (shiftBits ε c₁); unfold octMod; omega
  have h2 : natOfBits (shiftBits ε c₂) < octMod d := by
    have := natOfBits_lt (shiftBits ε c₂); unfold octMod; omega
  have hval : natOfBits (shiftBits ε c₁) % octMod d = natOfBits (shiftBits ε c₂) % octMod d := by
    simpa [ZMod.val_natCast] using congrArg ZMod.val hnat
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
  have hsh := natOfBits_injective d hval
  exact (shiftBits_involutive ε).injective hsh

/-- `missedResidue ε` is never hit by `syndrome (octOffset ε c)`. -/
lemma syndrome_octOffset_ne_missedResidue {d : ℕ} (ε c : Fin d → Bool) :
    syndrome (octOffset ε c) ≠ missedResidue ε := by
  rw [syndrome_octOffset, missedResidue]
  intro h
  have h' : ((natOfBits (shiftBits ε c) + 1 : ℕ) : ZMod (octMod d)) = 0 := by
    push_cast at h ⊢
    linear_combination h
  rw [ZMod.natCast_eq_zero_iff] at h'
  have hlt : natOfBits (shiftBits ε c) < 2 ^ d := natOfBits_lt _
  have hle := Nat.le_of_dvd (by omega) h'
  unfold octMod at hle
  omega

/-- Every residue `s ≠ missedResidue ε` is uniquely attained by `syndrome (octOffset ε c)`. -/
lemma existsUnique_octOffset_of_ne_missed {d : ℕ} (ε : Fin d → Bool) {s : ZMod (octMod d)}
    (hs : s ≠ missedResidue ε) :
    ∃! c : Fin d → Bool, syndrome (octOffset ε c) = s := by
  have himg : (Finset.univ.image (fun c : Fin d → Bool => syndrome (octOffset ε c))) =
      Finset.univ.erase (missedResidue ε) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨c, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨syndrome_octOffset_ne_missedResidue ε c, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ (syndrome_octOffset_injective ε),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ZMod.card, octMod, Nat.add_sub_cancel]
  have hmem : s ∈ Finset.univ.image (fun c : Fin d → Bool => syndrome (octOffset ε c)) := by
    rw [himg]
    exact Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩
  rcases Finset.mem_image.mp hmem with ⟨c, _, hc⟩
  exact ⟨c, hc, fun c' hc' => syndrome_octOffset_injective ε (hc'.trans hc.symm)⟩

/-- Every nonzero residue `s : ZMod (2^d + 1)` equals `missedResidue ε` for a unique `ε`. -/
lemma existsUnique_missedResidue {d : ℕ} {s : ZMod (octMod d)} (hs : s ≠ 0) :
    ∃! ε : Fin d → Bool, missedResidue ε = s := by
  have himg : (Finset.univ.image (@missedResidue d)) = Finset.univ.erase 0 := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨ε, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨missedResidue_ne_zero ε, Finset.mem_univ _⟩
    · rw [Finset.card_image_of_injective _ (missedResidue_injective d),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, ZMod.card, octMod, Nat.add_sub_cancel]
  have hmem : s ∈ Finset.univ.image (@missedResidue d) := by
    rw [himg]
    exact Finset.mem_erase.mpr ⟨hs, Finset.mem_univ _⟩
  rcases Finset.mem_image.mp hmem with ⟨ε, _, hε⟩
  exact ⟨ε, hε, fun ε' hε' => missedResidue_injective d (hε'.trans hε.symm)⟩

/-- Uniform single-block covering multiplicity:
    every outsider `w ∉ P^{(d)}` belongs to `K₁(u, ε)` for exactly `2^d - 1` pairs
    `(u, ε) ∈ P^{(d)} × (Fin d → Bool)`. -/
theorem octant_covering_multiplicity {d : ℕ} {w : Fin d → ZMod (octMod d)}
    (hw : w ∉ octantPlane d) :
    ((octantPlane d ×ˢ (Finset.univ : Finset (Fin d → Bool))).filter
      (fun p => w ∈ octantClique1 p.1 p.2)).card = 2 ^ d - 1 := by
  have hsyn : syndrome w ≠ 0 := by
    simpa [mem_octantPlane] using hw
  obtain ⟨ε₀, hε₀, hε₀_uniq⟩ := existsUnique_missedResidue hsyn
  let S_ε : Finset (Fin d → Bool) := Finset.univ.erase ε₀
  have hcard_S : S_ε.card = 2 ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← hcard_S]
  refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
  · rintro ⟨u, ε⟩ hp
    simp only [Finset.mem_filter, Finset.mem_product, mem_octantPlane, Finset.mem_univ,
      and_true, mem_octantClique1] at hp
    rcases hp with ⟨hu, c, hwc⟩
    have hsc : syndrome (octOffset ε c) = syndrome w := by
      rw [hwc, syndrome_add, hu, zero_add]
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    rintro rfl
    exact syndrome_octOffset_ne_missedResidue ε c (hsc.trans hε₀.symm)
  · rintro ⟨u₁, ε₁⟩ hp₁ ⟨u₂, ε₂⟩ hp₂ (hε : ε₁ = ε₂)
    subst hε
    simp only [Finset.mem_filter, Finset.mem_product, mem_octantPlane, Finset.mem_univ,
      and_true, mem_octantClique1] at hp₁ hp₂
    rcases hp₁ with ⟨hu₁, c₁, hw₁⟩
    rcases hp₂ with ⟨hu₂, c₂, hw₂⟩
    have hsc₁ : syndrome (octOffset ε₁ c₁) = syndrome w := by
      rw [hw₁, syndrome_add, hu₁, zero_add]
    have hsc₂ : syndrome (octOffset ε₁ c₂) = syndrome w := by
      rw [hw₂, syndrome_add, hu₂, zero_add]
    have hc : c₁ = c₂ := syndrome_octOffset_injective ε₁ (hsc₁.trans hsc₂.symm)
    subst hc
    have hu : u₁ = u₂ := by
      have : u₁ + octOffset ε₁ c₁ = u₂ + octOffset ε₁ c₁ := hw₁.symm.trans hw₂
      exact add_right_cancel this
    exact Prod.ext hu rfl
  · intro ε hε
    have hne : syndrome w ≠ missedResidue ε := by
      intro heq
      exact (Finset.mem_erase.mp hε).1 (hε₀_uniq ε heq.symm)
    obtain ⟨c, hc, _⟩ := existsUnique_octOffset_of_ne_missed ε hne
    refine ⟨(w - octOffset ε c, ε), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, mem_octantPlane, Finset.mem_univ,
      and_true, mem_octantClique1]
    refine ⟨?_, c, ?_⟩
    · rw [syndrome_sub, hc, sub_self]
    · exact (sub_add_cancel w (octOffset ε c)).symm

/-- For an insider `w ∈ P^{(d)}`, `w ∈ K₁(u, ε)` with `u ∈ P^{(d)}` forces `u = w`
    (so there are exactly `2^d` pairs `(u, ε)`). -/
lemma octant_insider_multiplicity {d : ℕ} {w : Fin d → ZMod (octMod d)}
    (hw : w ∈ octantPlane d) :
    ((octantPlane d ×ˢ (Finset.univ : Finset (Fin d → Bool))).filter
      (fun p => w ∈ octantClique1 p.1 p.2)).card = 2 ^ d := by
  have hEq :
      ((octantPlane d ×ˢ (Finset.univ : Finset (Fin d → Bool))).filter
        (fun p => w ∈ octantClique1 p.1 p.2)) =
      Finset.univ.image (fun ε : Fin d → Bool => (w, ε)) := by
    ext ⟨u, ε⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
      Finset.mem_image, true_and, Prod.mk.injEq, exists_eq_right]
    constructor
    · rintro ⟨hu, hmem⟩
      have hconf := octantClique1_confusable (self_mem_octantClique1 u ε) hmem
      rcases hconf with rfl | hadj
      · rfl
      · exact False.elim (octantPlane_isIndepSet d u hu w hw hadj)
    · rintro rfl
      exact ⟨hw, self_mem_octantClique1 w ε⟩
  rw [hEq, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-! ## Multi-block product `Q = (P^{(d)})^k` and octant-clique deficit inequality -/

/-- The `k`-block graph `(C_{2^d+1}^{⊠ d})^{⊠ k}`. -/
abbrev prodBlockGraph (d k : ℕ) : SimpleGraph (Fin k → Fin d → ZMod (octMod d)) :=
  strongPower (blockGraph d) k

/-- Standard product code `Q_std = (P^{(d)})^k`. -/
def stdProdPlane (d k : ℕ) : Finset (Fin k → Fin d → ZMod (octMod d)) :=
  Finset.univ.filter fun u => ∀ r : Fin k, u r ∈ octantPlane d

/-- Outside-block index set `I_Q(w) = {r : w r ∉ B r}`. -/
def outsideBlocks {d k : ℕ} (B : Fin k → Finset (Fin d → ZMod (octMod d)))
    (w : Fin k → Fin d → ZMod (octMod d)) : Finset (Fin k) :=
  Finset.univ.filter fun r => w r ∉ B r

/-- Multi-block octant clique `K(u, ε) = ∏_r K₁(u r, ε r)`. -/
def octantClique {d k : ℕ} (u : Fin k → Fin d → ZMod (octMod d))
    (ε : Fin k → Fin d → Bool) : Finset (Fin k → Fin d → ZMod (octMod d)) :=
  Finset.univ.filter fun w => ∀ r : Fin k, w r ∈ octantClique1 (u r) (ε r)

lemma mem_octantClique {d k : ℕ} {u w : Fin k → Fin d → ZMod (octMod d)}
    {ε : Fin k → Fin d → Bool} :
    w ∈ octantClique u ε ↔ ∀ r : Fin k, w r ∈ octantClique1 (u r) (ε r) := by
  simp [octantClique]

/-- `K(u, ε)` is a clique in `prodBlockGraph d k`, so it contains at most 1 element of any
    independent set `S`. -/
lemma card_inter_octantClique_le_one {d k : ℕ}
    {S : Finset (Fin k → Fin d → ZMod (octMod d))}
    (hS : IsIndepSet (prodBlockGraph d k) S)
    (u : Fin k → Fin d → ZMod (octMod d)) (ε : Fin k → Fin d → Bool) :
    (S ∩ octantClique u ε).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro v hv w hw
  rw [Finset.mem_inter, mem_octantClique] at hv hw
  by_contra hne
  apply hS v hv.1 w hw.1
  exact ⟨hne, fun r => octantClique1_confusable (hv.2 r) (hw.2 r)⟩

/-- Any `w ∈ S \ Q_std` lying in `K(u, ε)` with `u ∈ Q_std` forces `u ∈ Q_std \ S`. -/
lemma anchor_mem_deleted {d k : ℕ}
    {S : Finset (Fin k → Fin d → ZMod (octMod d))}
    (hS : IsIndepSet (prodBlockGraph d k) S)
    {u w : Fin k → Fin d → ZMod (octMod d)} {ε : Fin k → Fin d → Bool}
    (hu : u ∈ stdProdPlane d k) (hw : w ∈ S \ stdProdPlane d k)
    (hmem : w ∈ octantClique u ε) :
    u ∈ stdProdPlane d k \ S := by
  rw [Finset.mem_sdiff] at hw ⊢
  refine ⟨hu, fun huS => ?_⟩
  have hne : u ≠ w := fun heq => hw.2 (heq ▸ hu)
  apply hS u huS w hw.1
  refine ⟨hne, fun r => octantClique1_confusable (self_mem_octantClique1 (u r) (ε r))
    ((mem_octantClique.mp hmem) r)⟩

/-- Counting pairs `(u, ε) ∈ Q_std × (Fin k → Fin d → Bool)` with `w ∈ K(u, ε)` factors across blocks. -/
lemma octant_multi_covering_count {d k : ℕ} (w : Fin k → Fin d → ZMod (octMod d)) :
    ((stdProdPlane d k ×ˢ (Finset.univ : Finset (Fin k → Fin d → Bool))).filter
      (fun p => w ∈ octantClique p.1 p.2)).card =
      (2 ^ d - 1) ^ (outsideBlocks (fun _ => octantPlane d) w).card *
      (2 ^ d) ^ (k - (outsideBlocks (fun _ => octantPlane d) w).card) := by
  let fiber : Fin k → Finset ((Fin d → ZMod (octMod d)) × (Fin d → Bool)) :=
    fun r => (octantPlane d ×ˢ (Finset.univ : Finset (Fin d → Bool))).filter
      (fun p => w r ∈ octantClique1 p.1 p.2)
  have hbij :
      ((stdProdPlane d k ×ˢ (Finset.univ : Finset (Fin k → Fin d → Bool))).filter
        (fun p => w ∈ octantClique p.1 p.2)).card =
      (Fintype.piFinset fiber).card := by
    refine Finset.card_bij
      (fun p _ => fun r => (p.1 r, p.2 r)) ?_ ?_ ?_
    · rintro ⟨u, ε⟩ hp
      simp only [Finset.mem_filter, Finset.mem_product, stdProdPlane, Finset.mem_univ,
        true_and, and_true, mem_octantClique] at hp
      rw [Fintype.mem_piFinset]
      intro r
      simp only [fiber, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
      exact ⟨hp.1 r, hp.2 r⟩
    · rintro ⟨u₁, ε₁⟩ _ ⟨u₂, ε₂⟩ _ h
      refine Prod.ext (funext fun r => ?_) (funext fun r => ?_)
      · exact congrArg Prod.fst (congrFun h r)
      · exact congrArg Prod.snd (congrFun h r)
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      refine ⟨(fun r => (f r).1, fun r => (f r).2), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, stdProdPlane, Finset.mem_univ,
        true_and, and_true, mem_octantClique]
      refine ⟨fun r => ?_, fun r => ?_⟩
      · exact (Finset.mem_product.mp (Finset.mem_filter.mp (hf r)).1).1
      · exact (Finset.mem_filter.mp (hf r)).2
  rw [hbij, Fintype.card_piFinset]
  let I := outsideBlocks (fun _ => octantPlane d) w
  have hsplit : (∏ r : Fin k, (fiber r).card) =
      (∏ r ∈ I, (fiber r).card) * (∏ r ∈ Finset.univ \ I, (fiber r).card) := by
    rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
  rw [hsplit]
  have h1 : ∏ r ∈ I, (fiber r).card = (2 ^ d - 1) ^ I.card := by
    rw [Finset.prod_eq_pow_card]
    intro r hr
    have hr' : w r ∉ octantPlane d := (Finset.mem_filter.mp hr).2
    exact octant_covering_multiplicity hr'
  have h2 : ∏ r ∈ Finset.univ \ I, (fiber r).card = (2 ^ d) ^ (k - I.card) := by
    have hcard : (Finset.univ \ I).card = k - I.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    rw [← hcard, Finset.prod_eq_pow_card]
    intro r hr
    have hr' : w r ∈ octantPlane d := by
      simp only [I, outsideBlocks, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter,
        true_and, not_not] at hr
      exact hr
    exact octant_insider_multiplicity hr'
  rw [h1, h2]

/-- Standard-plane version of Theorem 4(1) in exact natural numbers:
    `∑ w ∈ S \ Q_std, (2^d - 1)^|I(w)| * (2^d)^(k - |I(w)|) ≤ |Q_std \ S| * (2^d)^k`. -/
theorem octant_clique_deficit_std_nat (d k : ℕ)
    (S : Finset (Fin k → Fin d → ZMod (octMod d)))
    (hS : IsIndepSet (prodBlockGraph d k) S) :
    ∑ w ∈ S \ stdProdPlane d k,
      (2 ^ d - 1) ^ (outsideBlocks (fun _ => octantPlane d) w).card *
      (2 ^ d) ^ (k - (outsideBlocks (fun _ => octantPlane d) w).card) ≤
    (stdProdPlane d k \ S).card * (2 ^ d) ^ k := by
  let X := S \ stdProdPlane d k
  let D := stdProdPlane d k \ S
  let E := (Finset.univ : Finset (Fin k → Fin d → Bool))
  -- Double count pairs `(w, (u, ε))` with `w ∈ X`, `u ∈ D`, `w ∈ K(u, ε)`
  have hLHS :
      ∑ w ∈ X, (2 ^ d - 1) ^ (outsideBlocks (fun _ => octantPlane d) w).card *
        (2 ^ d) ^ (k - (outsideBlocks (fun _ => octantPlane d) w).card) =
      ∑ w ∈ X, ((D ×ˢ E).filter (fun p => w ∈ octantClique p.1 p.2)).card := by
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [← octant_multi_covering_count w]
    congr 1
    ext ⟨u, ε⟩
    simp only [Finset.mem_filter, Finset.mem_product, E, Finset.mem_univ, and_true, D]
    constructor
    · rintro ⟨hu, hmem⟩
      exact ⟨anchor_mem_deleted hS hu hw hmem, hmem⟩
    · rintro ⟨huD, hmem⟩
      exact ⟨(Finset.mem_sdiff.mp huD).1, hmem⟩
  rw [hLHS]
  have hswap :
      ∑ w ∈ X, ((D ×ˢ E).filter (fun p => w ∈ octantClique p.1 p.2)).card =
      ∑ p ∈ D ×ˢ E, (X.filter (fun w => w ∈ octantClique p.1 p.2)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  have hle :
      ∑ p ∈ D ×ˢ E, (X.filter (fun w => w ∈ octantClique p.1 p.2)).card ≤
      ∑ _p ∈ D ×ˢ E, 1 := by
    refine Finset.sum_le_sum fun p _ => ?_
    have hsub : X.filter (fun w => w ∈ octantClique p.1 p.2) ⊆ S ∩ octantClique p.1 p.2 := by
      intro w hw
      simp only [Finset.mem_filter, X, Finset.mem_sdiff, Finset.mem_inter] at hw ⊢
      exact ⟨hw.1.1, hw.2⟩
    exact (Finset.card_le_card hsub).trans (card_inter_octantClique_le_one hS p.1 p.2)
  refine hle.trans_eq ?_
  simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_product, E, D, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Standard-plane version of Theorem 4(1) in `ℝ`:
    `∑ w ∈ S \ Q_std, ((2^d - 1) / 2^d) ^ |I(w)| ≤ |Q_std \ S|`. -/
theorem octant_clique_deficit_std_real (d k : ℕ)
    (S : Finset (Fin k → Fin d → ZMod (octMod d)))
    (hS : IsIndepSet (prodBlockGraph d k) S) :
    ∑ w ∈ S \ stdProdPlane d k,
      (((2 ^ d - 1 : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) ^
        (outsideBlocks (fun _ => octantPlane d) w).card ≤
    ((stdProdPlane d k \ S).card : ℝ) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2kpos : (0 : ℝ) < ((2 : ℝ) ^ d) ^ k := by positivity
  rw [← mul_le_mul_iff_left₀ h2kpos, Finset.sum_mul]
  have hnat : ((∑ w ∈ S \ stdProdPlane d k,
      (2 ^ d - 1) ^ (outsideBlocks (fun _ => octantPlane d) w).card *
      (2 ^ d) ^ (k - (outsideBlocks (fun _ => octantPlane d) w).card) : ℕ) : ℝ) ≤
      (((stdProdPlane d k \ S).card * (2 ^ d) ^ k : ℕ) : ℝ) := by
    exact_mod_cast octant_clique_deficit_std_nat d k S hS
  simp only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnat
  refine le_trans (le_of_eq ?_) hnat
  refine Finset.sum_congr rfl fun w _ => ?_
  set i := (outsideBlocks (fun _ => octantPlane d) w).card
  have hi : i ≤ k := by
    simpa [Fintype.card_fin] using Finset.card_le_univ (outsideBlocks (fun _ => octantPlane d) w)
  have hpow : ((2 : ℝ) ^ d) ^ k = ((2 : ℝ) ^ d) ^ i * ((2 : ℝ) ^ d) ^ (k - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi]
  rw [Nat.cast_pow, Nat.cast_ofNat, div_pow, hpow]
  field_simp [ne_of_gt (pow_pos h2pos i)]

/-- General Theorem 4(1) (`thm:octant`): for any product `Q = ∏_r B_r` where each `B_r` is
    equivalent to `P^{(d)}` under an automorphism `φ_r` of `C_{2^d+1}^{⊠ d}`,
    `∑ w ∈ S \ Q, ((2^d - 1) / 2^d) ^ |I_B(w)| ≤ |Q \ S|`. -/
theorem octant_clique_deficit (d k : ℕ)
    (φ : Fin k → SimpleGraph.Iso (blockGraph d) (blockGraph d))
    (S : Finset (Fin k → Fin d → ZMod (octMod d)))
    (hS : IsIndepSet (prodBlockGraph d k) S) :
    let B : Fin k → Finset (Fin d → ZMod (octMod d)) :=
      fun r => (octantPlane d).image (φ r)
    let Q : Finset (Fin k → Fin d → ZMod (octMod d)) :=
      Finset.univ.filter fun u => ∀ r : Fin k, u r ∈ B r
    ∑ w ∈ S \ Q,
      (((2 ^ d - 1 : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) ^ (outsideBlocks B w).card ≤
    ((Q \ S).card : ℝ) := by
  intro B Q
  -- Pull back `S` via the product automorphism `Φ(u) = fun r => φ r (u r)`
  let Φ : (Fin k → Fin d → ZMod (octMod d)) ≃ (Fin k → Fin d → ZMod (octMod d)) :=
    Equiv.piCongrRight (fun r => (φ r).toEquiv)
  let S' : Finset (Fin k → Fin d → ZMod (octMod d)) := S.map Φ.symm.toEmbedding
  have hS' : IsIndepSet (prodBlockGraph d k) S' := by
    intro x hx y hy ⟨hne, hconf⟩
    rw [Finset.mem_map] at hx hy
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    obtain ⟨y₀, hy₀, rfl⟩ := hy
    apply hS x₀ hx₀ y₀ hy₀
    refine ⟨fun h => hne (by rw [h]), fun r => ?_⟩
    rcases hconf r with heq | hadj
    · left
      exact (φ r).symm.injective heq
    · right
      exact (φ r).symm.map_adj_iff.mp hadj
  have hQ_iff : ∀ u, Φ u ∈ Q ↔ u ∈ stdProdPlane d k := fun u => by
    simp only [Q, stdProdPlane, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h r
      obtain ⟨v, hv, hveq⟩ := h r
      have : v = u r := (φ r).injective hveq
      exact this ▸ hv
    · intro h r
      exact ⟨u r, h r, rfl⟩
  have hI_eq : ∀ u, outsideBlocks B (Φ u) = outsideBlocks (fun _ => octantPlane d) u := fun u => by
    ext r
    simp only [outsideBlocks, B, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h hu
      exact h ⟨u r, hu, rfl⟩
    · rintro h ⟨v, hv, hveq⟩
      exact h ((φ r).injective hveq ▸ hv)
  have hS'_mem : ∀ u, u ∈ S' ↔ Φ u ∈ S := fun u => by
    simp [S', Φ]
  have hsum :
      ∑ w ∈ S \ Q, (((2 ^ d - 1 : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) ^ (outsideBlocks B w).card =
      ∑ u ∈ S' \ stdProdPlane d k,
        (((2 ^ d - 1 : ℕ) : ℝ) / ((2 ^ d : ℕ) : ℝ)) ^
          (outsideBlocks (fun _ => octantPlane d) u).card := by
    refine Finset.sum_bij (fun w _ => Φ.symm w) ?_ ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_sdiff] at hw ⊢
      refine ⟨(hS'_mem _).mpr (by simpa using hw.1), fun hmem => hw.2 ?_⟩
      simpa using (hQ_iff (Φ.symm w)).mpr hmem
    · intro w₁ _ w₂ _ h; exact Φ.symm.injective h
    · intro u hu
      rw [Finset.mem_sdiff] at hu
      refine ⟨Φ u, ?_, by simp⟩
      rw [Finset.mem_sdiff]
      exact ⟨(hS'_mem u).mp hu.1, fun h => hu.2 ((hQ_iff u).mp h)⟩
    · intro w _
      have := hI_eq (Φ.symm w)
      simp only [Equiv.apply_symm_apply] at this
      rw [this]
  have hcard : (Q \ S).card = (stdProdPlane d k \ S').card := by
    refine Finset.card_bij (fun w _ => Φ.symm w) ?_ ?_ ?_
    · intro w hw
      rw [Finset.mem_sdiff] at hw ⊢
      exact ⟨(hQ_iff (Φ.symm w)).mp (by simpa using hw.1), fun h => hw.2 (by simpa using (hS'_mem _).mp h)⟩
    · intro w₁ _ w₂ _ h; exact Φ.symm.injective h
    · intro u hu
      rw [Finset.mem_sdiff] at hu
      refine ⟨Φ u, Finset.mem_sdiff.mpr ⟨(hQ_iff u).mpr hu.1, fun h => hu.2 ((hS'_mem u).mpr h)⟩, by simp⟩
  rw [hsum, hcard]
  exact octant_clique_deficit_std_real d k S' hS'

/-! ## Theorem 4(2): Two-Block Projection Bound -/

/-- `P^{(d)}`-neighborhood of a single outsider `x ∈ C_{2^d+1}^{⊠ d}`. -/
def planeNbr {d : ℕ} (x : Fin d → ZMod (octMod d)) : Finset (Fin d → ZMod (octMod d)) :=
  (octantPlane d).filter fun u => u = x ∨ (blockGraph d).Adj u x

/-- `P^{(d)}`-neighborhood of a set of outsiders `X`. -/
def planeNbrSet {d : ℕ} (X : Finset (Fin d → ZMod (octMod d))) :
    Finset (Fin d → ZMod (octMod d)) :=
  X.biUnion planeNbr

/-- Single-block trade-off function `a_1^{(d)}(m)`: maximum size of an independent set
    `X ⊆ C_{2^d+1}^{⊠ d} \ P^{(d)}` with `|N_{P^{(d)}}(X)| ≤ m`. -/
noncomputable def a1Block (d m : ℕ) : ℕ :=
  sSup { s : ℕ | ∃ X : Finset (Fin d → ZMod (octMod d)),
    (∀ x ∈ X, x ∉ octantPlane d) ∧
    IsIndepSet (blockGraph d) X ∧
    (planeNbrSet X).card ≤ m ∧
    X.card = s }

lemma card_le_a1Block {d m : ℕ} {X : Finset (Fin d → ZMod (octMod d))}
    (hO : ∀ x ∈ X, x ∉ octantPlane d)
    (hInd : IsIndepSet (blockGraph d) X)
    (hNbr : (planeNbrSet X).card ≤ m) :
    X.card ≤ a1Block d m := by
  refine le_csSup ?_ ⟨X, hO, hInd, hNbr, rfl⟩
  refine ⟨Fintype.card (Fin d → ZMod (octMod d)), ?_⟩
  rintro s ⟨Y, _, _, _, rfl⟩
  exact Finset.card_le_univ Y

/-- Two-block neighborhood `D₂ = ⋃_{(x,y) ∈ X₂} N_P(x) × N_P(y)`. -/
def twoBlockNbr {d : ℕ}
    (X₂ : Finset ((Fin d → ZMod (octMod d)) × (Fin d → ZMod (octMod d)))) :
    Finset ((Fin d → ZMod (octMod d)) × (Fin d → ZMod (octMod d))) :=
  X₂.biUnion fun p => planeNbr p.1 ×ˢ planeNbr p.2

/-- Row count `d_u = |{v ∈ P^{(d)} : (u, v) ∈ D₂}|`. -/
def rowCount {d : ℕ}
    (X₂ : Finset ((Fin d → ZMod (octMod d)) × (Fin d → ZMod (octMod d))))
    (u : Fin d → ZMod (octMod d)) : ℕ :=
  ((octantPlane d).filter fun v => (u, v) ∈ twoBlockNbr X₂).card

/-- Theorem 4(2) (`eq:octant-proj`) in exact natural numbers:
    `(2^d - 1) * |X₂| ≤ 2^d * ∑ u ∈ P^{(d)}, a₁^{(d)}(d_u)`. -/
theorem octant_two_block_projection_nat (d : ℕ)
    (X₂ : Finset ((Fin d → ZMod (octMod d)) × (Fin d → ZMod (octMod d))))
    (hO : ∀ p ∈ X₂, p.1 ∉ octantPlane d ∧ p.2 ∉ octantPlane d)
    (hInd : IsIndepSet (strongProd (blockGraph d) (blockGraph d)) X₂) :
    (2 ^ d - 1) * X₂.card ≤
      2 ^ d * ∑ u ∈ octantPlane d, a1Block d (rowCount X₂ u) := by
  let E := (Finset.univ : Finset (Fin d → Bool))
  let PE := octantPlane d ×ˢ E
  -- Double count pairs `(p, (u, ε))` with `p ∈ X₂` and `p.1 ∈ K₁(u, ε)`
  have hLHS :
      (2 ^ d - 1) * X₂.card =
      ∑ p ∈ X₂, (PE.filter (fun q => p.1 ∈ octantClique1 q.1 q.2)).card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact (octant_covering_multiplicity (hO p hp).1).symm
  rw [hLHS]
  have hswap :
      ∑ p ∈ X₂, (PE.filter (fun q => p.1 ∈ octantClique1 q.1 q.2)).card =
      ∑ q ∈ PE, (X₂.filter (fun p => p.1 ∈ octantClique1 q.1 q.2)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  rw [hswap]
  -- For each `(u, ε)`, second coordinates of `W(u, ε)` are distinct, independent, in `O`, with nbr ⊆ row `u`
  have hslice : ∀ q ∈ PE,
      (X₂.filter (fun p => p.1 ∈ octantClique1 q.1 q.2)).card ≤ a1Block d (rowCount X₂ q.1) := by
    rintro ⟨u, ε⟩ hq
    have hu : u ∈ octantPlane d := (Finset.mem_product.mp hq).1
    let W := X₂.filter (fun p => p.1 ∈ octantClique1 u ε)
    let Y := W.image Prod.snd
    have hinj : ∀ p₁ ∈ W, ∀ p₂ ∈ W, p₁.2 = p₂.2 → p₁ = p₂ := by
      intro p₁ hp₁ p₂ hp₂ heq
      simp only [W, Finset.mem_filter] at hp₁ hp₂
      by_contra hne
      apply hInd p₁ hp₁.1 p₂ hp₂.1
      refine ⟨hne, octantClique1_confusable hp₁.2 hp₂.2, Or.inl heq⟩
    have hcard : W.card = Y.card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard]
    refine card_le_a1Block ?_ ?_ ?_
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
      exact (hO p (Finset.mem_filter.mp hp).1).2
    · intro y₁ hy₁ y₂ hy₂ hadj
      rcases Finset.mem_image.mp hy₁ with ⟨p₁, hp₁, rfl⟩
      rcases Finset.mem_image.mp hy₂ with ⟨p₂, hp₂, rfl⟩
      have hp₁' := Finset.mem_filter.mp hp₁
      have hp₂' := Finset.mem_filter.mp hp₂
      have hne : p₁ ≠ p₂ := fun heq => (blockGraph d).irrefl (heq ▸ hadj)
      exact hInd p₁ hp₁'.1 p₂ hp₂'.1 ⟨hne, octantClique1_confusable hp₁'.2 hp₂'.2, Or.inr hadj⟩
    · refine Finset.card_le_card ?_
      intro v hv
      simp only [planeNbrSet, Finset.mem_biUnion, Finset.mem_image, Y, W, Finset.mem_filter] at hv
      rcases hv with ⟨y, ⟨p, ⟨hpX, hpc⟩, rfl⟩, hvNbr⟩
      have hvP : v ∈ octantPlane d := (Finset.mem_filter.mp hvNbr).1
      rw [Finset.mem_filter]
      refine ⟨hvP, ?_⟩
      rw [twoBlockNbr, Finset.mem_biUnion]
      refine ⟨p, hpX, Finset.mem_product.mpr ⟨?_, hvNbr⟩⟩
      rw [planeNbr, Finset.mem_filter]
      exact ⟨hu, octantClique1_confusable (self_mem_octantClique1 u ε) hpc⟩
  calc ∑ q ∈ PE, (X₂.filter (fun p => p.1 ∈ octantClique1 q.1 q.2)).card
      ≤ ∑ q ∈ PE, a1Block d (rowCount X₂ q.1) := Finset.sum_le_sum hslice
    _ = ∑ u ∈ octantPlane d, ∑ _ε ∈ E, a1Block d (rowCount X₂ u) := by
        rw [Finset.sum_product]
    _ = 2 ^ d * ∑ u ∈ octantPlane d, a1Block d (rowCount X₂ u) := by
        simp only [Finset.sum_const, smul_eq_mul, E, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, Finset.mul_sum]

/-- Theorem 4(2) (`eq:octant-proj`) in `ℝ`:
    `|X₂| ≤ (2^d / (2^d - 1)) * ∑ u ∈ P^{(d)}, a₁^{(d)}(d_u)` for `d ≥ 1`. -/
theorem octant_two_block_projection {d : ℕ} (hd : 1 ≤ d)
    (X₂ : Finset ((Fin d → ZMod (octMod d)) × (Fin d → ZMod (octMod d))))
    (hO : ∀ p ∈ X₂, p.1 ∉ octantPlane d ∧ p.2 ∉ octantPlane d)
    (hInd : IsIndepSet (strongProd (blockGraph d) (blockGraph d)) X₂) :
    (X₂.card : ℝ) ≤
      (((2 ^ d : ℕ) : ℝ) / ((2 ^ d - 1 : ℕ) : ℝ)) *
        ∑ u ∈ octantPlane d, (a1Block d (rowCount X₂ u) : ℝ) := by
  have h1 : 1 ≤ 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  have hpos : (0 : ℝ) < ((2 ^ d - 1 : ℕ) : ℝ) := by exact_mod_cast h1
  rw [div_mul_eq_mul_div, le_div_iff₀ hpos, mul_comm]
  have hnat := octant_two_block_projection_nat d X₂ hO hInd
  exact_mod_cast hnat

end InfoTheory.PaperProofs.ShannonCapacityC9BoundsSupport.OctantDeficit
