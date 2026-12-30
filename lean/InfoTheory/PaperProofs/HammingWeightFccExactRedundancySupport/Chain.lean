-- This bridge uses the pre-module HammingWeightSquareRootSupport.Defs API.
import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.Defs
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Lattice.Nat

/-! Weight-chain characterization and stabilization (Lemma 1). Reuse the existing binary model and prefix geometry. -/

noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
open InfoTheory.PaperProofs.HammingWeightSquareRoot
open Set
open scoped Classical

abbrev Word (r : ℕ) := Fin r → Bool
variable {k l T t r : ℕ}

def Prefix (T t k : ℕ) (p : ℕ → Word r) : Prop :=
  ∀ a b, a ≤ k → b ≤ k → a/T ≠ b/T →
    2*t+1 ≤ natDist a b + hammingDist (p a) (p b)

def Chain (T t : ℕ) (p : ℕ → Word r) : Prop :=
  ∀ a b, a/T ≠ b/T → 2*t+1 ≤ natDist a b + hammingDist (p a) (p b)

def Limit (T t : ℕ) := sSup (Set.range fun k => minRedundancy k t T)

def Bin (T t r : ℕ) : Prop := ∃ b : ℕ → Word r, Chain T t (fun w => b (w/T))

/-- Literal concatenation. Extending the first map beyond residues does not affect the code. -/
def Sep (T t r : ℕ) : Prop := ∃ u v : ℕ, r = u+v ∧
  ∃ a : ℕ → Word u, ∃ b : ℕ → Word v,
    Chain T t (fun w => Fin.append (a (w%T)) (b (w/T)))

theorem append_dist {u v : ℕ} (a a' : Word u) (b b' : Word v) :
    hammingDist (Fin.append a b) (Fin.append a' b') =
      hammingDist a a' + hammingDist b b' := by
  simp only [hammingDist, Finset.card_filter, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right]

def binMin (T t : ℕ) := sInf {r | Bin T t r}
def sepMin (T t : ℕ) := sInf {r | Sep T t r}

theorem wt_bound (x : Word k) : hammingWt x ≤ k := by
  unfold hammingWt
  exact le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (by simp)

theorem Chain.onPrefix {p : ℕ → Word r} (h : Chain T t p) (k : ℕ) : Prefix T t k p :=
  fun a b _ _ hab => h a b hab

theorem Prefix.restrict {p : ℕ → Word r} (h : Prefix T t l p) (hkl : k ≤ l) :
    Prefix T t k p :=
  fun a b ha hb => h a b (ha.trans hkl) (hb.trans hkl)

theorem finite_iff :
    (∃ p : Word k → Word r, IsValidFCC k t T r p) ↔ ∃ p : ℕ → Word r, Prefix T t k p := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨fun a => p (nestedRep k a), ?_⟩
    intro a b ha hb hab
    have hd := (isValidFCC_iff_totalDist k t T r p).mp hp (nestedRep k a) (nestedRep k b)
    rw [hammingDist_nestedRep ha hb] at hd
    apply hd
    simpa only [binnedWt, hammingWt_nestedRep ha, hammingWt_nestedRep hb] using hab
  · rintro ⟨p, hp⟩
    refine ⟨fun x => p (hammingWt x), ?_⟩
    apply (isValidFCC_iff_totalDist _ _ _ _ _).mpr
    intro x y hxy
    exact (hp _ _ (wt_bound x) (wt_bound y) hxy).trans
      (Nat.add_le_add_right (natDist_hammingWt_le_hammingDist x y) _)

theorem min_mono (T t : ℕ) : Monotone (fun k => minRedundancy k t T) := by
  intro a b hab
  obtain ⟨p, hp⟩ := finite_iff.mp (minRedundancy_spec b t T)
  obtain ⟨q, hq⟩ := finite_iff.mpr ⟨p, hp.restrict hab⟩
  exact minRedundancy_le q hq

theorem chain_bounds {p : ℕ → Word r} (h : Chain T t p) (k : ℕ) :
    minRedundancy k t T ≤ r := by
  obtain ⟨q, hq⟩ := finite_iff.mpr ⟨p, h.onPrefix k⟩
  exact minRedundancy_le q hq

theorem compactness (h : ∀ k, ∃ p : ℕ → Word r, Prefix T t k p) :
    ∃ p : ℕ → Word r, Chain T t p := by
  let C (k : ℕ) : Set (ℕ → Word r) :=
    ⋂ a : ℕ, ⋂ b : ℕ, {p | a ≤ k → b ≤ k → a/T ≠ b/T →
      2*t+1 ≤ natDist a b + hammingDist (p a) (p b)}
  have mem (k : ℕ) (p : ℕ → Word r) : p ∈ C k ↔ Prefix T t k p := by
    simp only [C, Set.mem_iInter, Set.mem_ofPred_eq, Prefix]
  have closed (k : ℕ) : IsClosed (C k) := by
    refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
    let A : Set (Word r × Word r) := {z | a ≤ k → b ≤ k → a/T ≠ b/T →
      2*t+1 ≤ natDist a b + hammingDist z.1 z.2}
    have hv : Continuous (fun p : ℕ → Word r => (p a, p b)) :=
      (continuous_apply a).prodMk (continuous_apply b)
    exact (isClosed_discrete A).preimage hv
  have dec (k : ℕ) : C (k+1) ⊆ C k := by
    intro p hp
    exact (mem k p).mpr (((mem _ p).mp hp).restrict (Nat.le_succ _))
  have ne (k : ℕ) : (C k).Nonempty := by
    obtain ⟨p, hp⟩ := h k
    exact ⟨p, (mem k p).mpr hp⟩
  obtain ⟨p, hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C dec ne (closed 0).isCompact closed
  exact ⟨p, fun a b => (mem (max a b) p).mp (Set.mem_iInter.mp hp _) a b
    (le_max_left _ _) (le_max_right _ _)⟩

theorem sharp_gap (hT : 0 < T) {a b : ℕ} (hab : a/T ≠ b/T) :
    T * (natDist (a/T) (b/T) - 1) + 1 ≤ natDist a b := by
  have ha := le_max_left a b
  have hb := le_max_right a b
  have hh := hammingDist_ge_of_binnedWt_ne hT (nestedRep (max a b) a)
    (nestedRep (max a b) b) (by
      simpa only [binnedWt, hammingWt_nestedRep ha, hammingWt_nestedRep hb] using hab)
  simp only [binnedWt, hammingWt_nestedRep ha, hammingWt_nestedRep hb,
    hammingDist_nestedRep ha hb] at hh
  exact hh

theorem bin_gap (hT : 0 < T) {a b : ℕ} (hab : a/T ≠ b/T) :
    natDist (a/T) (b/T) ≤ natDist a b := by
  have hh := sharp_gap hT hab
  have hl := Nat.mul_le_mul_right (natDist (a/T) (b/T) - 1) (show 1 ≤ T from hT)
  rw [one_mul] at hl
  omega

/-- Collapse each pair of distinct bins to the closest boundary pair. -/
theorem bin_chain_iff (hT : 0 < T) (p : ℕ → Word r) :
    Chain T t (fun w => p (w/T)) ↔
    ∀ i j, i < j → 2*t+1 ≤ T*(j-i-1)+1 + hammingDist (p i) (p j) := by
  constructor
  · intro hc i j hij
    have ha : (T*i+(T-1))/T = i := by
      rw [Nat.mul_add_div hT, Nat.div_eq_of_lt (by omega : T-1 < T), add_zero]
    have hb : (T*j)/T = j := Nat.mul_div_cancel_left j hT
    have hm := Nat.mul_le_mul_left T (show i+1 ≤ j from hij)
    rw [Nat.mul_succ] at hm
    have hd : natDist (T*i+(T-1)) (T*j) = T*(j-i-1)+1 := by
      unfold natDist
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_one]
      omega
    have hx := hc (T*i+(T-1)) (T*j) (by rw [ha, hb]; exact hij.ne)
    simpa only [ha, hb, hd] using hx
  · intro hp a b hab
    have hv : 2*t+1 ≤ T*(natDist (a/T) (b/T)-1)+1 +
        hammingDist (p (a/T)) (p (b/T)) := by
      rcases lt_or_gt_of_ne hab with h | h
      · rw [natDist_eq_sub_of_le h.le]
        exact hp _ _ h
      · rw [natDist_eq_sub_of_le_right h.le, hammingDist_comm]
        exact hp _ _ h
    exact hv.trans (Nat.add_le_add_right (sharp_gap hT hab) _)

theorem mod_split {d a b : ℕ} (hne : a ≠ b) :
    d ≤ natDist a b + natDist (d*(a%d)) (d*(b%d)) := by
  unfold natDist
  by_cases h : a % d = b % d
  · have hm : Nat.ModEq d a b := h
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hm.dvd'
      omega
    · have := Nat.le_of_dvd (Nat.sub_pos_of_lt hgt) hm.symm.dvd'
      omega
  · rcases lt_or_gt_of_ne h with hlt | hgt
    · have := Nat.mul_le_mul_left d (show a%d+1 ≤ b%d from hlt)
      rw [Nat.mul_succ] at this
      omega
    · have := Nat.mul_le_mul_left d (show b%d+1 ≤ a%d from hgt)
      rw [Nat.mul_succ] at this
      omega

theorem periodic (hT : 0 < T) (t : ℕ) : Bin T t ((2*t+1)*(2*t+1)) := by
  let d := 2*t+1
  have hd : 0 < d := Nat.succ_pos _
  have card (x : ℕ) : d*(x%d) ≤ d*d := Nat.mul_le_mul_left d (Nat.mod_lt _ hd).le
  refine ⟨fun x => nestedRep (d*d) (d*(x%d)), ?_⟩
  intro a b hab
  rw [hammingDist_nestedRep (card (a/T)) (card (b/T))]
  exact (mod_split (d := d) hab).trans (Nat.add_le_add_right (bin_gap hT hab) _)

theorem bounded (hT : 0 < T) (t : ℕ) :
    BddAbove (Set.range fun k => minRedundancy k t T) := by
  obtain ⟨b, hb⟩ := periodic hT t
  refine ⟨(2*t+1)*(2*t+1), ?_⟩
  rintro _ ⟨k, rfl⟩
  exact chain_bounds hb k

theorem stabilization (hT : 0 < T) (t : ℕ) :
    Monotone (fun k => minRedundancy k t T) ∧
    (∃ k₀, ∀ k ≥ k₀, minRedundancy k t T = Limit T t) ∧
    IsLeast {r | ∃ p : ℕ → Word r, Chain T t p} (Limit T t) := by
  obtain ⟨k₀, he⟩ := Nat.sSup_mem (Set.range_nonempty _) (bounded hT t)
  change minRedundancy k₀ t T = Limit T t at he
  have eventual (k : ℕ) (hk : k₀ ≤ k) : minRedundancy k t T = Limit T t :=
    le_antisymm (le_csSup (bounded hT t) ⟨k, rfl⟩) (he.symm.le.trans (min_mono T t hk))
  refine ⟨min_mono T t, ⟨k₀, eventual⟩, ?_, ?_⟩
  · apply compactness
    intro k
    have h := minRedundancy_spec (max k₀ k) t T
    rw [eventual _ (le_max_left _ _)] at h
    obtain ⟨p, hp⟩ := finite_iff.mp h
    exact ⟨p, hp.restrict (le_max_right _ _)⟩
  · rintro r ⟨p, hp⟩
    exact he.symm.le.trans (chain_bounds hp k₀)

theorem chain_cond {p : ℕ → Word r} :
    Chain T t p ↔ ∀ a b, a/T ≠ b/T →
      2*t+1 - natDist a b ≤ hammingDist (p a) (p b) := by
  constructor
  · intro h a b hab
    have := h a b hab
    omega
  · intro h a b hab
    have := h a b hab
    omega

theorem bin_sep (h : Bin T t r) : Sep T t r := by
  obtain ⟨b, hb⟩ := h
  refine ⟨0, r, by omega, fun _ => Fin.elim0, b, ?_⟩
  intro x y hxy
  rw [append_dist, hammingDist_self, zero_add]
  exact hb x y hxy

theorem ordered (hT : 0 < T) (t : ℕ) :
    Limit T t ≤ sepMin T t ∧ sepMin T t ≤ binMin T t ∧ binMin T t ≤ (2*t+1)*(2*t+1) := by
  have hs : Sep T t (sepMin T t) :=
    Nat.sInf_mem (s := {r | Sep T t r}) ⟨_, bin_sep (periodic hT t)⟩
  have hb : Bin T t (binMin T t) :=
    Nat.sInf_mem (s := {r | Bin T t r}) ⟨_, periodic hT t⟩
  obtain ⟨u, v, heq, a, b, hp⟩ := hs
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    exact (stabilization hT t).2.2.2 ⟨_, hp⟩
  · exact Nat.sInf_le (s := {r | Sep T t r}) (bin_sep hb)
  · exact Nat.sInf_le (s := {r | Bin T t r}) (periodic hT t)

/-- A bin sequence with linear lag demands. The intercept is kept independent
of the bin width so that ordinary concatenation adds all three parameters. -/
def Plan (T n r : ℕ) := ∃ b : ℕ → Word r,
  ∀ i j, i < j → n ≤ T * (j-i) + hammingDist (b i) (b j)

variable {U n m s : ℕ}

theorem Plan.add (a : Plan T n r) (b : Plan U m s) :
    Plan (T+U) (n+m) (r+s) := by
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb⟩ := b
  refine ⟨fun i => Fin.append (a i) (b i), ?_⟩
  intro i j hij
  rw [append_dist, Nat.add_mul]
  have := ha i j hij
  have := hb i j hij
  omega

theorem Plan.scale (a : Plan T n r) (k : ℕ) : Plan (k*T) (k*n) (k*r) := by
  induction k with
  | zero =>
    simp only [zero_mul]
    exact ⟨fun _ => Fin.elim0, fun _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    simp only [Nat.succ_mul]
    exact ih.add a

/-- The systematic contribution and the unary prefix cover at least the
bin lag times the width, for either order of the two residues. -/
theorem thermometer_gain (a b T : ℕ) :
    T * natDist (a/T) (b/T) ≤ natDist a b + natDist (a%T) (b%T) := by
  have ha := Nat.mod_add_div a T
  have hb := Nat.mod_add_div b T
  unfold natDist
  rw [Nat.mul_add, Nat.mul_sub, Nat.mul_sub]
  omega

theorem Plan.therm (hT : 0 < T) (hp : Plan T (2*t+1) r) :
    Sep T t (T-1+r) := by
  obtain ⟨b, hb⟩ := hp
  refine ⟨T-1, r, rfl, nestedRep (T-1), b, ?_⟩
  intro x y hxy
  have hx : x%T ≤ T-1 := Nat.le_sub_one_of_lt (Nat.mod_lt x hT)
  have hy : y%T ≤ T-1 := Nat.le_sub_one_of_lt (Nat.mod_lt y hT)
  rw [append_dist, hammingDist_nestedRep hx hy, ← Nat.add_assoc]
  refine le_trans ?_ (Nat.add_le_add_right (thermometer_gain x y T) _)
  rcases lt_or_gt_of_ne hxy with h | h
  · rw [natDist_eq_sub_of_le h.le]
    exact hb _ _ h
  · rw [natDist_eq_sub_of_le_right h.le, hammingDist_comm]
    exact hb _ _ h

theorem bin_iff_plan (hT : 0 < T) : Bin T t r ↔ Plan T (2*t+T) r := by
  unfold Bin Plan
  refine exists_congr fun p => ?_
  rw [bin_chain_iff hT]
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun hij => ?_
  have h : T*(j-i) = T*(j-i-1) + T := by
    rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ j-i)]
  omega

theorem Plan.weaken (a : Plan T n r) (h : m ≤ n) : Plan T m r := by
  obtain ⟨p, hp⟩ := a
  exact ⟨p, fun i j hij => h.trans (hp i j hij)⟩

theorem Plan.of_unit (u : ℕ) : Plan 1 (2*u+1) (Limit 1 u) := by
  obtain ⟨p, hp⟩ := (stabilization Nat.one_pos u).2.2.1
  refine ⟨p, fun i j hij => ?_⟩
  rw [one_mul, ← natDist_eq_sub_of_le hij.le]
  exact hp i j (by simpa using hij.ne)

theorem finite_transfer (hT : 0 < T) (t : ℕ) :
    Limit T t ≤ sepMin T t ∧ sepMin T t ≤ binMin T t ∧
    binMin T t ≤ T * Limit 1 ((t+T-1)/T) := by
  refine ⟨(ordered hT t).1, (ordered hT t).2.1, Nat.sInf_le (s := {r | Bin T t r})
    ((bin_iff_plan hT).mpr ?_)⟩
  have hp := (Plan.of_unit ((t+T-1)/T)).scale T
  rw [mul_one] at hp
  apply hp.weaken
  have hx := Nat.mod_add_div (t+T-1) T
  have hy := Nat.mod_lt (t+T-1) hT
  rw [mul_add, mul_one, mul_left_comm T 2]
  omega

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
end
