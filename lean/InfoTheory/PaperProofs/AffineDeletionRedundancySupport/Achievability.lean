import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.AchievabilityPath
import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.Converse
import InfoTheory.PaperProofs.AffineDeletionRedundancySupport.Separation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Variable-Marker Construction and Matching Redundancy (Theorem 2)

Formalizes Section IV of *Sharp Redundancy of Binary Affine Deletion Codes*:
- `variable_marker_code_bound`: nonasymptotic redundancy upper bound via single-check variable
  markers, hierarchical odd-group `2t`-bit linear summaries, a final `2t`-error marker syndrome,
  and an `s`-error payload syndrome.
- `affine_deletion_achievability` & `affine_deletion_asymptotic` (Theorem 2): for every sequence
  `1 ≤ t(n) ≤ n` with `limsup t(n)^5 / n < 32 / 9`,
  `A_{t(n)}(n) ≤ 2 √(s n) + O(t^2 log₂ n + t log₂^2 n)` and `A_{t(n)}(n) / (2 √(s n)) → 1`.
-/

namespace InfoTheory.PaperProofs.AffineDeletionRedundancy

open scoped BigOperators
open Filter Topology

/-! ### 1. Kernel redundancy helper -/

theorem affineRedundancy_ker_le {n R : ℕ}
    (Φ : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin R → ZMod 2)) :
    affineRedundancy (LinearMap.ker Φ) ≤ R := by
  have h1 := affineRedundancy_add_finrank (LinearMap.ker Φ)
  have h2 := Φ.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at h2
  have h3 : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤ R := by
    calc Module.finrank (ZMod 2) (LinearMap.range Φ)
        ≤ Module.finrank (ZMod 2) (Fin R → ZMod 2) := (LinearMap.range Φ).finrank_le
      _ = R := Module.finrank_fin_fun (ZMod 2)
  omega

theorem affineRedundancy_inf_le {n : ℕ} (V₁ V₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    affineRedundancy (V₁ ⊓ V₂) ≤ affineRedundancy V₁ + affineRedundancy V₂ := by
  have h1 := affineRedundancy_add_finrank V₁
  have h2 := affineRedundancy_add_finrank V₂
  have h3 := affineRedundancy_add_finrank (V₁ ⊓ V₂)
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂
  have h5 : Module.finrank (ZMod 2) (V₁ ⊔ V₂ : Submodule (ZMod 2) (Fin n → ZMod 2)) ≤ n := by
    calc Module.finrank (ZMod 2) (V₁ ⊔ V₂ : Submodule (ZMod 2) (Fin n → ZMod 2))
        ≤ Module.finrank (ZMod 2) (Fin n → ZMod 2) := Submodule.finrank_le _
      _ = n := Module.finrank_fin_fun (ZMod 2)
  omega

theorem affineRedundancy_biInf_le {n : ℕ} {ι : Type*} (S : Finset ι)
    (V : ι → Submodule (ZMod 2) (Fin n → ZMod 2)) :
    affineRedundancy (⨅ i ∈ S, V i) ≤ ∑ i ∈ S, affineRedundancy (V i) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, iInf_false, iInf_top, Finset.sum_empty]
    have h1 := affineRedundancy_add_finrank (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2))
    rw [finrank_top, Module.finrank_fin_fun] at h1
    omega
  | @insert a S ha ih =>
    rw [Finset.iInf_insert, Finset.sum_insert ha]
    exact (affineRedundancy_inf_le (V a) (⨅ i ∈ S, V i)).trans (Nat.add_le_add_left ih _)

/-! ### 2. Block layout: `m` nonempty payloads separated by `m - 1` markers of length `L` -/

structure BlockLayout (n m L : ℕ) where
  hm2 : 2 ≤ m
  hL1 : 1 ≤ L
  hfit : m + (m - 1) * L ≤ n

namespace BlockLayout

variable {n m L : ℕ} (B : BlockLayout n m L)

def payloadTotal (B : BlockLayout n m L) : ℕ := n - (m - 1) * L

def payLen (k : ℕ) : ℕ :=
  B.payloadTotal / m + if k < B.payloadTotal % m then 1 else 0

def maxPayLen : ℕ := (B.payloadTotal + m - 1) / m

theorem payLen_pos (k : ℕ) : 1 ≤ B.payLen k := by
  unfold payLen payloadTotal
  have hm0 : 0 < m := by have := B.hm2; omega
  have hge : m ≤ n - (m - 1) * L := by have := B.hfit; omega
  have hdiv : 1 ≤ (n - (m - 1) * L) / m := Nat.div_pos hge hm0
  omega

theorem payLen_le_maxPayLen (k : ℕ) : B.payLen k ≤ B.maxPayLen := by
  unfold payLen maxPayLen
  set P := B.payloadTotal
  have hm0 : 0 < m := by have := B.hm2; omega
  by_cases hrem : k < P % m
  · rw [if_pos hrem]
    have hmod_pos : 0 < P % m := by omega
    have hdiv : P = m * (P / m) + P % m := (Nat.div_add_mod P m).symm
    have hle : m * (P / m + 1) ≤ P + m - 1 := by
      have : m * (P / m + 1) = m * (P / m) + m := by ring
      omega
    exact (Nat.le_div_iff_mul_le hm0).mpr (by rw [mul_comm]; exact hle)
  · rw [if_neg hrem, add_zero]
    exact Nat.div_le_div_right (by have := B.hm2; omega)

theorem sum_payLen_eq : ∑ k ∈ Finset.range m, B.payLen k = B.payloadTotal := by
  unfold payLen
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hm0 : 0 < m := by have := B.hm2; omega
  have hmod_lt : B.payloadTotal % m < m := Nat.mod_lt _ hm0
  have hsum_ite : ∑ k ∈ Finset.range m, (if k < B.payloadTotal % m then 1 else 0) =
      B.payloadTotal % m := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    have hfilt : (Finset.range m).filter (fun k => k < B.payloadTotal % m) =
        Finset.range (B.payloadTotal % m) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, Finset.card_range]
  rw [hsum_ite]
  exact Nat.div_add_mod B.payloadTotal m

def payStart (k : ℕ) : ℕ :=
  (∑ i ∈ Finset.range k, B.payLen i) + k * L

def markStart (j : ℕ) : ℕ :=
  B.payStart j + B.payLen j

theorem payStart_succ (k : ℕ) :
    B.payStart (k + 1) = B.markStart k + L := by
  simp only [payStart, markStart, Finset.sum_range_succ]
  ring

theorem markStart_add_L_eq (j : ℕ) : B.markStart j + L = B.payStart (j + 1) :=
  (B.payStart_succ j).symm

theorem payStart_mono {i j : ℕ} (hij : i ≤ j) : B.payStart i ≤ B.payStart j := by
  unfold payStart
  have h1 : ∑ r ∈ Finset.range i, B.payLen r ≤ ∑ r ∈ Finset.range j, B.payLen r :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) (fun _ _ _ => Nat.zero_le _)
  have h2 : i * L ≤ j * L := Nat.mul_le_mul_right L hij
  omega

theorem markStart_strictMono {i j : ℕ} (hij : i < j) : B.markStart i + L ≤ B.markStart j := by
  calc B.markStart i + L = B.payStart (i + 1) := B.markStart_add_L_eq i
    _ ≤ B.payStart j := B.payStart_mono (by omega)
    _ ≤ B.markStart j := Nat.le_add_right _ _

theorem payStart_m_sub_one_end : B.payStart (m - 1) + B.payLen (m - 1) = n := by
  have hm1 : 1 ≤ m := by have := B.hm2; omega
  have hsum : ∑ i ∈ Finset.range (m - 1), B.payLen i + B.payLen (m - 1) = B.payloadTotal := by
    have h := Finset.sum_range_succ B.payLen (m - 1)
    rw [Nat.sub_add_cancel hm1] at h
    rw [← h]
    exact B.sum_payLen_eq
  unfold payStart
  have hfit := B.hfit
  unfold payloadTotal at hsum
  omega

theorem pay_end_le_n {k : ℕ} (hk : k < m) : B.payStart k + B.payLen k ≤ n := by
  by_cases hlast : k = m - 1
  · subst hlast; exact le_of_eq B.payStart_m_sub_one_end
  · calc B.payStart k + B.payLen k ≤ B.markStart k + L := by unfold markStart; omega
      _ = B.payStart (k + 1) := B.markStart_add_L_eq k
      _ ≤ B.payStart (m - 1) := B.payStart_mono (by omega)
      _ ≤ B.payStart (m - 1) + B.payLen (m - 1) := Nat.le_add_right _ _
      _ = n := B.payStart_m_sub_one_end

theorem mark_end_le_n {j : ℕ} (hj : j < m - 1) : B.markStart j + L ≤ n := by
  rw [B.markStart_add_L_eq j]
  calc B.payStart (j + 1) ≤ B.payStart (j + 1) + B.payLen (j + 1) := Nat.le_add_right _ _
    _ ≤ n := B.pay_end_le_n (by omega)

def extractMarker (j : Fin (m - 1)) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin L → ZMod 2) where
  toFun x r := x ⟨B.markStart j.1 + r.1, by have := B.mark_end_le_n j.2; have := r.2; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extractPayload (k : Fin m) : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin B.maxPayLen → ZMod 2) where
  toFun x r :=
    if hr : r.1 < B.payLen k.1 then
      x ⟨B.payStart k.1 + r.1, by have := B.pay_end_le_n k.2; omega⟩
    else 0
  map_add' x y := by ext r; dsimp; split_ifs <;> simp
  map_smul' c x := by ext r; dsimp; split_ifs <;> simp

theorem coord_in_payload_or_marker (i : Fin n) :
    (∃ k : Fin m, B.payStart k.1 ≤ i.1 ∧ i.1 < B.payStart k.1 + B.payLen k.1) ∨
    (∃ j : Fin (m - 1), B.markStart j.1 ≤ i.1 ∧ i.1 < B.markStart j.1 + L) := by
  classical
  have hex : ∃ k : ℕ, k < m ∧ i.1 < B.payStart k + B.payLen k :=
    ⟨m - 1, by have := B.hm2; omega, by rw [B.payStart_m_sub_one_end]; exact i.2⟩
  let k₀ := Nat.find hex
  obtain ⟨hk₀m, hi_lt⟩ := Nat.find_spec hex
  by_cases hge : B.payStart k₀ ≤ i.1
  · exact Or.inl ⟨⟨k₀, hk₀m⟩, hge, hi_lt⟩
  · have hk₀_pos : 0 < k₀ := by
      by_contra h0
      have hk0 : k₀ = 0 := by omega
      rw [hk0] at hge
      unfold payStart at hge
      simp at hge
    have hprev : ¬ (i.1 < B.payStart (k₀ - 1) + B.payLen (k₀ - 1)) := by
      intro hlt
      exact Nat.find_min hex (by omega : k₀ - 1 < k₀) ⟨by omega, hlt⟩
    refine Or.inr ⟨⟨k₀ - 1, by omega⟩, ?_, ?_⟩
    · unfold markStart; dsimp; omega
    · rw [B.markStart_add_L_eq (k₀ - 1), Nat.sub_add_cancel hk₀_pos]
      omega

theorem eq_of_markers_and_payloads_eq {x y : Fin n → ZMod 2}
    (hm : ∀ j : Fin (m - 1), B.extractMarker j x = B.extractMarker j y)
    (hp : ∀ k : Fin m, B.extractPayload k x = B.extractPayload k y) :
    x = y := by
  ext i
  rcases B.coord_in_payload_or_marker i with ⟨k, h1, h2⟩ | ⟨j, h1, h2⟩
  · have hr : i.1 - B.payStart k.1 < B.payLen k.1 := by omega
    have hrmax : i.1 - B.payStart k.1 < B.maxPayLen := lt_of_lt_of_le hr (B.payLen_le_maxPayLen k.1)
    have hpk := congrFun (hp k) ⟨i.1 - B.payStart k.1, hrmax⟩
    dsimp [extractPayload] at hpk
    rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_left_of_eq_true (eq_true hr)] at hpk
    have hidx : (⟨B.payStart k.1 + (i.1 - B.payStart k.1), by
        have := B.pay_end_le_n k.2; omega⟩ : Fin n) = i := by
      apply Fin.ext; dsimp; omega
    rwa [hidx] at hpk
  · have hr : i.1 - B.markStart j.1 < L := by omega
    have hmj := congrFun (hm j) ⟨i.1 - B.markStart j.1, hr⟩
    dsimp [extractMarker] at hmj
    have hidx : (⟨B.markStart j.1 + (i.1 - B.markStart j.1), by
        have := B.mark_end_le_n j.2; omega⟩ : Fin n) = i := by
      apply Fin.ext; dsimp; omega
    rwa [hidx] at hmj

noncomputable def baseWord (w : Fin L → ZMod 2) : Fin n → ZMod 2 := fun i =>
  if h : ∃ j : Fin (m - 1), B.markStart j.1 ≤ i.1 ∧ i.1 < B.markStart j.1 + L then
    let j := Classical.choose h
    w ⟨i.1 - B.markStart j.1, by
      have hspec : B.markStart j.1 ≤ i.1 ∧ i.1 < B.markStart j.1 + L := Classical.choose_spec h
      omega⟩
  else 0

theorem extractMarker_baseWord (w : Fin L → ZMod 2) (j : Fin (m - 1)) :
    B.extractMarker j (B.baseWord w) = w := by
  ext r
  dsimp [extractMarker, baseWord]
  have hex : ∃ j' : Fin (m - 1), B.markStart j'.1 ≤ B.markStart j.1 + r.1 ∧
      B.markStart j.1 + r.1 < B.markStart j'.1 + L :=
    ⟨j, Nat.le_add_right _ _, by have := r.2; omega⟩
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  set j' := Classical.choose hex
  have hj' : B.markStart j'.1 ≤ B.markStart j.1 + r.1 ∧
      B.markStart j.1 + r.1 < B.markStart j'.1 + L := Classical.choose_spec hex
  have hjj' : j' = j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := B.markStart_strictMono hlt; have := r.2; omega
    · have := B.markStart_strictMono hgt; have := r.2; omega
  congr 1
  apply Fin.ext
  change B.markStart j.1 + r.1 - B.markStart j'.1 = r.1
  rw [hjj']
  omega

end BlockLayout

/-! ### 3. Triple-merging odd marker-group hierarchy -/

structure GroupLevel (M : ℕ) where
  v : ℕ
  lo : Fin v → ℕ
  hi : Fin v → ℕ
  lo_lt_hi : ∀ i, lo i < hi i
  hi_le : ∀ i, hi i ≤ M
  odd_size : ∀ i, Odd (hi i - lo i)
  ordered : ∀ i j : Fin v, i < j → hi i ≤ lo j
  contiguous : ∀ i : Fin v, ∀ h : i.1 + 1 < v, hi i = lo ⟨i.1 + 1, h⟩

def singletonLevel (M : ℕ) : GroupLevel M where
  v := M
  lo i := i.1
  hi i := i.1 + 1
  lo_lt_hi i := Nat.lt_succ_self i.1
  hi_le i := i.2
  odd_size _ := ⟨0, by omega⟩
  ordered _ _ hij := hij
  contiguous _ _ := rfl

def mergeLevel {M : ℕ} (G : GroupLevel M) : GroupLevel M where
  v := G.v / 3 + G.v % 3
  lo i :=
    if h : i.1 < G.v / 3 then G.lo ⟨3 * i.1, by omega⟩
    else G.lo ⟨3 * (G.v / 3) + (i.1 - G.v / 3), by omega⟩
  hi i :=
    if h : i.1 < G.v / 3 then G.hi ⟨3 * i.1 + 2, by omega⟩
    else G.hi ⟨3 * (G.v / 3) + (i.1 - G.v / 3), by omega⟩
  lo_lt_hi i := by
    split_ifs with h
    · have h1 := G.lo_lt_hi ⟨3 * i.1, by omega⟩
      have h2 := G.ordered ⟨3 * i.1, by omega⟩ ⟨3 * i.1 + 2, by omega⟩ (by show 3 * i.1 < 3 * i.1 + 2; omega)
      have h3 := G.lo_lt_hi ⟨3 * i.1 + 2, by omega⟩
      omega
    · exact G.lo_lt_hi _
  hi_le i := by split_ifs <;> exact G.hi_le _
  odd_size i := by
    split_ifs with h
    · have h0 := G.odd_size ⟨3 * i.1, by omega⟩
      have h1 := G.odd_size ⟨3 * i.1 + 1, by omega⟩
      have h2 := G.odd_size ⟨3 * i.1 + 2, by omega⟩
      have hc0 : G.hi ⟨3 * i.1, by omega⟩ = G.lo ⟨3 * i.1 + 1, by omega⟩ :=
        G.contiguous ⟨3 * i.1, by omega⟩ (by dsimp; omega)
      have hc1 : G.hi ⟨3 * i.1 + 1, by omega⟩ = G.lo ⟨3 * i.1 + 2, by omega⟩ :=
        G.contiguous ⟨3 * i.1 + 1, by omega⟩ (by dsimp; omega)
      have hl0 := G.lo_lt_hi ⟨3 * i.1, by omega⟩
      have hl1 := G.lo_lt_hi ⟨3 * i.1 + 1, by omega⟩
      have hl2 := G.lo_lt_hi ⟨3 * i.1 + 2, by omega⟩
      rcases h0 with ⟨a, ha⟩; rcases h1 with ⟨b, hb⟩; rcases h2 with ⟨c, hc⟩
      exact ⟨a + b + c + 1, by omega⟩
    · exact G.odd_size _
  ordered i j hij := by
    have hij' : i.1 < j.1 := hij
    split_ifs with hi hj hj
    · exact G.ordered _ _ (by show 3 * i.1 + 2 < 3 * j.1; omega)
    · exact G.ordered _ _ (by show 3 * i.1 + 2 < 3 * (G.v / 3) + (j.1 - G.v / 3); omega)
    · omega
    · exact G.ordered _ _ (by show 3 * (G.v / 3) + (i.1 - G.v / 3) < 3 * (G.v / 3) + (j.1 - G.v / 3); omega)
  contiguous i h := by
    split_ifs with h1 h2 h2
    · exact (G.contiguous ⟨3 * i.1 + 2, by omega⟩ (by dsimp; omega)).trans
        (congrArg G.lo (Fin.ext (by dsimp; omega)))
    · exact (G.contiguous ⟨3 * i.1 + 2, by omega⟩ (by dsimp; omega)).trans
        (congrArg G.lo (Fin.ext (by dsimp at h2 ⊢; omega)))
    · exfalso; dsimp at h2; omega
    · exact (G.contiguous ⟨3 * (G.v / 3) + (i.1 - G.v / 3), by omega⟩ (by dsimp; omega)).trans
        (congrArg G.lo (Fin.ext (by dsimp; omega)))

/-- Parent map from child group `k : Fin G.v` to its parent in `mergeLevel G`. -/
def parentOf {M : ℕ} (G : GroupLevel M) (k : Fin G.v) : Fin (mergeLevel G).v :=
  if h : k.1 < 3 * (G.v / 3) then ⟨k.1 / 3, by change k.1 / 3 < G.v / 3 + G.v % 3; omega⟩
  else ⟨G.v / 3 + (k.1 - 3 * (G.v / 3)), by change _ < G.v / 3 + G.v % 3; omega⟩

theorem parentOf_interval_sub {M : ℕ} (G : GroupLevel M) (k : Fin G.v) :
    (mergeLevel G).lo (parentOf G k) ≤ G.lo k ∧ G.hi k ≤ (mergeLevel G).hi (parentOf G k) := by
  unfold parentOf mergeLevel
  by_cases h : k.1 < 3 * (G.v / 3)
  · simp only [dite_eq_left_of_eq_true (eq_true h),
      dite_eq_left_of_eq_true (eq_true (by omega : k.1 / 3 < G.v / 3))]
    constructor
    · by_cases heq : 3 * (k.1 / 3) = k.1
      · have : (⟨3 * (k.1 / 3), by omega⟩ : Fin G.v) = k := Fin.ext heq
        rw [this]
      · have hord := G.ordered ⟨3 * (k.1 / 3), by omega⟩ k (by show 3 * (k.1 / 3) < k.1; omega)
        have hlt := G.lo_lt_hi ⟨3 * (k.1 / 3), by omega⟩
        omega
    · by_cases heq : k.1 = 3 * (k.1 / 3) + 2
      · have : (⟨3 * (k.1 / 3) + 2, by omega⟩ : Fin G.v) = k := Fin.ext heq.symm
        rw [this]
      · have hord := G.ordered k ⟨3 * (k.1 / 3) + 2, by omega⟩ (by show k.1 < 3 * (k.1 / 3) + 2; omega)
        have hlt := G.lo_lt_hi ⟨3 * (k.1 / 3) + 2, by omega⟩
        omega
  · simp only [dite_eq_right_of_eq_false (eq_false h),
      dite_eq_right_of_eq_false (eq_false (by omega : ¬ (G.v / 3 + (k.1 - 3 * (G.v / 3)) < G.v / 3)))]
    have hidx : (⟨3 * (G.v / 3) + (G.v / 3 + (k.1 - 3 * (G.v / 3)) - G.v / 3), by omega⟩ : Fin G.v) = k := by
      apply Fin.ext; dsimp; omega
    rw [hidx]
    exact ⟨le_rfl, le_rfl⟩

/-- Every parent in `mergeLevel G` has at most 3 children. -/
theorem card_children_le_three {M : ℕ} (G : GroupLevel M) (p : Fin (mergeLevel G).v) :
    (Finset.univ.filter (fun k : Fin G.v => parentOf G k = p)).card ≤ 3 := by
  by_cases hp : p.1 < G.v / 3
  · have hsub : Finset.univ.filter (fun k : Fin G.v => parentOf G k = p) ⊆
        Finset.univ.filter (fun k : Fin G.v => 3 * p.1 ≤ k.1 ∧ k.1 < 3 * p.1 + 3) := by
      intro k hk
      have hpk := (Finset.mem_filter.mp hk).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      unfold parentOf at hpk
      split_ifs at hpk with h
      · have hval : k.1 / 3 = p.1 := congrArg Fin.val hpk
        omega
      · exfalso; have hval : G.v / 3 + (k.1 - 3 * (G.v / 3)) = p.1 := congrArg Fin.val hpk; omega
    calc (Finset.univ.filter (fun k : Fin G.v => parentOf G k = p)).card
        ≤ (Finset.univ.filter (fun k : Fin G.v => 3 * p.1 ≤ k.1 ∧ k.1 < 3 * p.1 + 3)).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.Ico (3 * p.1) (3 * p.1 + 3)).card := by
          let f : Fin G.v → ℕ := Fin.val
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          refine Finset.card_le_card fun x hx => ?_
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2
      _ = 3 := by simp
  · have hsub : Finset.univ.filter (fun k : Fin G.v => parentOf G k = p) ⊆
        {⟨3 * (G.v / 3) + (p.1 - G.v / 3), by have := p.2; change p.1 < G.v / 3 + G.v % 3 at this; omega⟩} := by
      intro k hk
      have hpk := (Finset.mem_filter.mp hk).2
      rw [Finset.mem_singleton]
      unfold parentOf at hpk
      split_ifs at hpk with h
      · exfalso; have hval : k.1 / 3 = p.1 := congrArg Fin.val hpk; omega
      · have hval : G.v / 3 + (k.1 - 3 * (G.v / 3)) = p.1 := congrArg Fin.val hpk
        apply Fin.ext; dsimp; omega
    calc (Finset.univ.filter (fun k : Fin G.v => parentOf G k = p)).card
        ≤ 1 := by simpa using Finset.card_le_card hsub
      _ ≤ 3 := by omega

/-- Iterated level `k` of the triple-merging hierarchy. -/
def levelAt (M : ℕ) : ℕ → GroupLevel M
  | 0 => singletonLevel M
  | k + 1 => mergeLevel (levelAt M k)

theorem levelAt_v_le (M k : ℕ) : (levelAt M k).v ≤ M := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change (levelAt M k).v / 3 + (levelAt M k).v % 3 ≤ M
    omega

/-- After `2 * Nat.clog 2 (max M 1) + 2` merge steps, at most 2 groups remain. -/
theorem levelAt_v_top_le_two (M : ℕ) :
    (levelAt M (2 * Nat.clog 2 (max M 1) + 2)).v ≤ 2 := by
  have hstep2 : ∀ v : ℕ, 3 ≤ v →
      let v1 := v / 3 + v % 3
      let v2 := v1 / 3 + v1 % 3
      v2 ≤ v / 2 ∨ v2 ≤ 2 := by
    intro v hv
    dsimp only
    omega
  have hshrink : ∀ d k : ℕ, (levelAt M k).v ≤ 2 ^ d →
      (levelAt M (k + 2 * d)).v ≤ 2 := by
    intro d
    induction d with
    | zero =>
      intro k hk
      simpa using hk.trans (by omega : 1 ≤ 2)
    | succ d ih =>
      intro k hk
      by_cases hle2 : (levelAt M k).v ≤ 2
      · have hmono : ∀ r, (levelAt M (k + r)).v ≤ 2 := by
          intro r
          induction r with
          | zero => exact hle2
          | succ r ihr =>
            change (levelAt M (k + r)).v / 3 + (levelAt M (k + r)).v % 3 ≤ 2
            omega
        exact hmono (2 * (d + 1))
      · have hge3 : 3 ≤ (levelAt M k).v := by omega
        have hv2 := hstep2 (levelAt M k).v hge3
        change (levelAt M (k + 2)).v ≤ (levelAt M k).v / 2 ∨ (levelAt M (k + 2)).v ≤ 2 at hv2
        have hidx : k + 2 * (d + 1) = (k + 2) + 2 * d := by ring
        rw [hidx]
        rcases hv2 with hhalf | h2
        · apply ih (k + 2)
          have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
          omega
        · have hmono : ∀ r, (levelAt M ((k + 2) + r)).v ≤ 2 := by
            intro r
            induction r with
            | zero => exact h2
            | succ r ihr =>
              change (levelAt M ((k + 2) + r)).v / 3 + (levelAt M ((k + 2) + r)).v % 3 ≤ 2
              omega
          exact hmono (2 * d)
  have hpow : M ≤ 2 ^ Nat.clog 2 (max M 1) :=
    (le_max_left M 1).trans (Nat.le_pow_clog (by norm_num) (max M 1))
  have h0 : (levelAt M 0).v ≤ 2 ^ Nat.clog 2 (max M 1) := hpow
  have hres := hshrink (Nat.clog 2 (max M 1)) 0 h0
  simp only [zero_add] at hres
  have hmono : ∀ r, (levelAt M (2 * Nat.clog 2 (max M 1) + r)).v ≤ 2 := by
    intro r
    induction r with
    | zero => exact hres
    | succ r ihr =>
      change (levelAt M (2 * Nat.clog 2 (max M 1) + r)).v / 3 +
        (levelAt M (2 * Nat.clog 2 (max M 1) + r)).v % 3 ≤ 2
      omega
  exact hmono 2

/-! ### 4. Clean group zero-offset lemma and differing-payload cut bound -/

/-- Group marker sum `U_i(x) = ∑_{j ∈ [lo i, hi i)} extractMarker j x`. -/
def groupSum {n m L : ℕ} (B : BlockLayout n m L) (G : GroupLevel (m - 1)) (i : Fin G.v) :
    (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin L → ZMod 2) where
  toFun x := ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => G.lo i ≤ j.1 ∧ j.1 < G.hi i),
    B.extractMarker j x
  map_add' x y := by simp [map_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [map_smul, Finset.smul_sum]

theorem groupSum_marker_valid {n t m : ℕ} (B : BlockLayout n m (markerLen t))
    (G : GroupLevel (m - 1)) (i : Fin G.v) (x : Fin n → ZMod 2)
    (hvalid : ∀ j : Fin (m - 1), polyDot (markerPoly t) (B.extractMarker j x) = 1) :
    polyDot (markerPoly t) (groupSum B G i x) = 1 := by
  let S := Finset.univ.filter (fun j : Fin (m - 1) => G.lo i ≤ j.1 ∧ j.1 < G.hi i)
  have hScard : S.card = G.hi i - G.lo i := by
    have himg : S.image Fin.val = Finset.Ico (G.lo i) (G.hi i) := by
      ext a
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact hj
      · rintro ⟨h1, h2⟩
        have hhi := G.hi_le i
        exact ⟨⟨a, by omega⟩, ⟨h1, h2⟩, rfl⟩
    rw [← Finset.card_image_of_injective S Fin.val_injective, himg, Nat.card_Ico]
  have hodd : Odd S.card := by rw [hScard]; exact G.odd_size i
  exact polyDot_odd_sum (markerPoly t) S hodd (fun j => B.extractMarker j x) (fun j _ => hvalid j)

/-- Span of group `i` in `Fin n`: `[markStart (lo i), markStart (hi i - 1) + L)`. -/
def groupSpanStart {n m L : ℕ} (B : BlockLayout n m L) (G : GroupLevel (m - 1)) (i : Fin G.v) : ℕ :=
  B.markStart (G.lo i)

def groupSpanEnd {n m L : ℕ} (B : BlockLayout n m L) (G : GroupLevel (m - 1)) (i : Fin G.v) : ℕ :=
  B.markStart (G.hi i - 1) + L

theorem groupSpan_lt {n m L : ℕ} (B : BlockLayout n m L) (G : GroupLevel (m - 1)) (i : Fin G.v) :
    groupSpanStart B G i < groupSpanEnd B G i := by
  unfold groupSpanStart groupSpanEnd
  have h1 := G.lo_lt_hi i
  have hL := B.hL1
  by_cases heq : G.lo i = G.hi i - 1
  · rw [heq]; omega
  · have hlt := B.markStart_strictMono (show G.lo i < G.hi i - 1 by omega)
    omega

theorem groupSpan_end_le {n m L : ℕ} (B : BlockLayout n m L) (G : GroupLevel (m - 1)) (i : Fin G.v) :
    groupSpanEnd B G i ≤ n := by
  unfold groupSpanEnd
  have h1 := G.lo_lt_hi i
  have h2 := G.hi_le i
  exact B.mark_end_le_n (by omega)

/-- Clean group with equal summaries must have offset 0, forcing exact agreement on all its markers. -/
theorem clean_group_markers_eq {n t m : ℕ} (htn : t ≤ n)
    (B : BlockLayout n m (markerLen t)) (G : GroupLevel (m - 1)) (i : Fin G.v)
    {x y : Fin n → ZMod 2} (P : AlignPath x y t)
    (hx : ∀ j : Fin (m - 1), polyDot (markerPoly t) (B.extractMarker j x) = 1)
    (hy : ∀ j : Fin (m - 1), polyDot (markerPoly t) (B.extractMarker j y) = 1)
    (hF : markerSummary t (groupSum B G i x) = markerSummary t (groupSum B G i y))
    (hclean : P.isCleanSpan (groupSpanStart B G i) (groupSpanEnd B G i)
      (groupSpan_lt B G i) (groupSpan_end_le B G i)) :
    ∀ j : Fin (m - 1), G.lo i ≤ j.1 → j.1 < G.hi i →
      B.extractMarker j x = B.extractMarker j y := by
  set a := groupSpanStart B G i
  set b := groupSpanEnd B G i
  have hab := groupSpan_lt B G i
  have hbn := groupSpan_end_le B G i
  set c : ℤ := P.disp (P.stepOfX a (by omega)).castSucc
  have hc_abs : |c| ≤ (t : ℤ) := P.disp_abs_le htn _
  have hmatch := P.cleanSpan_match hab hbn hclean
  -- Show every marker j in [lo i, hi i) lies inside [a, b)
  have hmark_in : ∀ j : Fin (m - 1), G.lo i ≤ j.1 → j.1 < G.hi i →
      a ≤ B.markStart j.1 ∧ B.markStart j.1 + markerLen t ≤ b := by
    intro j hj1 hj2
    constructor
    · by_cases heq : G.lo i = j.1
      · unfold a groupSpanStart; rw [heq]
      · have := B.markStart_strictMono (show G.lo i < j.1 by omega)
        unfold a groupSpanStart; omega
    · by_cases heq : j.1 = G.hi i - 1
      · unfold b groupSpanEnd; rw [heq]
      · have := B.markStart_strictMono (show j.1 < G.hi i - 1 by omega)
        unfold b groupSpanEnd; omega
  -- Prove c = 0 using marker_no_shift_overlap
  have hc0 : c = 0 := by
    by_contra hne
    have hUx := groupSum_marker_valid B G i x hx
    have hUy := groupSum_marker_valid B G i y hy
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · -- c < 0: let d = (-c).toNat, 1 ≤ d ≤ t, so x (markStart j + r) = y (markStart j + r + d)
      set d : ℕ := (-c).toNat
      have hd1 : 1 ≤ d := by omega
      have hdt : d ≤ t := by rw [abs_le] at hc_abs; omega
      apply marker_no_shift_overlap hd1 hdt hUx hUy hF
      intro r hr
      -- For each marker j in group i, extractMarker j x r = extractMarker j y (r + d)
      simp only [groupSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      have ⟨h1, h2⟩ := hmark_in j hj'.1 hj'.2
      have hm := hmatch (B.markStart j.1 + r.1) (by omega) (by have := r.2; omega)
      rcases hm with ⟨hy_ok, hxy⟩
      have hidx : ((B.markStart j.1 + r.1 : ℕ) : ℤ) - c = ((B.markStart j.1 + (r.1 + d) : ℕ) : ℤ) := by
        omega
      have htoNat : (((B.markStart j.1 + r.1 : ℕ) : ℤ) - c).toNat = B.markStart j.1 + (r.1 + d) := by
        omega
      change x ⟨B.markStart j.1 + r.1, _⟩ = y ⟨B.markStart j.1 + (r.1 + d), _⟩
      convert hxy using 2
      apply Fin.ext; exact htoNat.symm
    · -- c > 0: let d = c.toNat, 1 ≤ d ≤ t, so y (markStart j + r) = x (markStart j + r + d)
      set d : ℕ := c.toNat
      have hd1 : 1 ≤ d := by omega
      have hdt : d ≤ t := by rw [abs_le] at hc_abs; omega
      apply marker_no_shift_overlap hd1 hdt hUy hUx hF.symm
      intro r hr
      simp only [groupSum, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := (Finset.mem_filter.mp hj).2
      have ⟨h1, h2⟩ := hmark_in j hj'.1 hj'.2
      have hm := hmatch (B.markStart j.1 + (r.1 + d)) (by omega) (by omega)
      rcases hm with ⟨hy_ok, hxy⟩
      have htoNat : (((B.markStart j.1 + (r.1 + d) : ℕ) : ℤ) - c).toNat = B.markStart j.1 + r.1 := by
        omega
      change y ⟨B.markStart j.1 + r.1, _⟩ = x ⟨B.markStart j.1 + (r.1 + d), _⟩
      symm
      convert hxy using 2
      apply Fin.ext; exact htoNat.symm
  -- Since c = 0, every marker j in [lo i, hi i) agrees bit-for-bit!
  intro j hj1 hj2
  have ⟨h1, h2⟩ := hmark_in j hj1 hj2
  ext r
  have hm := hmatch (B.markStart j.1 + r.1) (by omega) (by have := r.2; omega)
  rcases hm with ⟨_, hxy⟩
  have htoNat : (((B.markStart j.1 + r.1 : ℕ) : ℤ) - c).toNat = B.markStart j.1 + r.1 := by
    rw [hc0]; omega
  change x ⟨B.markStart j.1 + r.1, _⟩ = y ⟨B.markStart j.1 + r.1, _⟩
  convert hxy using 2
  apply Fin.ext; exact htoNat.symm

/-- If all markers agree and satisfy `[p, M] = 1`, then any two words sharing a length-`(n - t)`
subsequence differ in at most `2t - 1` payloads. -/
theorem card_differing_payloads_le {n t m : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n)
    (B : BlockLayout n m (markerLen t))
    {x y : Fin n → ZMod 2} (P : AlignPath x y t)
    (hx : ∀ j : Fin (m - 1), polyDot (markerPoly t) (B.extractMarker j x) = 1)
    (hmark_eq : ∀ j : Fin (m - 1), B.extractMarker j x = B.extractMarker j y) :
    (Finset.univ.filter (fun k : Fin m => B.extractPayload k x ≠ B.extractPayload k y)).card ≤
      2 * t - 1 := by
  classical
  let H := Finset.univ.filter (fun k : Fin m => B.extractPayload k x ≠ B.extractPayload k y)
  set h := H.card
  by_cases hh0 : h = 0
  · omega
  -- Order the h differing payload indices: k_0 < k_1 < ... < k_{h-1}
  let kEmb : Fin h ↪o Fin m := H.orderEmbOfFin rfl
  -- For each r : Fin h, pick a coordinate i_r in payload kEmb r where x i_r ≠ y i_r,
  -- and a cut vertex c_r : Fin (n + t + 1) with disp c_r ≠ 0 and (P c_r).1 ∈ {i_r, i_r + 1}.
  have hex_cut : ∀ r : Fin h,
      ∃ c : Fin (n + t + 1), P.disp c ≠ 0 ∧
        B.payStart (kEmb r).1 ≤ (P.pos c).1 ∧
        (P.pos c).1 ≤ B.payStart (kEmb r).1 + B.payLen (kEmb r).1 := by
    intro r
    have hmem : kEmb r ∈ H := H.orderEmbOfFin_mem rfl r
    have hne : B.extractPayload (kEmb r) x ≠ B.extractPayload (kEmb r) y :=
      (Finset.mem_filter.mp hmem).2
    have hex_i : ∃ u : ℕ, ∃ hu : u < B.payLen (kEmb r).1,
        x ⟨B.payStart (kEmb r).1 + u, by have := B.pay_end_le_n (kEmb r).2; omega⟩ ≠
        y ⟨B.payStart (kEmb r).1 + u, by have := B.pay_end_le_n (kEmb r).2; omega⟩ := by
      by_contra hall
      push Not at hall
      apply hne
      ext q
      dsimp [BlockLayout.extractPayload]
      split_ifs with hq
      · exact hall q.1 hq
      · rfl
    rcases hex_i with ⟨u, hu, hxy_ne⟩
    set idx := B.payStart (kEmb r).1 + u
    have hidx_lt : idx < n := by have := B.pay_end_le_n (kEmb r).2; omega
    let s := P.stepOfX idx hidx_lt
    have hs_spec := P.stepOfX_spec idx hidx_lt
    have hs1 : (P.pos s.castSucc).1 = idx := hs_spec.1
    have hs2 : (P.pos s.succ).1 = idx + 1 := hs_spec.2
    rcases P.step s with ⟨h1, h2, hxa, hyb, hxy_eq⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩
    · -- Diagonal step: x idx = y (P s).2, so (P s).2 ≠ idx, hence disp s.castSucc ≠ 0!
      have hne_coord : (P.pos s.castSucc).2 ≠ idx := by
        intro heq
        apply hxy_ne
        convert hxy_eq using 2
        · apply Fin.ext; exact hs1.symm
        · apply Fin.ext; exact heq.symm
      refine ⟨s.castSucc, ?_, by omega, by omega⟩
      unfold AlignPath.disp; omega
    · -- Horizontal step: disp s.succ = disp s.castSucc + 1, so one of them is nonzero!
      by_cases hd0 : P.disp s.castSucc = 0
      · refine ⟨s.succ, ?_, by omega, by omega⟩
        unfold AlignPath.disp at hd0 ⊢; omega
      · exact ⟨s.castSucc, hd0, by omega, by omega⟩
    · exfalso; omega
  let cut : Fin h → Fin (n + t + 1) := fun r => (hex_cut r).choose
  have hcut_spec : ∀ r : Fin h, P.disp (cut r) ≠ 0 ∧
      B.payStart (kEmb r).1 ≤ (P.pos (cut r)).1 ∧
      (P.pos (cut r)).1 ≤ B.payStart (kEmb r).1 + B.payLen (kEmb r).1 :=
    fun r => (hex_cut r).choose_spec
  -- Show cuts are strictly increasing: cut r₁ < cut r₂ for r₁ < r₂
  have hcut_strict : StrictMono cut := by
    intro r₁ r₂ hr
    have hk_lt : (kEmb r₁).1 < (kEmb r₂).1 := kEmb.strictMono hr
    have h1 := (hcut_spec r₁).2.2
    have h2 := (hcut_spec r₂).2.1
    have hgap : B.payStart (kEmb r₁).1 + B.payLen (kEmb r₁).1 < B.payStart (kEmb r₂).1 := by
      have hL := markerLen_pos t
      calc B.payStart (kEmb r₁).1 + B.payLen (kEmb r₁).1
          = B.markStart (kEmb r₁).1 := rfl
        _ < B.markStart (kEmb r₁).1 + markerLen t := by omega
        _ = B.payStart ((kEmb r₁).1 + 1) := B.markStart_add_L_eq _
        _ ≤ B.payStart (kEmb r₂).1 := B.payStart_mono (by omega)
    by_contra hle
    push Not at hle
    have hmono : (P.pos (cut r₂)).1 ≤ (P.pos (cut r₁)).1 := P.fst_mono hle
    omega
  -- Define h + 1 disjoint step intervals [lo q, hi q) for q : Fin (h + 1):
  -- q = 0: [0, cut 0)
  -- 0 < q < h: [cut (q-1), cut q)
  -- q = h: [cut (h-1), n + t)
  let lo : Fin (h + 1) → ℕ := fun q =>
    if hq : q.1 = 0 then 0 else (cut ⟨q.1 - 1, by omega⟩).1
  let hi : Fin (h + 1) → ℕ := fun q =>
    if hq : q.1 < h then (cut ⟨q.1, hq⟩).1 else n + t
  have hdisj : Pairwise (fun a b : Fin (h + 1) => hi a ≤ lo b ∨ hi b ≤ lo a) := by
    intro a b hab
    wlog hlt : a < b generalizing a b
    · exact (this hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)).symm
    left
    have ha_lt : a.1 < h := by have := b.2; omega
    have hb_ne0 : b.1 ≠ 0 := by omega
    dsimp [hi, lo]
    rw [dite_eq_left_of_eq_true (eq_true ha_lt), dite_eq_right_of_eq_false (eq_false hb_ne0)]
    by_cases heq : a.1 = b.1 - 1
    · have : (⟨a.1, ha_lt⟩ : Fin h) = ⟨b.1 - 1, by omega⟩ := Fin.ext heq
      rw [this]
    · exact le_of_lt (hcut_strict (show (⟨a.1, ha_lt⟩ : Fin h) < ⟨b.1 - 1, by omega⟩ from by
        change a.1 < b.1 - 1; omega))
  -- Every interval q : Fin (h + 1) contains at least one non-diagonal step!
  have hbad : ∀ q ∈ (Finset.univ : Finset (Fin (h + 1))),
      ∃ k : Fin (n + t), lo q ≤ k.1 ∧ k.1 < hi q ∧ ¬ P.isDiag k := by
    intro q _
    by_contra hall
    push Not at hall
    -- Helper: if all steps in [u, v) are diagonal, then disp is constant on [u, v]
    have hdisp_eq : ∀ u v : ℕ, (hu : u ≤ v) → (hv : v ≤ n + t) →
        (∀ k : Fin (n + t), u ≤ k.1 → k.1 < v → P.isDiag k) →
        P.disp ⟨v, by omega⟩ = P.disp ⟨u, by omega⟩ := by
      intro u v hu hv hdiag
      induction v with
      | zero =>
        have : u = 0 := by omega
        subst this; rfl
      | succ v ih =>
        by_cases huv : u ≤ v
        · have hd := hdiag ⟨v, by omega⟩ huv (Nat.lt_succ_self v)
          have hstep := P.disp_const_of_diag ⟨v, by omega⟩ hd
          have hprev := ih huv (by omega) (fun k h1 h2 => hdiag k h1 (by omega))
          exact hstep.trans hprev
        · have : u = v + 1 := by omega
          subst this; rfl
    by_cases hq0 : q.1 = 0
    · -- [0, cut 0): disp 0 = 0 vs disp (cut 0) ≠ 0
      have h0 : lo q = 0 := by dsimp [lo]; rw [dite_eq_left_of_eq_true (eq_true hq0)]
      have h1 : hi q = (cut ⟨0, by omega⟩).1 := by
        dsimp [hi]; rw [dite_eq_left_of_eq_true (eq_true (by omega : q.1 < h))]
        exact congrArg (fun c : Fin (n + t + 1) => c.1) (congrArg cut (Fin.ext hq0))
      have hconst := hdisp_eq 0 (cut ⟨0, by omega⟩).1 (Nat.zero_le _) (by have := (cut ⟨0, by omega⟩).2; omega)
        (fun k hk1 hk2 => hall k (by omega) (by omega))
      have hzero : P.disp ⟨0, by omega⟩ = 0 := by
        change P.disp 0 = 0; unfold AlignPath.disp; rw [P.start_eq]; simp
      have hfin : (⟨(cut ⟨0, by omega⟩).1, by have := (cut ⟨0, by omega⟩).2; omega⟩ : Fin (n + t + 1)) =
          cut ⟨0, by omega⟩ := Fin.ext rfl
      rw [hzero, hfin] at hconst
      exact (hcut_spec ⟨0, by omega⟩).1 hconst
    · by_cases hqh : q.1 < h
      · -- Interior interval [cut (q-1), cut q): contains full marker j = kEmb (q-1)!
        let r1 : Fin h := ⟨q.1 - 1, by omega⟩
        let r2 : Fin h := ⟨q.1, hqh⟩
        have hlo_eq : lo q = (cut r1).1 := by
          dsimp [lo]; rw [dite_eq_right_of_eq_false (eq_false hq0)]
        have hhi_eq : hi q = (cut r2).1 := by
          dsimp [hi]; rw [dite_eq_left_of_eq_true (eq_true hqh)]
        have hlt_cut : cut r1 < cut r2 := hcut_strict (show r1 < r2 from by change q.1 - 1 < q.1; omega)
        -- Marker j = kEmb r1 lies completely in [markStart j, markStart j + L) ⊆ [(P (cut r1)).1, (P (cut r2)).1)
        have hkr1_lt : (kEmb r1).1 < m - 1 := by
          have := kEmb.strictMono (show r1 < r2 from by change q.1 - 1 < q.1; omega)
          have := (kEmb r2).2
          omega
        let j : Fin (m - 1) := ⟨(kEmb r1).1, hkr1_lt⟩
        have ha_ge : (P.pos (cut r1)).1 ≤ B.markStart j.1 := (hcut_spec r1).2.2
        have hb_le : B.markStart j.1 + markerLen t ≤ (P.pos (cut r2)).1 := by
          calc B.markStart j.1 + markerLen t = B.payStart ((kEmb r1).1 + 1) := B.markStart_add_L_eq _
            _ ≤ B.payStart (kEmb r2).1 := B.payStart_mono (by
                have := kEmb.strictMono (show r1 < r2 from by change q.1 - 1 < q.1; omega); omega)
            _ ≤ (P.pos (cut r2)).1 := (hcut_spec r2).2.1
        -- Every step in [stepOfX (markStart j), stepOfX (markStart j + L - 1)] lies in [cut r1, cut r2)
        have hmj_lt : B.markStart j.1 < n := by have := B.mark_end_le_n j.2; have := markerLen_pos t; omega
        have hmj_end_lt : B.markStart j.1 + markerLen t - 1 < n := by have := B.mark_end_le_n j.2; have := markerLen_pos t; omega
        set s1 := P.stepOfX (B.markStart j.1) hmj_lt
        set s2 := P.stepOfX (B.markStart j.1 + markerLen t - 1) hmj_end_lt
        have hstep_ge : (cut r1).1 ≤ s1.1 := by
          by_contra hlt_s
          have hs : (P.pos s1.succ).1 = B.markStart j.1 + 1 := (P.stepOfX_spec (B.markStart j.1) hmj_lt).2
          have hle_s : s1.succ ≤ cut r1 := by change s1.1 + 1 ≤ (cut r1).1; omega
          have hmono : (P.pos s1.succ).1 ≤ (P.pos (cut r1)).1 := P.fst_mono hle_s
          omega
        have hstep_lt : s2.1 < (cut r2).1 := by
          by_contra hge_s
          have hs : (P.pos s2.castSucc).1 = B.markStart j.1 + markerLen t - 1 :=
            (P.stepOfX_spec (B.markStart j.1 + markerLen t - 1) hmj_end_lt).1
          have hle_s : cut r2 ≤ s2.castSucc := by change (cut r2).1 ≤ s2.1; omega
          have hmono : (P.pos (cut r2)).1 ≤ (P.pos s2.castSucc).1 := P.fst_mono hle_s
          have := markerLen_pos t
          omega
        have hclean_j : P.isCleanSpan (B.markStart j.1) (B.markStart j.1 + markerLen t)
            (by have := markerLen_pos t; omega) (B.mark_end_le_n j.2) := by
          intro k hk1 hk2
          exact hall k (by rw [hlo_eq]; exact le_trans hstep_ge hk1)
            (by rw [hhi_eq]; exact lt_of_le_of_lt hk2 hstep_lt)
        -- Its constant offset equals P.disp (cut r1) ≠ 0!
        have hdisp_j : P.disp s1.castSucc = P.disp (cut r1) := by
          have h1 := hdisp_eq (cut r1).1 s1.1 hstep_ge (le_of_lt s1.2)
              (fun k hk1 hk2 => hall k (by rw [hlo_eq]; exact hk1)
                (by rw [hhi_eq]; exact lt_trans hk2 (lt_of_le_of_lt (by
                  by_cases hL1 : markerLen t = 1
                  · simp [s1, s2, hL1]
                  · exact le_of_lt (P.stepOfX_strictMono hmj_lt hmj_end_lt (by have := markerLen_pos t; omega))) hstep_lt)))
          exact h1
        -- Contradict marker_no_shift_overlap on marker j (which satisfies extractMarker j x = extractMarker j y)!
        set c := P.disp s1.castSucc
        have hc_ne : c ≠ 0 := by rw [hdisp_j]; exact (hcut_spec r1).1
        have hc_abs : |c| ≤ (t : ℤ) := P.disp_abs_le htn _
        have hmatch := P.cleanSpan_match (by have := markerLen_pos t; omega) (B.mark_end_le_n j.2) hclean_j
        have hMj : polyDot (markerPoly t) (B.extractMarker j x) = 1 := hx j
        rcases lt_or_gt_of_ne hc_ne with hneg | hpos
        · set d : ℕ := (-c).toNat
          have hd1 : 1 ≤ d := by omega
          have hdt : d ≤ t := by rw [abs_le] at hc_abs; omega
          apply marker_no_shift_overlap hd1 hdt hMj hMj rfl
          intro u hu
          have hm := hmatch (B.markStart j.1 + u.1) (by omega) (by have := u.2; omega)
          rcases hm with ⟨_, hxy⟩
          have htoNat : (((B.markStart j.1 + u.1 : ℕ) : ℤ) - c).toNat = B.markStart j.1 + (u.1 + d) := by
            omega
          have hy_eq : B.extractMarker j y ⟨u.1 + d, hu⟩ = B.extractMarker j x ⟨u.1 + d, hu⟩ :=
            (congrFun (hmark_eq j) ⟨u.1 + d, hu⟩).symm
          rw [← hy_eq]
          change x ⟨B.markStart j.1 + u.1, _⟩ = y ⟨B.markStart j.1 + (u.1 + d), _⟩
          convert hxy using 2
          apply Fin.ext; exact htoNat.symm
        · set d : ℕ := c.toNat
          have hd1 : 1 ≤ d := by omega
          have hdt : d ≤ t := by rw [abs_le] at hc_abs; omega
          apply marker_no_shift_overlap hd1 hdt hMj hMj rfl
          intro u hu
          have hm := hmatch (B.markStart j.1 + (u.1 + d)) (by omega) (by omega)
          rcases hm with ⟨_, hxy⟩
          have htoNat : (((B.markStart j.1 + (u.1 + d) : ℕ) : ℤ) - c).toNat = B.markStart j.1 + u.1 := by
            omega
          have hy_eq : B.extractMarker j y u = B.extractMarker j x u :=
            (congrFun (hmark_eq j) u).symm
          rw [← hy_eq]
          change y ⟨B.markStart j.1 + u.1, _⟩ = x ⟨B.markStart j.1 + (u.1 + d), _⟩
          symm
          convert hxy using 2
          apply Fin.ext; exact htoNat.symm
      · -- Last interval [cut (h-1), n + t): disp (cut (h-1)) ≠ 0 vs disp (n + t) = 0
        have hlo_eq : lo q = (cut ⟨h - 1, by omega⟩).1 := by
          dsimp [lo]; rw [dite_eq_right_of_eq_false (eq_false hq0)]
          exact congrArg (fun c : Fin (n + t + 1) => c.1) (congrArg cut (Fin.ext (by dsimp; have := q.2; omega)))
        have hhi_eq : hi q = n + t := by
          dsimp [hi]; rw [dite_eq_right_of_eq_false (eq_false hqh)]
        have hconst := hdisp_eq (cut ⟨h - 1, by omega⟩).1 (n + t)
          (by have := (cut ⟨h - 1, by omega⟩).2; omega) le_rfl
          (fun k hk1 hk2 => hall k (by omega) (by omega))
        have hlast : P.disp ⟨n + t, by omega⟩ = 0 := by
          change P.disp (Fin.last (n + t)) = 0; unfold AlignPath.disp; rw [P.end_eq]; simp
        have hfin : (⟨(cut ⟨h - 1, by omega⟩).1, by have := (cut ⟨h - 1, by omega⟩).2; omega⟩ : Fin (n + t + 1)) =
            cut ⟨h - 1, by omega⟩ := Fin.ext rfl
        rw [hlast, hfin] at hconst
        exact (hcut_spec ⟨h - 1, by omega⟩).1 hconst.symm
  have hcard := P.card_disjoint_nondiag_le htn lo hi hdisj Finset.univ hbad
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-! ### 5. Nonasymptotic variable-marker code bound -/

theorem variable_marker_code_bound {n t m : ℕ}
    (ht1 : 1 ≤ t) (htn : t ≤ n) (hm2 : 2 ≤ m)
    (hfit : m + (m - 1) * markerLen t ≤ n) :
    let L := markerLen t
    let b := (n - (m - 1) * L + m - 1) / m
    let qm := max (2 * t) (Nat.clog 2 m)
    let qL := max L (Nat.clog 2 m)
    let qb := max b (Nat.clog 2 m)
    minAffineRedundancy n t ≤
      (m - 1) + (2 * t - 1) * qb + 2 * t * qL + (2 * Nat.clog 2 m + 3) * (6 * t * qm) := by
  classical
  set L := markerLen t
  have hL1 : 1 ≤ L := markerLen_pos t
  let B : BlockLayout n m L := ⟨hm2, hL1, hfit⟩
  set b := B.maxPayLen
  set logm := Nat.clog 2 m
  have hlogm1 : 1 ≤ logm := by
    have : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
    omega
  set qm := max (2 * t) logm
  set qL := max L logm
  set qb := max b logm
  have hpow_m : m ≤ 2 ^ logm := Nat.le_pow_clog (by norm_num) m
  have hpow_qm : m - 1 ≤ 2 ^ qm := (Nat.sub_le m 1).trans (hpow_m.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
  have hpow_qL : m - 1 ≤ 2 ^ qL := (Nat.sub_le m 1).trans (hpow_m.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)))
  have hpow_qb : m ≤ 2 ^ qb := hpow_m.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))
  -- 1. Single marker-validity check per marker (m - 1 bits)
  let Φ_mark : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (m - 1) → ZMod 2) :=
    { toFun := fun x j => polyDot (markerPoly t) (B.extractMarker j x)
      map_add' := fun x y => by ext j; simp [map_add, polyDot, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by ext j; simp [map_smul, polyDot, mul_left_comm, ← Finset.mul_sum] }
  -- 2. Final marker syndrome (D = 2t, w = L, width qL)
  obtain ⟨syndMark, hsyndMark⟩ := exists_vandermonde_syndrome (m - 1) L (2 * t) qL
    (le_trans hlogm1 (le_max_right _ _)) (le_max_left _ _) hpow_qL
  let Φ_markSynd : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (2 * t * qL) → ZMod 2) :=
    syndMark.comp
      ({ toFun := fun x j => B.extractMarker j x
         map_add' := fun x y => by ext j r; rfl
         map_smul' := fun c x => by ext j r; rfl } :
        (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (m - 1) → Fin L → ZMod 2))
  -- 3. Payload syndrome (D = 2t - 1, w = b, width qb)
  obtain ⟨syndPay, hsyndPay⟩ := exists_vandermonde_syndrome m b (2 * t - 1) qb
    (le_trans hlogm1 (le_max_right _ _)) (le_max_left _ _) hpow_qb
  let Φ_paySynd : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin ((2 * t - 1) * qb) → ZMod 2) :=
    syndPay.comp
      ({ toFun := fun x k => B.extractPayload k x
         map_add' := fun x y => by ext k r; simp [map_add]
         map_smul' := fun c x => by ext k r; simp [map_smul] } :
        (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → Fin b → ZMod 2))
  -- 4. Level-by-level group summary syndromes (H + 1 levels, H = 2 * Nat.clog 2 m + 2)
  set H := 2 * Nat.clog 2 (max (m - 1) 1) + 2
  have hH_le : H + 1 ≤ 2 * logm + 3 := by
    have : max (m - 1) 1 ≤ m := max_le (Nat.sub_le m 1) (by omega)
    have hclog := Nat.clog_mono_right 2 this
    omega
  have hex_lvl : ∀ ℓ : Fin (H + 1),
      ∃ (synd : (Fin (levelAt (m - 1) ℓ.1).v → Fin (2 * t) → ZMod 2) →ₗ[ZMod 2]
        (Fin (6 * t * qm) → ZMod 2)),
        ∀ x y, synd x = synd y →
          (Finset.univ.filter (fun i => x i ≠ y i)).card ≤ 6 * t → x = y := by
    intro ℓ
    exact exists_vandermonde_syndrome (levelAt (m - 1) ℓ.1).v (2 * t) (6 * t) qm
      (le_trans hlogm1 (le_max_right _ _)) (le_max_left _ _)
      ((levelAt_v_le (m - 1) ℓ.1).trans hpow_qm)
  let Φ_lvl : ∀ ℓ : Fin (H + 1), (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (6 * t * qm) → ZMod 2) :=
    fun ℓ => (hex_lvl ℓ).choose.comp
      ({ toFun := fun x i => markerSummary t (groupSum B (levelAt (m - 1) ℓ.1) i x)
         map_add' := fun x y => by ext i r; simp [map_add]
         map_smul' := fun c x => by ext i r; simp [map_smul] } :
        (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (levelAt (m - 1) ℓ.1).v → Fin (2 * t) → ZMod 2))
  -- Combine into subspace V = ker Φ_mark ⊓ ker Φ_markSynd ⊓ ker Φ_paySynd ⊓ ⨅ ℓ, ker (Φ_lvl ℓ)
  let V : Submodule (ZMod 2) (Fin n → ZMod 2) :=
    LinearMap.ker Φ_mark ⊓ LinearMap.ker Φ_markSynd ⊓ LinearMap.ker Φ_paySynd ⊓
      ⨅ ℓ ∈ (Finset.univ : Finset (Fin (H + 1))), LinearMap.ker (Φ_lvl ℓ)
  let u₀ : Fin n → ZMod 2 := B.baseWord (initMarker t)
  -- Prove CorrectsDeletions t (affineCode u₀ V)
  have hCorr : CorrectsDeletions t (affineCode u₀ V) := by
    intro x hx y hy hxy hsub
    have hdiff : x - y ∈ V := by
      have h1 : x - u₀ ∈ V := hx
      have h2 : y - u₀ ∈ V := hy
      have hsub_eq : x - y = (x - u₀) - (y - u₀) := by abel
      rw [hsub_eq]
      exact V.sub_mem h1 h2
    -- Extract all equalities from x - u₀ ∈ V and y - u₀ ∈ V
    have hx_valid : ∀ j : Fin (m - 1), polyDot (markerPoly t) (B.extractMarker j x) = 1 := by
      have hker : Φ_mark (x - u₀) = 0 := hx.1.1.1
      rw [map_sub, sub_eq_zero] at hker
      intro j
      have hj := congrFun hker j
      dsimp [Φ_mark] at hj
      rw [hj, B.extractMarker_baseWord, initMarker_valid]
    have hy_valid : ∀ j : Fin (m - 1), polyDot (markerPoly t) (B.extractMarker j y) = 1 := by
      have hker : Φ_mark (y - u₀) = 0 := hy.1.1.1
      rw [map_sub, sub_eq_zero] at hker
      intro j
      have hj := congrFun hker j
      dsimp [Φ_mark] at hj
      rw [hj, B.extractMarker_baseWord, initMarker_valid]
    have hmarkSynd_eq : Φ_markSynd x = Φ_markSynd y :=
      sub_eq_zero.mp (by rw [← map_sub]; exact hdiff.1.1.2)
    have hpaySynd_eq : Φ_paySynd x = Φ_paySynd y :=
      sub_eq_zero.mp (by rw [← map_sub]; exact hdiff.1.2)
    have hlvl_eq : ∀ ℓ : Fin (H + 1), Φ_lvl ℓ x = Φ_lvl ℓ y := by
      intro ℓ
      have hmem : x - y ∈ ⨅ ℓ ∈ (Finset.univ : Finset (Fin (H + 1))), LinearMap.ker (Φ_lvl ℓ) := hdiff.2
      rw [Submodule.mem_iInf] at hmem
      have hmem' := hmem ℓ
      rw [Submodule.mem_iInf] at hmem'
      exact sub_eq_zero.mp (by rw [← map_sub]; exact hmem' (Finset.mem_univ ℓ))
    -- Build alignment path P
    obtain ⟨P⟩ := exists_alignPath htn hsub
    -- Top-down induction: at every level ℓ : Fin (H + 1), all group summaries agree!
    have hsum_all : ∀ d : ℕ, (hd : d ≤ H) →
        let ℓ : Fin (H + 1) := ⟨H - d, by omega⟩
        ∀ i : Fin (levelAt (m - 1) ℓ.1).v,
          markerSummary t (groupSum B (levelAt (m - 1) ℓ.1) i x) =
          markerSummary t (groupSum B (levelAt (m - 1) ℓ.1) i y) := by
      intro d
      induction d with
      | zero =>
        intro _
        let ℓ : Fin (H + 1) := ⟨H, by omega⟩
        have hv2 : (levelAt (m - 1) H).v ≤ 2 := levelAt_v_top_le_two (m - 1)
        have hcard : (Finset.univ.filter (fun i : Fin (levelAt (m - 1) H).v =>
            markerSummary t (groupSum B (levelAt (m - 1) H) i x) ≠
            markerSummary t (groupSum B (levelAt (m - 1) H) i y))).card ≤ 6 * t := by
          calc _ ≤ (Finset.univ : Finset (Fin (levelAt (m - 1) H).v)).card := Finset.card_filter_le _ _
            _ = (levelAt (m - 1) H).v := Fintype.card_fin _
            _ ≤ 2 := hv2
            _ ≤ 6 * t := by omega
        have heq := (hex_lvl ℓ).choose_spec _ _ (hlvl_eq ℓ) hcard
        exact fun i => congrFun heq i
      | succ d ih =>
        intro hd
        have hparent_eq : ∀ p : Fin (levelAt (m - 1) (H - d)).v,
            markerSummary t (groupSum B (levelAt (m - 1) (H - d)) p x) =
            markerSummary t (groupSum B (levelAt (m - 1) (H - d)) p y) := ih (by omega)
        have hHd : H - d = (H - (d + 1)) + 1 := by omega
        rw [hHd] at hparent_eq
        let G_c := levelAt (m - 1) (H - (d + 1))
        let G_p := mergeLevel G_c
        -- Count unclean groups in G_p: at most 2 * t
        let badP : Finset (Fin G_p.v) := Finset.univ.filter (fun p =>
          ¬ P.isCleanSpan (groupSpanStart B G_p p) (groupSpanEnd B G_p p)
            (groupSpan_lt B G_p p) (groupSpan_end_le B G_p p))
        have hbadP_card : badP.card ≤ 2 * t := by
          let loP : Fin G_p.v → ℕ := fun p =>
            (P.stepOfX (groupSpanStart B G_p p) (by have := groupSpan_lt B G_p p; have := groupSpan_end_le B G_p p; omega)).1
          let hiP : Fin G_p.v → ℕ := fun p =>
            (P.stepOfX (groupSpanEnd B G_p p - 1) (by have := groupSpan_lt B G_p p; have := groupSpan_end_le B G_p p; omega)).1 + 1
          have hdisjP : Pairwise (fun p₁ p₂ : Fin G_p.v => hiP p₁ ≤ loP p₂ ∨ hiP p₂ ≤ loP p₁) := by
            intro p₁ p₂ hne
            wlog hlt : p₁ < p₂ generalizing p₁ p₂
            · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
            left
            have hord : G_p.hi p₁ ≤ G_p.lo p₂ := G_p.ordered p₁ p₂ hlt
            have h1 := G_p.lo_lt_hi p₁
            have hgap : groupSpanEnd B G_p p₁ - 1 < groupSpanStart B G_p p₂ := by
              unfold groupSpanEnd groupSpanStart
              have hms := B.markStart_strictMono (show G_p.hi p₁ - 1 < G_p.lo p₂ by omega)
              have := markerLen_pos t
              omega
            exact P.stepOfX_strictMono
              (by have := groupSpan_lt B G_p p₁; have := groupSpan_end_le B G_p p₁; omega)
              (by have := groupSpan_lt B G_p p₂; have := groupSpan_end_le B G_p p₂; omega)
              hgap
          refine P.card_disjoint_nondiag_le htn loP hiP hdisjP badP ?_
          intro p hp
          have hnot := (Finset.mem_filter.mp hp).2
          unfold AlignPath.isCleanSpan at hnot
          push Not at hnot
          rcases hnot with ⟨k, hk1, hk2, hnd⟩
          exact ⟨k, hk1, Nat.lt_succ_of_le hk2, hnd⟩
        -- Every differing child in G_c must have its parent in badP!
        let diffC : Finset (Fin G_c.v) := Finset.univ.filter (fun k =>
          markerSummary t (groupSum B G_c k x) ≠ markerSummary t (groupSum B G_c k y))
        have hdiff_card : diffC.card ≤ 6 * t := by
          have hsub : diffC ⊆ badP.biUnion (fun p => Finset.univ.filter (fun k : Fin G_c.v => parentOf G_c k = p)) := by
            intro k hk
            refine Finset.mem_biUnion.mpr ⟨parentOf G_c k, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            intro hcleanM
            have hp_eq : markerSummary t (groupSum B G_p (parentOf G_c k) x) =
                markerSummary t (groupSum B G_p (parentOf G_c k) y) := hparent_eq (parentOf G_c k)
            have hall_m := clean_group_markers_eq htn B G_p (parentOf G_c k) P
              hx_valid hy_valid hp_eq hcleanM
            have hsub_int := parentOf_interval_sub G_c k
            have hgs_eq : groupSum B G_c k x = groupSum B G_c k y := by
              dsimp [groupSum]
              refine Finset.sum_congr rfl fun j hj => ?_
              have hj' := (Finset.mem_filter.mp hj).2
              exact hall_m j (le_trans hsub_int.1 hj'.1) (lt_of_lt_of_le hj'.2 hsub_int.2)
            exact (Finset.mem_filter.mp hk).2 (congrArg (markerSummary t) hgs_eq)
          calc diffC.card
              ≤ (badP.biUnion (fun p => Finset.univ.filter (fun k : Fin G_c.v => parentOf G_c k = p))).card :=
                Finset.card_le_card hsub
            _ ≤ ∑ p ∈ badP, (Finset.univ.filter (fun k : Fin G_c.v => parentOf G_c k = p)).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ badP, 3 := Finset.sum_le_sum fun p _ => card_children_le_three G_c p
            _ = badP.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ 6 * t := by omega
        let ℓc : Fin (H + 1) := ⟨H - (d + 1), by omega⟩
        have heq := (hex_lvl ℓc).choose_spec _ _ (hlvl_eq ℓc) hdiff_card
        exact fun i => congrFun heq i
    -- At level 0 (singletons), all singleton summaries agree!
    have hsing_sum : ∀ j : Fin (m - 1),
        markerSummary t (B.extractMarker j x) = markerSummary t (B.extractMarker j y) := by
      have h0 : ∀ i : Fin (levelAt (m - 1) (H - H)).v,
          markerSummary t (groupSum B (levelAt (m - 1) (H - H)) i x) =
          markerSummary t (groupSum B (levelAt (m - 1) (H - H)) i y) := hsum_all H le_rfl
      rw [Nat.sub_self] at h0
      intro j
      have hj : markerSummary t (groupSum B (singletonLevel (m - 1)) j x) =
          markerSummary t (groupSum B (singletonLevel (m - 1)) j y) := h0 j
      have hgs_x : groupSum B (singletonLevel (m - 1)) j x = B.extractMarker j x := by
        dsimp [groupSum, singletonLevel]
        rw [Finset.sum_eq_single j]
        · intro k hk hkj
          have hk' := (Finset.mem_filter.mp hk).2
          exfalso; exact hkj (Fin.ext (by omega))
        · intro hnot
          exfalso; apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Nat.lt_succ_self _⟩
      have hgs_y : groupSum B (singletonLevel (m - 1)) j y = B.extractMarker j y := by
        dsimp [groupSum, singletonLevel]
        rw [Finset.sum_eq_single j]
        · intro k hk hkj
          have hk' := (Finset.mem_filter.mp hk).2
          exfalso; exact hkj (Fin.ext (by omega))
        · intro hnot
          exfalso; apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Nat.lt_succ_self _⟩
      rwa [hgs_x, hgs_y] at hj
    -- Every clean singleton agrees; at most 2 * t singletons are unclean, so final marker syndrome forces all markers equal!
    have hmark_eq : ∀ j : Fin (m - 1), B.extractMarker j x = B.extractMarker j y := by
      let G0 := singletonLevel (m - 1)
      let bad0 : Finset (Fin (m - 1)) := Finset.univ.filter (fun j =>
        ¬ P.isCleanSpan (groupSpanStart B G0 j) (groupSpanEnd B G0 j)
          (groupSpan_lt B G0 j) (groupSpan_end_le B G0 j))
      have hbad0_card : bad0.card ≤ 2 * t := by
        let lo0 : Fin (m - 1) → ℕ := fun j =>
          (P.stepOfX (groupSpanStart B G0 j) (by have := groupSpan_lt B G0 j; have := groupSpan_end_le B G0 j; omega)).1
        let hi0 : Fin (m - 1) → ℕ := fun j =>
          (P.stepOfX (groupSpanEnd B G0 j - 1) (by have := groupSpan_lt B G0 j; have := groupSpan_end_le B G0 j; omega)).1 + 1
        have hdisj0 : Pairwise (fun j₁ j₂ : Fin (m - 1) => hi0 j₁ ≤ lo0 j₂ ∨ hi0 j₂ ≤ lo0 j₁) := by
          intro j₁ j₂ hne
          wlog hlt : j₁ < j₂ generalizing j₁ j₂
          · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
          left
          have hgap : groupSpanEnd B G0 j₁ - 1 < groupSpanStart B G0 j₂ := by
            unfold groupSpanEnd groupSpanStart G0 singletonLevel
            dsimp only
            simp only [Nat.add_sub_cancel]
            have hms := B.markStart_strictMono hlt
            have := markerLen_pos t
            omega
          exact P.stepOfX_strictMono _ _ hgap
        refine P.card_disjoint_nondiag_le htn lo0 hi0 hdisj0 bad0 ?_
        intro j hj
        have hnot := (Finset.mem_filter.mp hj).2
        unfold AlignPath.isCleanSpan at hnot
        push Not at hnot
        rcases hnot with ⟨k, hk1, hk2, hnd⟩
        exact ⟨k, hk1, Nat.lt_succ_of_le hk2, hnd⟩
      have hdiff_sub : Finset.univ.filter (fun j : Fin (m - 1) => B.extractMarker j x ≠ B.extractMarker j y) ⊆ bad0 := by
        intro j hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hclean => ?_⟩
        have hgs_x : groupSum B G0 j x = B.extractMarker j x := by
          dsimp [groupSum, G0, singletonLevel]
          rw [Finset.sum_eq_single j]
          · intro k hk hkj; exfalso; have := (Finset.mem_filter.mp hk).2; exact hkj (Fin.ext (by omega))
          · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Nat.lt_succ_self _⟩)
        have hgs_y : groupSum B G0 j y = B.extractMarker j y := by
          dsimp [groupSum, G0, singletonLevel]
          rw [Finset.sum_eq_single j]
          · intro k hk hkj; exfalso; have := (Finset.mem_filter.mp hk).2; exact hkj (Fin.ext (by omega))
          · intro hnot; exfalso; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, Nat.lt_succ_self _⟩)
        have hF : markerSummary t (groupSum B G0 j x) = markerSummary t (groupSum B G0 j y) := by
          rw [hgs_x, hgs_y]; exact hsing_sum j
        exact (Finset.mem_filter.mp hj).2
          (clean_group_markers_eq htn B G0 j P hx_valid hy_valid hF hclean j le_rfl (Nat.lt_succ_self _))
      have hdiff_le : (Finset.univ.filter (fun j : Fin (m - 1) => B.extractMarker j x ≠ B.extractMarker j y)).card ≤ 2 * t :=
        (Finset.card_le_card hdiff_sub).trans hbad0_card
      have heq := hsyndMark _ _ hmarkSynd_eq hdiff_le
      exact fun j => congrFun heq j
    -- Differing payloads ≤ 2t - 1, so payload syndrome forces all payloads equal, hence x = y!
    have hpay_diff := card_differing_payloads_le ht1 htn B P hx_valid hmark_eq
    have hpay_eq : ∀ k : Fin m, B.extractPayload k x = B.extractPayload k y :=
      fun k => congrFun (hsyndPay _ _ hpaySynd_eq hpay_diff) k
    exact hxy (B.eq_of_markers_and_payloads_eq hmark_eq hpay_eq)
  -- Redundancy bound
  have hred : affineRedundancy V ≤
      (m - 1) + (2 * t - 1) * qb + 2 * t * qL + (2 * logm + 3) * (6 * t * qm) := by
    have h1 := affineRedundancy_inf_le (LinearMap.ker Φ_mark ⊓ LinearMap.ker Φ_markSynd ⊓ LinearMap.ker Φ_paySynd)
      (⨅ ℓ ∈ (Finset.univ : Finset (Fin (H + 1))), LinearMap.ker (Φ_lvl ℓ))
    have h2 := affineRedundancy_inf_le (LinearMap.ker Φ_mark ⊓ LinearMap.ker Φ_markSynd) (LinearMap.ker Φ_paySynd)
    have h3 := affineRedundancy_inf_le (LinearMap.ker Φ_mark) (LinearMap.ker Φ_markSynd)
    have h4 := affineRedundancy_biInf_le (Finset.univ : Finset (Fin (H + 1))) (fun ℓ => LinearMap.ker (Φ_lvl ℓ))
    have hkm := affineRedundancy_ker_le Φ_mark
    have hkms := affineRedundancy_ker_le Φ_markSynd
    have hkps := affineRedundancy_ker_le Φ_paySynd
    have hklvl : ∑ ℓ : Fin (H + 1), affineRedundancy (LinearMap.ker (Φ_lvl ℓ)) ≤ (H + 1) * (6 * t * qm) := by
      calc ∑ ℓ : Fin (H + 1), affineRedundancy (LinearMap.ker (Φ_lvl ℓ))
          ≤ ∑ _ℓ : Fin (H + 1), (6 * t * qm) := Finset.sum_le_sum fun ℓ _ => affineRedundancy_ker_le (Φ_lvl ℓ)
        _ = (H + 1) * (6 * t * qm) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hmul_le : (H + 1) * (6 * t * qm) ≤ (2 * logm + 3) * (6 * t * qm) :=
      Nat.mul_le_mul_right _ hH_le
    dsimp only [V]
    omega
  exact (minAffineRedundancy_le u₀ V hCorr).trans hred

/-! ### 6. Theorem 2: Matching asymptotic redundancy when `limsup t^5 / n < 32 / 9` -/

theorem nat_clog_two_le_logb (m : ℕ) (hm : 2 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have h1 : 2 ^ (Nat.clog 2 m - 1) < m := by
    have hcpos : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < m)
    exact hlt
  have h1r : (2 : ℝ) ^ (Nat.clog 2 m - 1) ≤ (m : ℝ) := by exact_mod_cast (le_of_lt h1)
  have hlog : ((Nat.clog 2 m - 1 : ℕ) : ℝ) ≤ Real.logb 2 (m : ℝ) := by
    calc ((Nat.clog 2 m - 1 : ℕ) : ℝ)
        = Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 m - 1)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
      _ ≤ Real.logb 2 (m : ℝ) := Real.logb_le_logb_of_le (by norm_num) (pow_pos (by norm_num) _) h1r
  have hcpos : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
  have hcast : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := Nat.cast_sub hcpos
  linarith

set_option maxHeartbeats 800000 in
/-- **Theorem 2 (Part 1)** (`th:upper`): For every sequence `1 ≤ t(n) ≤ n` with
`limsup_{n → ∞} t(n)^5 / n < 32 / 9`,
`A_{t(n)}(n) ≤ 2 √(s n) + O(t^2 log₂ n + t (log₂ n)^2)`. -/
theorem affine_deletion_achievability (t : ℕ → ℕ)
    (ht1 : ∀ᶠ n in atTop, 1 ≤ t n) (htn : ∀ᶠ n in atTop, t n ≤ n)
    (hlim : ∃ θ : ℝ, θ < 32 / 9 ∧ ∀ᶠ n : ℕ in atTop, ((t n : ℝ) ^ 5) / (n : ℝ) ≤ θ) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      (minAffineRedundancy n (t n) : ℝ) ≤
        2 * Real.sqrt (((2 * t n - 1 : ℕ) : ℝ) * (n : ℝ)) +
          C * ((t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) + (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) := by
  rcases hlim with ⟨θ, hθ_lt, hθ_ev⟩
  -- Pick η > 0 so that (3√2 / 8) * √θ < 1 - η
  have hθ_nonneg : 0 ≤ θ := by
    rcases (hθ_ev.and (eventually_gt_atTop (0 : ℕ))).exists with ⟨n, hn1, hn2⟩
    exact le_trans (by positivity) hn1
  have hfrac_lt : (3 * Real.sqrt 2 / 8) * Real.sqrt θ < 1 := by
    have hsq : ((3 * Real.sqrt 2 / 8) * Real.sqrt θ) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hθ_nonneg]
      nlinarith
    have hnn : 0 ≤ (3 * Real.sqrt 2 / 8) * Real.sqrt θ := by positivity
    nlinarith
  set η : ℝ := (1 - (3 * Real.sqrt 2 / 8) * Real.sqrt θ) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  -- Choose C = 200 (ample for all lower-order terms!)
  refine ⟨200, ?_⟩
  -- For sufficiently large n:
  -- 1. t n ≤ 2 * n^(1/5), so t^3 / n → 0, hence (m - 1) * L + m ≤ n and b ≥ ⌈log₂ m⌉
  -- 2. Apply variable_marker_code_bound with m = ⌊√(s n)⌋₊
  have hN_large : ∀ᶠ n : ℕ in atTop,
      (4 : ℝ) ≤ Real.logb 2 (n : ℝ) ∧
      (16 : ℝ) ≤ (n : ℝ) ∧
      (3 * Real.sqrt 2 / 8) * Real.sqrt θ + (20 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 5) ≤ 1 - η ∧
      (2 : ℝ) * Real.logb 2 (n : ℝ) + 4 ≤ η * (n : ℝ) ^ ((2 : ℝ) / 5) / 2 := by
    have h1 : ∀ᶠ n : ℕ in atTop, (4 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn
      have hn16 : (2 : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hn
      calc (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) := by
            rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]; norm_num
        _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hn16
    have h2 : ∀ᶠ n : ℕ in atTop, (16 : ℝ) ≤ (n : ℝ) := by
      filter_upwards [eventually_ge_atTop (16 : ℕ)] with n hn; exact_mod_cast hn
    have h3 : Tendsto (fun n : ℕ => (20 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 5)) atTop (𝓝 0) := by
      have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
      exact tendsto_const_nhds.div_atTop hp
    have h3' : ∀ᶠ n : ℕ in atTop, (20 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 5) ≤ η :=
      h3.eventually (Iic_mem_nhds hη_pos)
    -- log₂ n / n^(2/5) → 0
    have h4 : Tendsto (fun n : ℕ => (2 * Real.logb 2 (n : ℝ) + 4) / (n : ℝ) ^ ((2 : ℝ) / 5)) atTop (𝓝 0) := by
      have hlog_div : Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 5)) atTop (𝓝 0) := by
        -- Use Real.log x ≤ 5 * x^(1/5) for x > 0
        refine squeeze_zero_norm' (a := fun n : ℕ => (5 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 5)) ?_ ?_
        · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
          have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
          have hlog_le : Real.log (n : ℝ) ≤ 5 * (n : ℝ) ^ ((1 : ℝ) / 5) := by
            have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (1 / 5))
            rw [Real.log_rpow hn0] at h
            linarith
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hn0 _) (Real.rpow_pos_of_pos hn0 _)]
          calc Real.log (n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5)
              ≤ (5 * (n : ℝ) ^ ((1 : ℝ) / 5)) * (n : ℝ) ^ ((1 : ℝ) / 5) :=
                mul_le_mul_of_nonneg_right hlog_le (le_of_lt (Real.rpow_pos_of_pos hn0 _))
            _ = 5 * ((n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by ring
            _ = 5 * (n : ℝ) ^ ((2 : ℝ) / 5) := by
                rw [← Real.rpow_add hn0]; norm_num
        · have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ ((1 : ℝ) / 5)) atTop atTop :=
            (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 5)).comp tendsto_natCast_atTop_atTop
          exact tendsto_const_nhds.div_atTop hp
      have hlogb_div : Tendsto (fun n : ℕ => Real.logb 2 (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 5)) atTop (𝓝 0) := by
        have : (fun n : ℕ => Real.logb 2 (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 5)) =
            (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 5)) / Real.log 2) := by
          ext n; rw [Real.logb, div_right_comm]
        rw [this]
        simpa using hlog_div.div_const (Real.log 2)
      have hc_div : Tendsto (fun n : ℕ => (4 : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 5)) atTop (𝓝 0) := by
        have hp : Tendsto (fun n : ℕ => (n : ℝ) ^ ((2 : ℝ) / 5)) atTop atTop :=
          (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 5)).comp tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hp
      have hsum := (hlogb_div.const_mul 2).add hc_div
      have heq : (fun n : ℕ => (2 * Real.logb 2 (n : ℝ) + 4) / (n : ℝ) ^ ((2 : ℝ) / 5)) =
          (fun n : ℕ => 2 * (Real.logb 2 (n : ℝ) / (n : ℝ) ^ ((2 : ℝ) / 5)) +
            4 / (n : ℝ) ^ ((2 : ℝ) / 5)) := by
        ext n; ring
      rw [heq]
      simpa using hsum
    have h4' : ∀ᶠ n : ℕ in atTop,
        (2 * Real.logb 2 (n : ℝ) + 4) / (n : ℝ) ^ ((2 : ℝ) / 5) ≤ η / 2 :=
      h4.eventually (Iic_mem_nhds (by linarith))
    filter_upwards [h1, h2, h3', h4'] with n hn1 hn2 hn3 hn4
    refine ⟨hn1, hn2, by dsimp [η] at hn3 ⊢; linarith, ?_⟩
    have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
    have hrp : (0 : ℝ) < (n : ℝ) ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hn0 _
    rw [div_le_iff₀ hrp] at hn4
    linarith
  filter_upwards [ht1, htn, hθ_ev, hN_large] with n h1n hnn hθn ⟨hlog4, hn16, hfit_r, hpay_r⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  set s := 2 * t n - 1
  have hs1 : 1 ≤ s := by omega
  have hs_le_2t : (s : ℝ) ≤ 2 * (t n : ℝ) := by
    have : s ≤ 2 * t n := by omega
    exact_mod_cast this
  -- Bound t n ≤ 2 * n^(1/5)
  have ht_rpow : (t n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 5) := by
    have h5 : (t n : ℝ) ^ 5 ≤ 4 * (n : ℝ) := by
      have : (t n : ℝ) ^ 5 ≤ θ * (n : ℝ) := (div_le_iff₀ hn_pos).mp hθn
      nlinarith
    have h25 : (4 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
    have hpow : (t n : ℝ) ^ (5 : ℕ) ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul (le_of_lt hn_pos)]
      norm_num
      nlinarith
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow
  -- Choose m = ⌊√(s * n)⌋₊
  set m := ⌊Real.sqrt ((s : ℝ) * (n : ℝ))⌋₊
  have hsn_ge16 : (16 : ℝ) ≤ (s : ℝ) * (n : ℝ) := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    nlinarith
  have hsqrt_ge4 : (4 : ℝ) ≤ Real.sqrt ((s : ℝ) * (n : ℝ)) := by
    have : Real.sqrt 16 ≤ Real.sqrt ((s : ℝ) * (n : ℝ)) := Real.sqrt_le_sqrt hsn_ge16
    have h16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hm_ge4 : 4 ≤ m := Nat.le_floor hsqrt_ge4
  have hm_le_sqrt : (m : ℝ) ≤ Real.sqrt ((s : ℝ) * (n : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
  have hm_gt_sqrt : Real.sqrt ((s : ℝ) * (n : ℝ)) - 1 < (m : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt ((s : ℝ) * (n : ℝ)))
    linarith
  have hm_le_n : m ≤ 2 * n := by
    have h1 : (s : ℝ) * (n : ℝ) ≤ 4 * (n : ℝ) ^ 2 := by
      have htn_r : (t n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnn
      nlinarith
    have h2 : Real.sqrt ((s : ℝ) * (n : ℝ)) ≤ 2 * (n : ℝ) := by
      calc Real.sqrt ((s : ℝ) * (n : ℝ)) ≤ Real.sqrt ((2 * (n : ℝ)) ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith)
        _ = 2 * (n : ℝ) := Real.sqrt_sq (by positivity)
    exact Nat.floor_le_of_le (by exact_mod_cast h2)
  -- Bound L ≤ (3/8) t^2 + (3/4) t + 2
  set L := markerLen (t n)
  have hL_bound : (L : ℝ) ≤ (3 / 8 : ℝ) * (t n : ℝ) ^ 2 + (3 / 4 : ℝ) * (t n : ℝ) + 2 := by
    have h8 := markerLen_bound (t n)
    have hL1 := markerLen_pos (t n)
    have h8r : (8 : ℝ) * ((L : ℝ) - 1) ≤ 3 * (t n : ℝ) ^ 2 + 6 * (t n : ℝ) + 3 := by
      have hsub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := Nat.cast_sub hL1
      have hcast : (8 : ℝ) * ((L - 1 : ℕ) : ℝ) ≤ 3 * (t n : ℝ) * (t n : ℝ) + 6 * (t n : ℝ) + 3 := by
        exact_mod_cast h8
      rw [hsub] at hcast
      linarith
    linarith
  -- Show m * L ≤ (1 - η) * n (and hence m + (m - 1) * L ≤ n)
  have hmL_le : (m : ℝ) * (L : ℝ) ≤ (1 - η) * (n : ℝ) := by
    have hsqrt_sn : Real.sqrt ((s : ℝ) * (n : ℝ)) ≤ Real.sqrt 2 * Real.sqrt ((t n : ℝ) * (n : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have ht_n_bound : Real.sqrt ((t n : ℝ) * (n : ℝ)) * (t n : ℝ) ^ 2 ≤ Real.sqrt θ * (n : ℝ) := by
      have hsq : (Real.sqrt ((t n : ℝ) * (n : ℝ)) * (t n : ℝ) ^ 2) ^ 2 ≤ (Real.sqrt θ * (n : ℝ)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hθ_nonneg]
        have h5 : (t n : ℝ) ^ 5 ≤ θ * (n : ℝ) := (div_le_iff₀ hn_pos).mp hθn
        calc (t n : ℝ) * (n : ℝ) * ((t n : ℝ) ^ 2) ^ 2
            = (t n : ℝ) ^ 5 * (n : ℝ) := by ring
          _ ≤ (θ * (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right h5 (le_of_lt hn_pos)
          _ = θ * (n : ℝ) ^ 2 := by ring
      have hnn1 : 0 ≤ Real.sqrt ((t n : ℝ) * (n : ℝ)) * (t n : ℝ) ^ 2 := by positivity
      have hnn2 : 0 ≤ Real.sqrt θ * (n : ℝ) := by positivity
      nlinarith
    -- Also bound lower-order term: √(2 t n) * ((3/4) t + 2) ≤ 20 * n^(4/5) = (20 / n^(1/5)) * n
    have hlow : Real.sqrt 2 * Real.sqrt ((t n : ℝ) * (n : ℝ)) * ((3 / 4 : ℝ) * (t n : ℝ) + 2) ≤
        ((20 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 5)) * (n : ℝ) := by
      have hrp1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 5) := Real.one_le_rpow (by linarith) (by norm_num)
      have ht_ge1 : (1 : ℝ) ≤ (t n : ℝ) := by exact_mod_cast h1n
      have hterm1 : Real.sqrt ((t n : ℝ) * (n : ℝ)) ≤ Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 5) := by
        have hsq : (Real.sqrt ((t n : ℝ) * (n : ℝ))) ^ 2 ≤ (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 5)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by norm_num),
            ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 5)) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
          norm_num
          have h15 : (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) = (n : ℝ) ^ ((6 : ℝ) / 5) := by
            rw [show (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ (1 : ℝ) by
              rw [Real.rpow_one], ← Real.rpow_add hn_pos]; norm_num
          calc (t n : ℝ) * (n : ℝ) ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 5)) * (n : ℝ) :=
                mul_le_mul_of_nonneg_right ht_rpow (le_of_lt hn_pos)
            _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ)) := by ring
            _ = 2 * (n : ℝ) ^ ((6 : ℝ) / 5) := by rw [h15]
        have hnn2 : 0 ≤ Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 5) := by positivity
        nlinarith [Real.sqrt_nonneg ((t n : ℝ) * (n : ℝ))]
      have hterm2 : (3 / 4 : ℝ) * (t n : ℝ) + 2 ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 5) := by linarith
      have hprod : Real.sqrt 2 * Real.sqrt ((t n : ℝ) * (n : ℝ)) * ((3 / 4 : ℝ) * (t n : ℝ) + 2) ≤
          Real.sqrt 2 * (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 5)) * (4 * (n : ℝ) ^ ((1 : ℝ) / 5)) := by
        refine mul_le_mul ?_ hterm2 (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hterm1 (Real.sqrt_nonneg 2)
      have hsimp : Real.sqrt 2 * (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 5)) * (4 * (n : ℝ) ^ ((1 : ℝ) / 5)) =
          8 * (n : ℝ) ^ ((4 : ℝ) / 5) := by
        have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hr : (n : ℝ) ^ ((3 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 5) = (n : ℝ) ^ ((4 : ℝ) / 5) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        calc Real.sqrt 2 * (Real.sqrt 2 * (n : ℝ) ^ ((3 : ℝ) / 5)) * (4 * (n : ℝ) ^ ((1 : ℝ) / 5))
            = (Real.sqrt 2 * Real.sqrt 2) * 4 * ((n : ℝ) ^ ((3 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by ring
          _ = 8 * (n : ℝ) ^ ((4 : ℝ) / 5) := by rw [h2, hr]; ring
      have hdiv_eq : ((20 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 5)) * (n : ℝ) = 20 * (n : ℝ) ^ ((4 : ℝ) / 5) := by
        have hrp_pos : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 5) := Real.rpow_pos_of_pos hn_pos _
        rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt hrp_pos)]
        have hr : (n : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 5) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        calc 20 * (n : ℝ) = 20 * ((n : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by rw [hr]
          _ = 20 * (n : ℝ) ^ ((4 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 5) := by ring
      have hnn45 : 0 ≤ (n : ℝ) ^ ((4 : ℝ) / 5) := le_of_lt (Real.rpow_pos_of_pos hn_pos _)
      linarith
    calc (m : ℝ) * (L : ℝ)
        ≤ (Real.sqrt 2 * Real.sqrt ((t n : ℝ) * (n : ℝ))) *
            ((3 / 8 : ℝ) * (t n : ℝ) ^ 2 + ((3 / 4 : ℝ) * (t n : ℝ) + 2)) := by
          refine mul_le_mul (hm_le_sqrt.trans hsqrt_sn) (by linarith) (Nat.cast_nonneg L) (by positivity)
      _ = (3 * Real.sqrt 2 / 8) * (Real.sqrt ((t n : ℝ) * (n : ℝ)) * (t n : ℝ) ^ 2) +
          Real.sqrt 2 * Real.sqrt ((t n : ℝ) * (n : ℝ)) * ((3 / 4 : ℝ) * (t n : ℝ) + 2) := by ring
      _ ≤ (3 * Real.sqrt 2 / 8) * (Real.sqrt θ * (n : ℝ)) +
          ((20 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 5)) * (n : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_left ht_n_bound (by positivity)) hlow
      _ = ((3 * Real.sqrt 2 / 8) * Real.sqrt θ + (20 : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 5)) * (n : ℝ) := by ring
      _ ≤ (1 - η) * (n : ℝ) := mul_le_mul_of_nonneg_right hfit_r (le_of_lt hn_pos)
  -- Bound m ≤ 2 * n^(3/5)
  have hm_le_2n35 : (m : ℝ) ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 5) := by
    have hsq : (Real.sqrt ((s : ℝ) * (n : ℝ))) ^ 2 ≤ (2 * (n : ℝ) ^ ((3 : ℝ) / 5)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow,
        ← Real.rpow_natCast ((n : ℝ) ^ ((3 : ℝ) / 5)) 2, ← Real.rpow_mul (le_of_lt hn_pos)]
      norm_num
      have h15 : (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) = (n : ℝ) ^ ((6 : ℝ) / 5) := by
        rw [show (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ (1 : ℝ) by
          rw [Real.rpow_one], ← Real.rpow_add hn_pos]; norm_num
      calc (s : ℝ) * (n : ℝ) ≤ (2 * (t n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hs_le_2t (le_of_lt hn_pos)
        _ ≤ (2 * (2 * (n : ℝ) ^ ((1 : ℝ) / 5))) * (n : ℝ) := by
            nlinarith only [ht_rpow, hn_pos]
        _ = 4 * ((n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ)) := by ring
        _ = 4 * (n : ℝ) ^ ((6 : ℝ) / 5) := by rw [h15]
    have hnn : 0 ≤ 2 * (n : ℝ) ^ ((3 : ℝ) / 5) := by positivity
    nlinarith only [hsq, hnn, hm_le_sqrt, Real.sqrt_nonneg ((s : ℝ) * (n : ℝ))]
  -- Check m + (m - 1) * L ≤ n
  have hfit : m + (m - 1) * L ≤ n := by
    have hL1 := markerLen_pos (t n)
    have h1 : (m : ℝ) + ((m : ℝ) - 1) * (L : ℝ) ≤ (n : ℝ) := by
      have hm_le_ηn : (m : ℝ) ≤ η * (n : ℝ) := by
        have h25 : 4 ≤ η * (n : ℝ) ^ ((2 : ℝ) / 5) / 2 := by linarith only [hlog4, hpay_r]
        have hr : (n : ℝ) ^ ((3 : ℝ) / 5) * (n : ℝ) ^ ((2 : ℝ) / 5) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        have hrp35 : 0 ≤ (n : ℝ) ^ ((3 : ℝ) / 5) := le_of_lt (Real.rpow_pos_of_pos hn_pos _)
        have hmul : (n : ℝ) ^ ((3 : ℝ) / 5) * 4 ≤ (n : ℝ) ^ ((3 : ℝ) / 5) * (η * (n : ℝ) ^ ((2 : ℝ) / 5) / 2) :=
          mul_le_mul_of_nonneg_left h25 hrp35
        have hmul_rhs : (n : ℝ) ^ ((3 : ℝ) / 5) * (η * (n : ℝ) ^ ((2 : ℝ) / 5) / 2) = η * (n : ℝ) / 2 := by
          calc (n : ℝ) ^ ((3 : ℝ) / 5) * (η * (n : ℝ) ^ ((2 : ℝ) / 5) / 2)
              = η * ((n : ℝ) ^ ((3 : ℝ) / 5) * (n : ℝ) ^ ((2 : ℝ) / 5)) / 2 := by ring
            _ = η * (n : ℝ) / 2 := by rw [hr]
        rw [hmul_rhs] at hmul
        nlinarith only [hm_le_2n35, hmul, hrp35, hη_pos, hn_pos]
      have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      nlinarith only [hmL_le, hm_le_ηn, hL_ge1]
    have hcast : ((m + (m - 1) * L : ℕ) : ℝ) = (m : ℝ) + ((m : ℝ) - 1) * (L : ℝ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
    rw [← hcast] at h1
    exact_mod_cast h1
  -- Apply variable_marker_code_bound!
  set b := (n - (m - 1) * L + m - 1) / m
  have hcode := variable_marker_code_bound h1n hnn (by omega : 2 ≤ m) hfit
  have hcode_r : (minAffineRedundancy n (t n) : ℝ) ≤
      ((m - 1 : ℕ) : ℝ) + (s : ℝ) * max (b : ℝ) (Nat.clog 2 m : ℝ) +
      2 * (t n : ℝ) * max (L : ℝ) (Nat.clog 2 m : ℝ) +
      (2 * (Nat.clog 2 m : ℝ) + 3) * (6 * (t n : ℝ) * max (2 * (t n : ℝ)) (Nat.clog 2 m : ℝ)) := by
    have hcast : (minAffineRedundancy n (t n) : ℝ) ≤
        (((m - 1) + s * max b (Nat.clog 2 m) +
          2 * t n * max L (Nat.clog 2 m) +
          (2 * Nat.clog 2 m + 3) * (6 * t n * max (2 * t n) (Nat.clog 2 m)) : ℕ) : ℝ) := by
      exact_mod_cast hcode
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_max, Nat.cast_ofNat] using hcast
  -- Bound Nat.clog 2 m ≤ 2 * log₂ n
  have hlogm_le : (Nat.clog 2 m : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
    have h1 := nat_clog_two_le_logb m (by omega)
    have h2 : Real.logb 2 (m : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < m)) (by exact_mod_cast hm_le_n)
    rw [Real.logb_mul (by norm_num) (ne_of_gt hn_pos), Real.logb_self_eq_one (by norm_num)] at h2
    linarith
  -- Show b ≥ Nat.clog 2 m so max b (Nat.clog 2 m) = b ≤ n/m - L + L/m + 1
  have hb_ge_logm : Nat.clog 2 m ≤ b := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hrem_ge : η * (n : ℝ) ≤ ((n - (m - 1) * L : ℕ) : ℝ) := by
      have hsub_le : (m - 1) * L ≤ n := by omega
      rw [Nat.cast_sub hsub_le, Nat.cast_mul, Nat.cast_sub (by omega)]
      simp only [Nat.cast_one]
      have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
      nlinarith only [hmL_le, hL0]
    have hb_r : (Nat.clog 2 m : ℝ) ≤ (b : ℝ) := by
      have hdiv : (n - (m - 1) * L : ℝ) / (m : ℝ) ≤ (b : ℝ) := by
        have h1 : n - (m - 1) * L ≤ m * b := by
          have hmod := Nat.div_add_mod (n - (m - 1) * L + m - 1) m
          have hlt := Nat.mod_lt (n - (m - 1) * L + m - 1) (by omega : 0 < m)
          change m * b + _ = _ at hmod
          omega
        rw [div_le_iff₀ hm_pos]
        have h1r : ((n - (m - 1) * L : ℕ) : ℝ) ≤ (m : ℝ) * (b : ℝ) := by exact_mod_cast h1
        have hsub_le : (m - 1) * L ≤ n := by omega
        have hsub_eq : (n : ℝ) - ((m : ℝ) - 1) * (L : ℝ) = ((n - (m - 1) * L : ℕ) : ℝ) := by
          rw [Nat.cast_sub hsub_le, Nat.cast_mul, Nat.cast_sub (by omega)]; simp
        rw [hsub_eq, mul_comm (b : ℝ) (m : ℝ)]
        exact h1r
      have hη_div : η * (n : ℝ) ^ ((2 : ℝ) / 5) / 2 ≤ ((n - (m - 1) * L : ℕ) : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos]
        have hr : (n : ℝ) ^ ((2 : ℝ) / 5) * (n : ℝ) ^ ((3 : ℝ) / 5) = (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
        calc η * (n : ℝ) ^ ((2 : ℝ) / 5) / 2 * (m : ℝ)
            ≤ η * (n : ℝ) ^ ((2 : ℝ) / 5) / 2 * (2 * (n : ℝ) ^ ((3 : ℝ) / 5)) :=
              mul_le_mul_of_nonneg_left hm_le_2n35 (by positivity)
          _ = η * ((n : ℝ) ^ ((2 : ℝ) / 5) * (n : ℝ) ^ ((3 : ℝ) / 5)) := by ring
          _ = η * (n : ℝ) := by rw [hr]
          _ ≤ ((n - (m - 1) * L : ℕ) : ℝ) := hrem_ge
      have hsub_eq : (n : ℝ) - ((m : ℝ) - 1) * (L : ℝ) = ((n - (m - 1) * L : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega : (m - 1) * L ≤ n), Nat.cast_mul, Nat.cast_sub (by omega)]; simp
      rw [← hsub_eq] at hη_div
      linarith only [hlogm_le, hpay_r, hη_div, hdiv]
    exact_mod_cast hb_r
  have hb_le : (b : ℝ) ≤ (n : ℝ) / (m : ℝ) - (L : ℝ) + (L : ℝ) / (m : ℝ) + 1 := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h1 : m * b ≤ n - (m - 1) * L + m - 1 := Nat.mul_div_le _ m
    have h1r : (m : ℝ) * (b : ℝ) ≤ (n : ℝ) - ((m : ℝ) - 1) * (L : ℝ) + (m : ℝ) - 1 := by
      have hcast : ((m * b : ℕ) : ℝ) ≤ ((n - (m - 1) * L + m - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      have hsub_le : (m - 1) * L ≤ n := by omega
      rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub hsub_le,
        Nat.cast_mul, Nat.cast_sub (by omega)] at hcast
      simp only [Nat.cast_one] at hcast
      linarith only [hcast]
    have h2 : (b : ℝ) ≤ ((n : ℝ) - ((m : ℝ) - 1) * (L : ℝ) + (m : ℝ)) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; linarith only [h1r]
    have h3 : ((n : ℝ) - ((m : ℝ) - 1) * (L : ℝ) + (m : ℝ)) / (m : ℝ) =
        (n : ℝ) / (m : ℝ) - (L : ℝ) + (L : ℝ) / (m : ℝ) + 1 := by
      field_simp [ne_of_gt hm_pos]; ring
    linarith only [h2, h3]
  -- Assemble the algebraic bound:
  -- m - 1 + s * b + 2 t * max(L, logm) + (2 logm + 3) * (6 t * max(2t, logm))
  -- ≤ 2 √(sn) + 200 * (t^2 log₂ n + t (log₂ n)^2)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hamgm : (m : ℝ) + (s : ℝ) * (n : ℝ) / (m : ℝ) ≤ 2 * Real.sqrt ((s : ℝ) * (n : ℝ)) + 1 := by
    have hdiff : ((m : ℝ) - Real.sqrt ((s : ℝ) * (n : ℝ))) ^ 2 ≤ 1 := by
      have h1 : Real.sqrt ((s : ℝ) * (n : ℝ)) - (m : ℝ) ≤ 1 := by linarith only [hm_gt_sqrt]
      have h2 : 0 ≤ Real.sqrt ((s : ℝ) * (n : ℝ)) - (m : ℝ) := by linarith only [hm_le_sqrt]
      nlinarith only [h1, h2]
    have hsq : Real.sqrt ((s : ℝ) * (n : ℝ)) ^ 2 = (s : ℝ) * (n : ℝ) := Real.sq_sqrt (by positivity)
    have hmul : ((m : ℝ) + (s : ℝ) * (n : ℝ) / (m : ℝ) - 2 * Real.sqrt ((s : ℝ) * (n : ℝ))) * (m : ℝ) =
        ((m : ℝ) - Real.sqrt ((s : ℝ) * (n : ℝ))) ^ 2 := by
      field_simp [ne_of_gt hm_pos]
      linarith only [hsq]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    nlinarith only [hdiff, hmul, hm1]
  have hs_le_m : (s : ℝ) ≤ (m : ℝ) := by
    have h1 : (s : ℝ) ^ 2 ≤ (s : ℝ) * (n : ℝ) := by
      have htn_r : (t n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnn
      have hs_r : (s : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 5) * 2 := by linarith
      have hrp : (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) / 4 := by
        have h16 : (4 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) := by
          have hpow : (4 * (n : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) ≤ (n : ℝ) ^ (5 : ℕ) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul (le_of_lt hn_pos)]
            norm_num
            have h2 : (256 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [hn16]
            have h4 : (1024 : ℝ) ≤ (n : ℝ) ^ 4 := by nlinarith only [h2]
            nlinarith only [h4, hn_pos]
          exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (le_of_lt hn_pos) hpow
        linarith only [h16]
      nlinarith only [hs_r, hrp, (Nat.cast_nonneg s : (0 : ℝ) ≤ (s : ℝ))]
    have h2 : (s : ℝ) ≤ Real.sqrt ((s : ℝ) * (n : ℝ)) := by
      calc (s : ℝ) = Real.sqrt ((s : ℝ) ^ 2) := (Real.sqrt_sq (Nat.cast_nonneg s)).symm
        _ ≤ Real.sqrt ((s : ℝ) * (n : ℝ)) := Real.sqrt_le_sqrt h1
    have hs_nat : s ≤ m := Nat.le_floor h2
    exact_mod_cast hs_nat
  have hmax_b : max (b : ℝ) (Nat.clog 2 m : ℝ) = (b : ℝ) :=
    max_eq_left (by exact_mod_cast hb_ge_logm)
  have ht_ge1 : (1 : ℝ) ≤ (t n : ℝ) := by exact_mod_cast h1n
  have hL_le_4t2 : (L : ℝ) ≤ 4 * (t n : ℝ) ^ 2 := by nlinarith only [hL_bound, ht_ge1]
  have hmax_L : max (L : ℝ) (Nat.clog 2 m : ℝ) ≤ (L : ℝ) + 2 * Real.logb 2 (n : ℝ) := by
    apply max_le
    · linarith only [hlog4]
    · linarith only [hlogm_le, (Nat.cast_nonneg L : (0 : ℝ) ≤ (L : ℝ))]
  have hmax_2t : max (2 * (t n : ℝ)) (Nat.clog 2 m : ℝ) ≤ 2 * (t n : ℝ) + 2 * Real.logb 2 (n : ℝ) := by
    apply max_le
    · linarith only [hlog4]
    · linarith only [hlogm_le, ht_ge1]
  have hs_eq : (s : ℝ) = 2 * (t n : ℝ) - 1 := by
    have : s = 2 * t n - 1 := rfl
    rw [this, Nat.cast_sub (by omega)]; push_cast; rfl
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := Nat.cast_sub (by omega)
  have hsL_div : (s : ℝ) * ((L : ℝ) / (m : ℝ)) ≤ (L : ℝ) := by
    rw [mul_div_assoc', div_le_iff₀ hm_pos, mul_comm (L : ℝ) (m : ℝ)]
    exact mul_le_mul_of_nonneg_right hs_le_m (Nat.cast_nonneg L)
  have hsb : (s : ℝ) * (b : ℝ) ≤ (s : ℝ) * (n : ℝ) / (m : ℝ) - (s : ℝ) * (L : ℝ) + (L : ℝ) + (s : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hb_le (Nat.cast_nonneg s)
    have h2 : (s : ℝ) * ((n : ℝ) / (m : ℝ) - (L : ℝ) + (L : ℝ) / (m : ℝ) + 1) =
        (s : ℝ) * (n : ℝ) / (m : ℝ) - (s : ℝ) * (L : ℝ) + (s : ℝ) * ((L : ℝ) / (m : ℝ)) + (s : ℝ) := by ring
    linarith only [h1, h2, hsL_div]
  have h2tL : 2 * (t n : ℝ) * max (L : ℝ) (Nat.clog 2 m : ℝ) - (s : ℝ) * (L : ℝ) ≤
      (L : ℝ) + 4 * (t n : ℝ) * Real.logb 2 (n : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hmax_L (by positivity : 0 ≤ 2 * (t n : ℝ))
    rw [hs_eq]
    linarith only [h1]
  have hlvl_term : (2 * (Nat.clog 2 m : ℝ) + 3) * (6 * (t n : ℝ) * max (2 * (t n : ℝ)) (Nat.clog 2 m : ℝ)) ≤
      120 * ((t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) + (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) := by
    have h1 : 2 * (Nat.clog 2 m : ℝ) + 3 ≤ 5 * Real.logb 2 (n : ℝ) := by linarith only [hlogm_le, hlog4]
    have h2 : 6 * (t n : ℝ) * max (2 * (t n : ℝ)) (Nat.clog 2 m : ℝ) ≤
        12 * (t n : ℝ) ^ 2 + 12 * (t n : ℝ) * Real.logb 2 (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hmax_2t (by positivity : 0 ≤ 6 * (t n : ℝ))
      linarith only [this]
    have hprod := mul_le_mul h1 h2 (by positivity) (by positivity)
    have hnn1 : 0 ≤ (t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) := by positivity
    have hnn2 : 0 ≤ (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by positivity
    linarith only [hprod, hnn1, hnn2]
  have hrem_terms : 2 * (L : ℝ) + (s : ℝ) + 4 * (t n : ℝ) * Real.logb 2 (n : ℝ) ≤
      80 * ((t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) + (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) := by
    have h1 : (L : ℝ) ≤ (t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) := by nlinarith only [hL_le_4t2, hlog4]
    have h2 : (s : ℝ) ≤ (t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) := by nlinarith only [hs_le_2t, ht_ge1, hlog4]
    have h3 : 4 * (t n : ℝ) * Real.logb 2 (n : ℝ) ≤ (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by
      have h4log : 4 * Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith only [hlog4]
      have := mul_le_mul_of_nonneg_left h4log (by linarith only [ht_ge1] : (0 : ℝ) ≤ (t n : ℝ))
      linarith only [this]
    have hnn1 : 0 ≤ (t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) := by positivity
    have hnn2 : 0 ≤ (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by positivity
    linarith only [h1, h2, h3, hnn1, hnn2]
  rw [hmax_b, hm_sub] at hcode_r
  linarith only [hcode_r, hamgm, hsb, h2tL, hlvl_term, hrem_terms]

/-- **Theorem 2 (Part 2)** (`th:upper`): Asymptotic equivalence `A_{t(n)}(n) / (2 √(s n)) → 1`
whenever `limsup t(n)^5 / n < 32 / 9`. -/
theorem affine_deletion_asymptotic (t : ℕ → ℕ)
    (ht1 : ∀ᶠ n in atTop, 1 ≤ t n) (htn : ∀ᶠ n in atTop, t n ≤ n)
    (hlim : ∃ θ : ℝ, θ < 32 / 9 ∧ ∀ᶠ n : ℕ in atTop, ((t n : ℝ) ^ 5) / (n : ℝ) ≤ θ) :
    Tendsto (fun n : ℕ => (minAffineRedundancy n (t n) : ℝ) /
      (2 * Real.sqrt (((2 * t n - 1 : ℕ) : ℝ) * (n : ℝ)))) atTop (𝓝 1) := by
  obtain ⟨C, hC_ev⟩ := affine_deletion_achievability t ht1 htn hlim
  rcases hlim with ⟨θ, hθ_lt, hθ_ev⟩
  have hθ_nn : 0 ≤ θ := by
    rcases (hθ_ev.and (eventually_gt_atTop (0 : ℕ))).exists with ⟨n, hn1, hn2⟩
    exact le_trans (by positivity) hn1
  -- Helper: (log₂ n)^2 / n^(1/10) → 0 and n^(-2/5) → 0
  have hrpow_zero : ∀ α : ℝ, 0 < α → Tendsto (fun n : ℕ => ((n : ℝ) ^ α)⁻¹) atTop (𝓝 0) := by
    intro α hα
    exact (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop |>.inv_tendsto_atTop
  have hlog2_div : Tendsto (fun n : ℕ => (Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun n : ℕ => (6400 : ℝ) * ((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
      have hlog_le : Real.log (n : ℝ) ≤ 40 * (n : ℝ) ^ ((1 : ℝ) / 40) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn0 (1 / 40))
        rw [Real.log_rpow hn0] at h; linarith
      have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
        rw [Real.log_div one_ne_zero (by norm_num : (2 : ℝ) ≠ 0), Real.log_one, zero_sub] at h; linarith
      have hlogb_nn : 0 ≤ Real.logb 2 (n : ℝ) := by
        rw [Real.logb]; exact div_nonneg hlog_nn (by linarith)
      have hlogb_le : Real.logb 2 (n : ℝ) ≤ 80 * (n : ℝ) ^ ((1 : ℝ) / 40) := by
        rw [Real.logb]
        calc Real.log (n : ℝ) / Real.log 2 ≤ (40 * (n : ℝ) ^ ((1 : ℝ) / 40)) / (1 / 2) :=
              div_le_div₀ (by positivity) hlog_le (by norm_num) hlog2_ge
          _ = 80 * (n : ℝ) ^ ((1 : ℝ) / 40) := by ring
      have hsq : (Real.logb 2 (n : ℝ)) ^ 2 ≤ 6400 * (n : ℝ) ^ ((1 : ℝ) / 20) := by
        have h1 : (Real.logb 2 (n : ℝ)) ^ 2 ≤ (80 * (n : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 :=
          pow_le_pow_left₀ hlogb_nn hlogb_le 2
        have h2 : ((n : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 = (n : ℝ) ^ ((1 : ℝ) / 20) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn0)]; norm_num
        calc (Real.logb 2 (n : ℝ)) ^ 2 ≤ (80 * (n : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 := h1
          _ = 6400 * ((n : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 := by ring
          _ = 6400 * (n : ℝ) ^ ((1 : ℝ) / 20) := by rw [h2]
      have hden_split : (n : ℝ) ^ ((1 : ℝ) / 10) = (n : ℝ) ^ ((1 : ℝ) / 20) * (n : ℝ) ^ ((1 : ℝ) / 20) := by
        rw [← Real.rpow_add hn0]; norm_num
      rw [Real.norm_of_nonneg (by positivity)]
      rw [hden_split, div_eq_mul_inv, mul_inv]
      calc (Real.logb 2 (n : ℝ)) ^ 2 * (((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹ * ((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹)
          ≤ (6400 * (n : ℝ) ^ ((1 : ℝ) / 20)) * (((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹ * ((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ = 6400 * (((n : ℝ) ^ ((1 : ℝ) / 20) * ((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹) * ((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹) := by ring
        _ = 6400 * ((n : ℝ) ^ ((1 : ℝ) / 20))⁻¹ := by
            rw [mul_inv_cancel₀ (ne_of_gt (Real.rpow_pos_of_pos hn0 _)), one_mul]
    · simpa using (hrpow_zero (1 / 20) (by norm_num)).const_mul 6400
  -- Squeeze A_{t(n)}(n) / (2 √(s n)) between 1 - 3 * n^(-2/5) and 1 + 3 * |C| * (log₂ n)^2 / n^(1/10)
  have hlo_tend : Tendsto (fun n : ℕ => (1 : ℝ) - 3 * ((n : ℝ) ^ ((2 : ℝ) / 5))⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub ((hrpow_zero (2 / 5) (by norm_num)).const_mul 3)
  have hhi_tend : Tendsto (fun n : ℕ => (1 : ℝ) + 3 * |C| * ((Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (hlog2_div.const_mul (3 * |C|))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
  · filter_upwards [ht1, htn, hθ_ev, eventually_ge_atTop (4 : ℕ)] with n h1n hnn hθn hn4
    set s := 2 * t n - 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hs_pos : (0 : ℝ) < (s : ℝ) := by
      have : 1 ≤ s := by omega
      exact_mod_cast this
    have hD_pos : 0 < 2 * Real.sqrt ((s : ℝ) * (n : ℝ)) := by positivity
    -- Converse lower bound: 2 √(sn) - 3 s ≤ A_{t(n)}(n)
    have hconv := affine_deletion_converse h1n hnn
    have hconv_r : 2 * Real.sqrt ((s : ℝ) * (n : ℝ)) - 3 * (s : ℝ) ≤ (minAffineRedundancy n (t n) : ℝ) := by
      have hceil : 2 * Real.sqrt ((s : ℝ) * (n : ℝ)) ≤
          ((Int.ceil (2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1))) : ℤ) : ℝ) := by
        calc 2 * Real.sqrt ((s : ℝ) * (n : ℝ))
            ≤ 2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1)) := by
              gcongr; linarith
          _ ≤ (Int.ceil (2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1))) : ℝ) := Int.le_ceil _
      have hint_le : Int.ceil (2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1))) ≤
          (minAffineRedundancy n (t n) : ℤ) + 3 * (s : ℤ) := by
        change Int.ceil (2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1))) - 3 * (s : ℤ) ≤
          (minAffineRedundancy n (t n) : ℤ) at hconv
        omega
      have hreal_le : ((Int.ceil (2 * Real.sqrt ((s : ℝ) * ((n : ℝ) + (s : ℝ) + 1))) : ℤ) : ℝ) ≤
          (minAffineRedundancy n (t n) : ℝ) + 3 * (s : ℝ) := by exact_mod_cast hint_le
      linarith
    -- t n ≤ 2 * n^(1/5), so s ≤ 4 * n^(1/5), so 3 s / (2 √(s n)) = (3/2) √(s/n) ≤ 3 / n^(2/5)
    have ht_le : (t n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 5) := by
      have hpow5 : (t n : ℝ) ^ (5 : ℕ) ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul (le_of_lt hn_pos)]
        norm_num
        have h1 : (t n : ℝ) ^ 5 ≤ θ * (n : ℝ) := (div_le_iff₀ hn_pos).mp hθn
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow5
    have hs_le : (s : ℝ) ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 5) := by
      have : (s : ℝ) ≤ 2 * (t n : ℝ) := by exact_mod_cast (by omega : s ≤ 2 * t n)
      linarith
    have hratio : 3 * (s : ℝ) / (2 * Real.sqrt ((s : ℝ) * (n : ℝ))) ≤ 3 * ((n : ℝ) ^ ((2 : ℝ) / 5))⁻¹ := by
      rw [div_le_iff₀ hD_pos]
      have hsq : (3 * (s : ℝ)) ^ 2 ≤ (3 * ((n : ℝ) ^ ((2 : ℝ) / 5))⁻¹ * (2 * Real.sqrt ((s : ℝ) * (n : ℝ)))) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        have hinv : (((n : ℝ) ^ ((2 : ℝ) / 5))⁻¹) ^ 2 = ((n : ℝ) ^ ((4 : ℝ) / 5))⁻¹ := by
          rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]; norm_num
        rw [hinv]
        have hprod : ((n : ℝ) ^ ((4 : ℝ) / 5))⁻¹ * (n : ℝ) = (n : ℝ) ^ ((1 : ℝ) / 5) := by
          rw [inv_mul_eq_div, div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hn_pos _))]
          rw [← Real.rpow_add hn_pos]; norm_num
        have hgoal : 9 * (s : ℝ) ^ 2 ≤ 36 * (s : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) := by nlinarith
        calc 3 ^ 2 * (s : ℝ) ^ 2 = 9 * (s : ℝ) ^ 2 := by ring
          _ ≤ 36 * (s : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) := hgoal
          _ = 36 * (s : ℝ) * (((n : ℝ) ^ ((4 : ℝ) / 5))⁻¹ * (n : ℝ)) := by rw [hprod]
          _ = 3 ^ 2 * ((n : ℝ) ^ ((4 : ℝ) / 5))⁻¹ * (2 ^ 2 * ((s : ℝ) * (n : ℝ))) := by ring
      exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
    rw [le_div_iff₀ hD_pos]
    have hratio' : 3 * (s : ℝ) ≤ 3 * ((n : ℝ) ^ ((2 : ℝ) / 5))⁻¹ * (2 * Real.sqrt ((s : ℝ) * (n : ℝ))) :=
      (div_le_iff₀ hD_pos).mp hratio
    linarith
  · filter_upwards [ht1, htn, hθ_ev, hC_ev, eventually_ge_atTop (4 : ℕ)] with n h1n hnn hθn hCn hn4
    set s := 2 * t n - 1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn4_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have ht_pos : (0 : ℝ) < (t n : ℝ) := by positivity
    have ht_ge1 : (1 : ℝ) ≤ (t n : ℝ) := by exact_mod_cast h1n
    have hs_ge_t : (t n : ℝ) ≤ (s : ℝ) := by exact_mod_cast (by omega : t n ≤ s)
    have hs_pos : (0 : ℝ) < (s : ℝ) := lt_of_lt_of_le ht_pos hs_ge_t
    have hD_pos : 0 < 2 * Real.sqrt ((s : ℝ) * (n : ℝ)) := by positivity
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
      have : Real.logb 2 (2 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
      rwa [Real.logb_self_eq_one (by norm_num)] at this
    have ht_le : (t n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 5) := by
      have hpow5 : (t n : ℝ) ^ (5 : ℕ) ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) := by
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 5)) 5, ← Real.rpow_mul (le_of_lt hn_pos)]
        norm_num
        have h1 : (t n : ℝ) ^ 5 ≤ θ * (n : ℝ) := (div_le_iff₀ hn_pos).mp hθn
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) hpow5
    have hsqrt_tn : Real.sqrt ((t n : ℝ) * (n : ℝ)) ≤ Real.sqrt ((s : ℝ) * (n : ℝ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hs_ge_t (le_of_lt hn_pos))
    -- Bound t^2 log₂ n + t (log₂ n)^2 ≤ 6 * ((log₂ n)^2 / n^(1/10)) * √(s n)
    have hterm1 : (t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) ≤
        4 * ((Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10)) * Real.sqrt ((s : ℝ) * (n : ℝ)) := by
      have hlog_sq : Real.logb 2 (n : ℝ) ≤ (Real.logb 2 (n : ℝ)) ^ 2 := by nlinarith
      have hpow : (t n : ℝ) ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ 16 * (n : ℝ) := by
        have ht3 : (t n : ℝ) ^ 3 ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 5)) ^ 3 :=
          pow_le_pow_left₀ (le_of_lt ht_pos) ht_le 3
        have hn_rpow : ((n : ℝ) ^ ((1 : ℝ) / 5)) ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos), ← Real.rpow_add hn_pos]
          norm_num
          calc (n : ℝ) ^ ((4 : ℝ) / 5) ≤ (n : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = (n : ℝ) := Real.rpow_one _
        calc (t n : ℝ) ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 5)
            ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 5)) ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 5) :=
              mul_le_mul_of_nonneg_right ht3 (by positivity)
          _ = 8 * (((n : ℝ) ^ ((1 : ℝ) / 5)) ^ 3 * (n : ℝ) ^ ((1 : ℝ) / 5)) := by ring
          _ ≤ 8 * (n : ℝ) := by nlinarith
          _ ≤ 16 * (n : ℝ) := by linarith
      have ht2_le : (t n : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 10) ≤ 4 * Real.sqrt ((t n : ℝ) * (n : ℝ)) := by
        have hsq : ((t n : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 ≤ (4 * Real.sqrt ((t n : ℝ) * (n : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 10)) 2,
            ← Real.rpow_mul (le_of_lt hn_pos)]
          norm_num
          have hgoal : (t n : ℝ) ^ 4 * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ 16 * ((t n : ℝ) * (n : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hpow (le_of_lt ht_pos)
            linarith
          linarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      have hdiv : (t n : ℝ) ^ 2 ≤ 4 * Real.sqrt ((s : ℝ) * (n : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        calc (t n : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 10)
            ≤ 4 * Real.sqrt ((t n : ℝ) * (n : ℝ)) := ht2_le
          _ ≤ 4 * Real.sqrt ((s : ℝ) * (n : ℝ)) := by linarith
      calc (t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ)
          ≤ (4 * Real.sqrt ((s : ℝ) * (n : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 10)) * (Real.logb 2 (n : ℝ)) ^ 2 :=
            mul_le_mul hdiv hlog_sq (by linarith) (by positivity)
        _ = 4 * ((Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10)) * Real.sqrt ((s : ℝ) * (n : ℝ)) := by ring
    have hterm2 : (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 ≤
        2 * ((Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10)) * Real.sqrt ((s : ℝ) * (n : ℝ)) := by
      have ht1_le : (t n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10) ≤ 2 * Real.sqrt ((t n : ℝ) * (n : ℝ)) := by
        have hsq : ((t n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 ≤ (2 * Real.sqrt ((t n : ℝ) * (n : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast ((n : ℝ) ^ ((1 : ℝ) / 10)) 2,
            ← Real.rpow_mul (le_of_lt hn_pos)]
          norm_num
          have h1 : (t n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ 4 * (n : ℝ) := by
            have hn2 : (n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 5) ≤ (n : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
              calc (n : ℝ) ^ ((2 : ℝ) / 5) ≤ (n : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
                _ = (n : ℝ) := Real.rpow_one _
            calc (t n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 5)
                ≤ (2 * (n : ℝ) ^ ((1 : ℝ) / 5)) * (n : ℝ) ^ ((1 : ℝ) / 5) :=
                  mul_le_mul_of_nonneg_right ht_le (by positivity)
              _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / 5) * (n : ℝ) ^ ((1 : ℝ) / 5)) := by ring
              _ ≤ 2 * (n : ℝ) := by nlinarith
              _ ≤ 4 * (n : ℝ) := by linarith
          have := mul_le_mul_of_nonneg_left h1 (le_of_lt ht_pos)
          linarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      have hdiv : (t n : ℝ) ≤ 2 * Real.sqrt ((s : ℝ) * (n : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 10) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)]
        calc (t n : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 10)
            ≤ 2 * Real.sqrt ((t n : ℝ) * (n : ℝ)) := ht1_le
          _ ≤ 2 * Real.sqrt ((s : ℝ) * (n : ℝ)) := by linarith
      calc (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2
          ≤ (2 * Real.sqrt ((s : ℝ) * (n : ℝ)) / (n : ℝ) ^ ((1 : ℝ) / 10)) * (Real.logb 2 (n : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = 2 * ((Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10)) * Real.sqrt ((s : ℝ) * (n : ℝ)) := by ring
    have hC_le : C * ((t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) + (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) ≤
        |C| * (6 * ((Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10)) * Real.sqrt ((s : ℝ) * (n : ℝ))) := by
      have hsum_nn : 0 ≤ (t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) + (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2 := by
        positivity
      calc C * ((t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) + (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2)
          ≤ |C| * ((t n : ℝ) ^ 2 * Real.logb 2 (n : ℝ) + (t n : ℝ) * (Real.logb 2 (n : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_right (le_abs_self C) hsum_nn
        _ ≤ |C| * (6 * ((Real.logb 2 (n : ℝ)) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 10)) * Real.sqrt ((s : ℝ) * (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C)
    rw [div_le_iff₀ hD_pos]
    linarith

end InfoTheory.PaperProofs.AffineDeletionRedundancy
