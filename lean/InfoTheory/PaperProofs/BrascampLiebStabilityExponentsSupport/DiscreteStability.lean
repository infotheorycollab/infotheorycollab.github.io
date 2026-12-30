import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.CommutingConstant
import InfoTheory.Known.EntropyRegion
import InfoTheory.Known.Entropy
import InfoTheory.Bridge.CoverThomas

/-! # Sharp stability of the Shearer and Han inequalities

For a fractional partition whose sets separate the indices, the total correlation of finite
random variables is at most `K_*` times the deficit in Shearer's inequality, and the constant
is attained by repeated and constant variables. -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open Finset InfoTheory

section Shearer
variable {J : Type*} [Fintype J] {r n : ℕ} (A : J → BlockSet r) (c : J → ℝ)

/-- **Sharp Shearer stability, the bound.** `h = subsetEntropyVec P` is `S ↦ H(X_S)` for
`X = (X_1, …, X_r)` with law `P`. -/
theorem shearer_stability (hr : 2 ≤ r) (hc : ∀ j, 0 < c j)
    (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) (hinj : Function.Injective (incident A))
    (P : ProbDist (Fin r → Fin n)) :
    (∑ i : Fin r, subsetEntropyVec P {i}) - subsetEntropyVec P univ ≤
      commutingConstant A c hr *
        ((∑ j, c j * subsetEntropyVec P (A j)) - subsetEntropyVec P univ) :=
  blockTotalCorrelation_le_commutingConstant_deficit A c hr hc hbal hinj _
    (Known.subsetEntropyVec_empty P) (Known.subsetEntropyVec_submod P)

/-- The law of `(X_1, …, X_r)` with `X_i = B` for `i ∈ S` and `X_i = b₀` otherwise. -/
def repeated (S : BlockSet r) (Q : ProbDist (Fin n)) (b₀ : Fin n) : ProbDist (Fin r → Fin n) :=
  Q.map fun b i => if i ∈ S then b else b₀

theorem subsetEntropyVec_repeated (S : BlockSet r) (Q : ProbDist (Fin n)) (b₀ : Fin n)
    (T : BlockSet r) : subsetEntropyVec (repeated S Q b₀) T = shannonEntropy Q * hit S T := by
  unfold subsetEntropyVec repeated
  rw [Bridge.map_comp_eq]
  by_cases h : (S ∩ T).Nonempty
  · obtain ⟨i, hi⟩ := h
    have hh : hit S T = 1 := if_pos ⟨i, hi⟩
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hi
    have hid : Q = Q.map (fun x => x) := by
      obtain ⟨q, h1, h2⟩ := Q
      simp only [ProbDist.map, ProbDist.mk.injEq]
      funext b
      refine Eq.symm ((Finset.sum_eq_single b ?_ ?_).trans (if_pos rfl))
      · intro a _ hab; exact if_neg hab
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hh, mul_one]
    conv_rhs => rw [hid]
    refine Known.MapEntropy.entropy_map_eq_of_ker Q fun x y => ⟨fun hxy => ?_, fun hxy => ?_⟩
    · have hxy' : x = y := hxy
      rw [hxy']
    · have := congrFun hxy ⟨i, h2⟩
      simpa [h1] using this
  · have hh : hit S T = 0 := if_neg h
    rw [hh, mul_zero]
    refine Known.MapEntropy.entropy_map_eq_zero_of_const Q fun x y => ?_
    funext i
    have : i.1 ∉ S := fun hi => h ⟨i.1, Finset.mem_inter.mpr ⟨hi, i.2⟩⟩
    simp [this]

/-- **Sharp Shearer stability, attainment.** There is a set `S` of at least two indices such that
for every finite variable `B` of positive entropy, repeating `B` on `S` and freezing the other
coordinates gives a positive deficit and equality. -/
theorem shearer_stability_sharp (hr : 2 ≤ r) (hc : ∀ j, 0 < c j)
    (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) (hinj : Function.Injective (incident A)) :
    ∃ S : BlockSet r, 2 ≤ S.card ∧ ∀ (n : ℕ) (Q : ProbDist (Fin n)) (b₀ : Fin n),
      0 < shannonEntropy Q →
      let h := subsetEntropyVec (repeated S Q b₀)
      0 < (∑ j, c j * h (A j)) - h univ ∧
        (∑ i : Fin r, h {i}) - h univ =
          commutingConstant A c hr * ((∑ j, c j * h (A j)) - h univ) := by
  obtain ⟨S, hS, h⟩ := commutingConstant_step_sharp A c hr hc hbal hinj
  refine ⟨S, hS, fun n Q b₀ hQ => ?_⟩
  have := h _ hQ
  simp only [blockDeficit, blockTotalCorrelation] at this
  simpa only [subsetEntropyVec_repeated] using this

theorem commutingConstant_ge_one (hr : 2 ≤ r) (hc : ∀ j, 0 < c j)
    (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) (hinj : Function.Injective (incident A)) :
    1 ≤ commutingConstant A c hr := by
  obtain ⟨u, v, huv⟩ : ∃ u v : Fin r, u ≠ v :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  have hcard : ({u, v} : BlockSet r).card = 2 := Finset.card_pair huv
  refine le_trans ?_ (le_commutingConstant A c hr (S := {u, v}) hcard.ge)
  have h1 := touchingWeight_gt_one A c hc hbal hinj hcard.ge
  have h2 : touchingWeight A c {u, v} ≤ 2 := by
    have h3 : ∀ i, ∑ j, (if i ∈ A j then c j else 0) = 1 := fun i => by
      rw [← Finset.sum_filter]; exact hbal i
    have h4 := congrArg₂ (· + ·) (h3 u) (h3 v)
    simp only [← Finset.sum_add_distrib] at h4
    rw [show (2 : ℝ) = 1 + 1 by norm_num, ← h4, touchingWeight]
    refine Finset.sum_le_sum fun j _ => ?_
    have h0 := hc j
    unfold hit
    split_ifs with g1 g2 g3 g3 <;> try linarith
    exfalso
    obtain ⟨x, hx⟩ := g1
    obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hx
    rcases Finset.mem_insert.mp hx1 with rfl | hx1
    · exact g2 hx2
    · rw [Finset.mem_singleton] at hx1; subst hx1; exact g3 hx2
  unfold coverageRatio
  rw [hcard, le_div_iff₀ (by linarith)]
  push_cast
  linarith

/-- **Contraction form.** The weighted total correlations of the subfamilies carry at most the
fraction `1 - 1/K_*` of the total correlation. -/
theorem totalCorrelation_contraction (hr : 2 ≤ r) (hc : ∀ j, 0 < c j)
    (hbal : ∀ i, ∑ j ∈ incident A i, c j = 1) (hinj : Function.Injective (incident A))
    (P : ProbDist (Fin r → Fin n)) :
    ∑ j, c j * ((∑ i ∈ A j, subsetEntropyVec P {i}) - subsetEntropyVec P (A j)) ≤
      (1 - 1 / commutingConstant A c hr) *
        ((∑ i : Fin r, subsetEntropyVec P {i}) - subsetEntropyVec P univ) := by
  have h := shearer_stability A c hr hc hbal hinj P
  have hK := commutingConstant_pos A c hr hc hbal hinj
  have he : ∑ j, c j * ∑ i ∈ A j, subsetEntropyVec P {i} = ∑ i : Fin r, subsetEntropyVec P {i} := by
    calc _ = ∑ j, ∑ i, (if i ∈ A j then c j else 0) * subsetEntropyVec P {i} := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i, (∑ j, if i ∈ A j then c j else 0) * subsetEntropyVec P {i} := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ = _ := Finset.sum_congr rfl fun i _ => by
          rw [← Finset.sum_filter, show (univ.filter fun j => i ∈ A j) = incident A i from rfl,
            hbal, one_mul]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [he]
  set TC := (∑ i : Fin r, subsetEntropyVec P {i}) - subsetEntropyVec P univ
  have h2 : TC / commutingConstant A c hr ≤
      (∑ j, c j * subsetEntropyVec P (A j)) - subsetEntropyVec P univ := by
    rw [div_le_iff₀ hK, mul_comm]; exact h
  have h3 : (1 - 1 / commutingConstant A c hr) *
      ((∑ i : Fin r, subsetEntropyVec P {i}) - subsetEntropyVec P univ) =
      TC - TC / commutingConstant A c hr := by ring
  rw [mul_sub] at h3
  rw [h3]
  simp only [TC] at h2 ⊢
  linarith

end Shearer

/-! ### Han's inequality -/

section Han
variable {r m : ℕ}

/-- Number of `m`-subsets meeting `S`. -/
theorem card_hit (S : BlockSet r) :
    (∑ B ∈ powersetCard m (univ : BlockSet r), hit S B) =
      (r.choose m : ℝ) - ((r - S.card).choose m : ℝ) := by
  have h1 : ∀ B : BlockSet r, hit S B = 1 - if B ⊆ Sᶜ then 1 else 0 := fun B => by
    have : (S ∩ B).Nonempty ↔ ¬ B ⊆ Sᶜ := by
      rw [Finset.nonempty_iff_ne_empty, not_iff_not, ← Finset.disjoint_iff_inter_eq_empty,
        disjoint_comm, Finset.subset_compl_iff_disjoint_right]
    unfold hit
    by_cases h : B ⊆ Sᶜ <;> simp [this, h]
  simp only [h1, Finset.sum_sub_distrib]
  rw [← Finset.sum_filter]
  have h2 : (powersetCard m (univ : BlockSet r)).filter (· ⊆ Sᶜ) = powersetCard m Sᶜ := by
    ext B; simp [Finset.mem_powersetCard, and_comm]
  rw [h2]
  simp [Finset.card_compl]

theorem choose_ratio {a N : ℕ} (hm : 1 ≤ m) (h : a ≤ N) :
    (a.choose m : ℝ) * N ≤ (N.choose m : ℝ) * a := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  rcases a with _ | a
  · simp
  obtain ⟨N, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  have e1 : ((a : ℝ) + 1) * a.choose m = (a + 1).choose (m + 1) * ((m : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq a m
  have e2 : ((N : ℝ) + 1) * N.choose m = (N + 1).choose (m + 1) * ((m : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N m
  have e3 : (a.choose m : ℝ) ≤ N.choose m := by
    exact_mod_cast Nat.choose_le_choose m (by omega)
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  push_cast
  refine le_of_mul_le_mul_right ?_ hm0
  calc ((a + 1).choose (m + 1) : ℝ) * ((N : ℝ) + 1) * ((m : ℝ) + 1)
      = ((a : ℝ) + 1) * ((N : ℝ) + 1) * a.choose m := by linear_combination -((N : ℝ) + 1) * e1
    _ ≤ ((a : ℝ) + 1) * ((N : ℝ) + 1) * N.choose m := by gcongr
    _ = _ := by linear_combination ((a : ℝ) + 1) * e2

/-- The family of all `m`-subsets with weight `1 / C(r-1, m-1)`. -/
abbrev HanIndex (r m : ℕ) := {B : BlockSet r // B ∈ powersetCard m (univ : BlockSet r)}

theorem han_touching (hm : 1 ≤ m) (hmr : m < r) (S : BlockSet r) :
    touchingWeight (fun B : HanIndex r m => B.1) (fun _ => 1 / ((r - 1).choose (m - 1) : ℝ)) S =
      ((r.choose m : ℝ) - ((r - S.card).choose m : ℝ)) / ((r - 1).choose (m - 1) : ℝ) := by
  unfold touchingWeight
  rw [← Finset.mul_sum, Finset.sum_coe_sort (powersetCard m (univ : BlockSet r)) (hit S), card_hit]
  ring

theorem han_pascal (hm : 1 ≤ m) (hmr : m < r) :
    (r.choose m : ℝ) = (r - 1).choose (m - 1) + (r - 1).choose m := by
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  exact_mod_cast Nat.choose_succ_succ r m

theorem han_balanced (hm : 1 ≤ m) (hmr : m < r) (i : Fin r) :
    ∑ _B ∈ incident (fun B : HanIndex r m => B.1) i, 1 / ((r - 1).choose (m - 1) : ℝ) = 1 := by
  have h := han_touching hm hmr {i}
  have h0 : (0 : ℝ) < (r - 1).choose (m - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [Finset.card_singleton, han_pascal hm hmr, add_sub_cancel_right, div_self h0.ne'] at h
  refine Eq.trans ?_ h
  rw [touchingWeight, incident, Finset.sum_filter]
  refine Finset.sum_congr rfl fun B _ => ?_
  have : hit {i} B.1 = if i ∈ B.1 then 1 else 0 := by
    by_cases hi : i ∈ B.1 <;> simp [hit, hi]
  rw [this]; split_ifs <;> simp

theorem han_separates (hm : 1 ≤ m) (hmr : m < r) :
    Function.Injective (incident (fun B : HanIndex r m => B.1)) := by
  intro i k h
  by_contra hne
  obtain ⟨B, h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq
    (s := {i}) (t := (univ : BlockSet r).erase k) (n := m) (by simp [hne]) (by simpa using hm)
    (by simp; omega)
  have hB : B ∈ powersetCard m (univ : BlockSet r) := by simp [h3]
  have hi : (⟨B, hB⟩ : HanIndex r m) ∈ incident (fun B : HanIndex r m => B.1) i := by
    simpa [incident] using h1
  rw [h] at hi
  have : k ∈ B := by simpa [incident] using hi
  exact (Finset.mem_erase.mp (h2 this)).1 rfl

/-- **Constant for Han's inequality.** `K_* = m(r-1)/(r-m)` for the family of all `m`-subsets. -/
theorem han_constant (hr : 2 ≤ r) (hm : 1 ≤ m) (hmr : m < r) :
    commutingConstant (fun B : HanIndex r m => B.1)
      (fun _ => 1 / ((r - 1).choose (m - 1) : ℝ)) hr = m * ((r : ℝ) - 1) / (r - m) := by
  have h0 : (0 : ℝ) < (r - 1).choose (m - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h1 : (0 : ℝ) < (r - 1).choose m := by exact_mod_cast Nat.choose_pos (by omega)
  have hrm : (0 : ℝ) < (r : ℝ) - m := by
    have : (m : ℝ) < r := by exact_mod_cast hmr
    linarith
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hrat : (m : ℝ) * (r - 1).choose m = (r - m) * (r - 1).choose (m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have := Nat.choose_succ_right_eq (r - 1) k
    have h2 : (((r - 1).choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((r - 1).choose k * (r - 1 - k) : ℕ) := by
      exact_mod_cast this
    rw [show r - 1 - k = r - (k + 1) by omega] at h2
    push_cast [Nat.cast_sub hmr.le] at h2 ⊢
    try simp only [Nat.add_sub_cancel]
    linarith
  have hratio : ∀ S : BlockSet r, 1 ≤ S.card →
      touchingWeight (fun B : HanIndex r m => B.1)
        (fun _ => 1 / ((r - 1).choose (m - 1) : ℝ)) S - 1 =
      ((r - 1).choose m - (r - S.card).choose m : ℝ) / (r - 1).choose (m - 1) := fun S hS => by
    rw [han_touching hm hmr, han_pascal hm hmr]; field_simp; ring
  apply le_antisymm
  · obtain ⟨S, hS, he⟩ := commutingConstant_attained (fun B : HanIndex r m => B.1)
      (fun _ => 1 / ((r - 1).choose (m - 1) : ℝ)) hr
    have hgt := touchingWeight_gt_one (fun B : HanIndex r m => B.1)
      (fun _ => 1 / ((r - 1).choose (m - 1) : ℝ)) (fun _ => by positivity)
      (han_balanced hm hmr) (han_separates hm hmr) hS
    have hle : S.card ≤ r := by simpa using Finset.card_le_univ S
    have h3 := choose_ratio (a := r - S.card) (N := r - 1) hm (by omega)
    rw [Nat.cast_sub hle, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at h3
    rw [← he, coverageRatio, div_le_div_iff₀ (by linarith) hrm, hratio S (by omega)]
    rw [mul_div_assoc', le_div_iff₀ h0]
    have h4 : ((S.card : ℝ) - 1) * (r - 1).choose m ≤
        ((r : ℝ) - 1) * ((r - 1).choose m - (r - S.card).choose m) := by linarith
    calc ((S.card : ℝ) - 1) * (r - m) * (r - 1).choose (m - 1)
        = m * (((S.card : ℝ) - 1) * (r - 1).choose m) := by linear_combination -((S.card : ℝ) - 1) * hrat
      _ ≤ m * (((r : ℝ) - 1) * ((r - 1).choose m - (r - S.card).choose m)) := by gcongr
      _ = _ := by ring
  · refine le_trans (le_of_eq ?_) (le_commutingConstant _ _ hr (S := univ) (by simpa using hr))
    rw [coverageRatio, hratio univ (by simp; omega)]
    simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_self]
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < m), Nat.cast_zero, sub_zero, div_div_eq_mul_div,
      div_eq_div_iff hrm.ne' h1.ne']
    linear_combination ((r : ℝ) - 1) * hrat

/-- **Stability of Han's inequality.** -/
theorem han_stability (hr : 2 ≤ r) (hm : 1 ≤ m) (hmr : m < r) {n : ℕ}
    (P : ProbDist (Fin r → Fin n)) :
    (∑ i : Fin r, subsetEntropyVec P {i}) - subsetEntropyVec P univ ≤
      m * ((r : ℝ) - 1) / (r - m) *
        (1 / ((r - 1).choose (m - 1) : ℝ) * (∑ B ∈ powersetCard m univ, subsetEntropyVec P B) -
          subsetEntropyVec P univ) := by
  have h0 : (0 : ℝ) < (r - 1).choose (m - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have h := shearer_stability (fun B : HanIndex r m => B.1)
    (fun _ => 1 / ((r - 1).choose (m - 1) : ℝ)) hr (fun _ => by positivity)
    (han_balanced hm hmr) (han_separates hm hmr) P
  rwa [han_constant hr hm hmr, ← Finset.mul_sum,
    Finset.sum_coe_sort (powersetCard m (univ : BlockSet r)) (subsetEntropyVec P)] at h

/-- Equality in `han_stability` for `X_1 = ⋯ = X_r = B`, any finite `B`. -/
theorem han_stability_sharp (hr : 2 ≤ r) (hm : 1 ≤ m) (hmr : m < r) {n : ℕ}
    (Q : ProbDist (Fin n)) (b₀ : Fin n) :
    let h := subsetEntropyVec (repeated (univ : BlockSet r) Q b₀)
    (∑ i : Fin r, h {i}) - h univ =
      m * ((r : ℝ) - 1) / (r - m) *
        (1 / ((r - 1).choose (m - 1) : ℝ) * (∑ B ∈ powersetCard m univ, h B) - h univ) := by
  have h0 : (0 : ℝ) < (r - 1).choose (m - 1) := by exact_mod_cast Nat.choose_pos (by omega)
  have hrm : (0 : ℝ) < (r : ℝ) - m := by
    have : (m : ℝ) < r := by exact_mod_cast hmr
    linarith
  have hu : (univ : BlockSet r).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hrat : (m : ℝ) * r.choose m = r * (r - 1).choose (m - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    have : (((q + 1) * q.choose k : ℕ) : ℝ) = ((q + 1).choose (k + 1) * (k + 1) : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq q k
    push_cast at this ⊢
    try simp only [Nat.add_sub_cancel]
    linarith
  simp only [subsetEntropyVec_repeated]
  simp only [← Finset.mul_sum, card_hit, hit_univ hu]
  simp only [hit_singleton, Finset.mem_univ, if_true, Finset.card_univ, Fintype.card_fin,
    Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega : 0 < m), Nat.cast_zero, sub_zero, mul_one,
    Finset.sum_const, nsmul_eq_mul]
  field_simp
  linear_combination -(shannonEntropy Q) * ((r : ℝ) - 1) * hrat

/-- **Three variables.** `H(X₁)+H(X₂)+H(X₃)-H(X) ≤ 4 (½ ∑ H(X_i,X_j) - H(X))`. -/
theorem han_three {n : ℕ} (P : ProbDist (Fin 3 → Fin n)) :
    subsetEntropyVec P {0} + subsetEntropyVec P {1} + subsetEntropyVec P {2} -
        subsetEntropyVec P univ ≤
      4 * (1 / 2 * (subsetEntropyVec P {0, 1} + subsetEntropyVec P {0, 2} +
        subsetEntropyVec P {1, 2}) - subsetEntropyVec P univ) := by
  have h := han_stability (r := 3) (m := 2) (by norm_num) (by norm_num) (by norm_num) P
  have hs : powersetCard 2 (univ : BlockSet 3) = {{0, 1}, {0, 2}, {1, 2}} := by decide
  rw [hs, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Fin.sum_univ_three] at h
  norm_num at h ⊢
  linarith

end Han
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
