import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.LargeDegree

/-! A two-variable lower bound for the one-vertex entropy. The average posterior entropy equals
the average surprise of the true color, and the surprise is at least its value when only the
largest wrong color is kept. This reduces a sum over `q` counts to a sum over two. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {q d : ℕ}

/-- Partial sum `P(Pois β < k)`. -/
noncomputable def poissonBelow (β : ℝ) (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, poissonWeight β j

/-- Expected surprise when only the largest of the `q - 1` wrong counts is kept, over counts
below `J`. The difference of powers is the probability that the largest wrong count is `k`. -/
noncomputable def maxSurpriseSum (d q J : ℕ) (a b : ℝ) : ℝ :=
  ∑ m ∈ Finset.range J, poissonWeight (monoFrac q d * a) m *
    ∑ k ∈ Finset.range J, Real.log (1 + (a / b) ^ k / (a / b) ^ m) *
      (poissonBelow (monoFrac q d * b) (k + 1) ^ (q - 1) -
        poissonBelow (monoFrac q d * b) k ^ (q - 1))

/-- Profiles with true count `m` and all wrong counts below `k`. -/
def slab (t : Fin q) (m k : ℕ) : Finset (Fin q → ℕ) :=
  Fintype.piFinset fun r => if r = t then {m} else Finset.range k

theorem mem_slab {t : Fin q} {m k : ℕ} {τ : Fin q → ℕ} :
    τ ∈ slab t m k ↔ τ t = m ∧ ∀ r, r ≠ t → τ r < k := by
  unfold slab
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨by simpa using h t, fun r hr => by simpa [hr] using h r⟩
  · rintro ⟨h1, h2⟩ r
    by_cases hr : r = t
    · subst hr; simp [h1]
    · simpa [hr] using h2 r hr

theorem slab_mass (t : Fin q) (α β : ℝ) (m k : ℕ) :
    ∑ τ ∈ slab t m k, poissonProfile α β t τ =
      poissonWeight α m * poissonBelow β k ^ (q - 1) := by
  unfold slab poissonProfile
  rw [← Finset.prod_univ_sum (fun r => if r = t then {m} else Finset.range k)
    (fun r j => poissonWeight (if r = t then α else β) j),
    ← Finset.mul_prod_erase _ _ (mem_univ t)]
  congr 1
  · simp
  · rw [Finset.prod_congr rfl (g := fun _ => poissonBelow β k) fun r hr => by
      rw [if_neg (Finset.ne_of_mem_erase hr), if_neg (Finset.ne_of_mem_erase hr)]; rfl]
    rw [Finset.prod_const, Finset.card_erase_of_mem (mem_univ t), Finset.card_univ,
      Fintype.card_fin]

theorem poissonProfile_nonneg' {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (t : Fin q) (τ : Fin q → ℕ) :
    0 ≤ poissonProfile α β t τ :=
  Finset.prod_nonneg fun r _ => by
    unfold poissonWeight; split_ifs <;> positivity

/-- Keeping only one wrong color of count `k`. -/
theorem surprise_ge {ρ : ℝ} (hρ : 0 < ρ) {t r : Fin q} (hr : r ≠ t) (τ : Fin q → ℕ) :
    Real.log (1 + ρ ^ τ r / ρ ^ τ t) ≤ localSurprise ρ τ t := by
  unfold localSurprise
  have ht : 0 < ρ ^ τ t := pow_pos hρ _
  have hr' : 0 < ρ ^ τ r := pow_pos hρ _
  refine Real.log_le_log (by positivity) ?_
  rw [show 1 + ρ ^ τ r / ρ ^ τ t = (ρ ^ τ t + ρ ^ τ r) / ρ ^ τ t by field_simp]
  refine div_le_div_of_nonneg_right ?_ ht.le
  rw [← Finset.sum_pair hr.symm (f := fun i => ρ ^ τ i)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (pow_pos hρ _).le

/-- Layer decomposition over the largest wrong count. -/
theorem slab_surprise_ge {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (t : Fin q) (hq : 2 ≤ q)
    (m J : ℕ) :
    poissonWeight α m * ∑ k ∈ Finset.range J, Real.log (1 + (α / β) ^ k / (α / β) ^ m) *
        (poissonBelow β (k + 1) ^ (q - 1) - poissonBelow β k ^ (q - 1)) ≤
      ∑ τ ∈ slab t m J, poissonProfile α β t τ * localSurprise (α / β) τ t := by
  have hρ : 0 < α / β := div_pos hα hβ
  induction J with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, mul_zero]
    exact Finset.sum_nonneg fun τ _ => mul_nonneg (poissonProfile_nonneg' hα.le hβ.le t τ)
      (localSurprise_nonneg hρ τ t)
  | succ J ih =>
    have hsub : slab t m J ⊆ slab t m (J + 1) := fun τ h => by
      rw [mem_slab] at h ⊢
      exact ⟨h.1, fun r hr => (h.2 r hr).trans (Nat.lt_succ_self J)⟩
    rw [Finset.sum_range_succ, mul_add, ← Finset.sum_sdiff hsub, add_comm]
    refine add_le_add ?_ ih
    have hmass : ∑ τ ∈ slab t m (J + 1) \ slab t m J, poissonProfile α β t τ =
        poissonWeight α m * (poissonBelow β (J + 1) ^ (q - 1) - poissonBelow β J ^ (q - 1)) := by
      have h := Finset.sum_sdiff hsub (f := poissonProfile α β t)
      rw [slab_mass, slab_mass] at h
      linarith
    calc _ = ∑ τ ∈ slab t m (J + 1) \ slab t m J, poissonProfile α β t τ *
          Real.log (1 + (α / β) ^ J / (α / β) ^ m) := by
          rw [← Finset.sum_mul, hmass]; ring
      _ ≤ _ := by
        refine Finset.sum_le_sum fun τ hτ => mul_le_mul_of_nonneg_left ?_
          (poissonProfile_nonneg' hα.le hβ.le t τ)
        rw [Finset.mem_sdiff, mem_slab, mem_slab] at hτ
        obtain ⟨⟨h1, h2⟩, h3⟩ := hτ
        obtain ⟨r, hr, hrJ⟩ : ∃ r, r ≠ t ∧ J ≤ τ r := by
          by_contra hcon
          push Not at hcon
          exact h3 ⟨h1, hcon⟩
        have hk : τ r = J := le_antisymm (Nat.lt_succ_iff.mp (h2 r hr)) hrJ
        have h4 := surprise_ge hρ hr τ
        rwa [hk, h1] at h4

/-- **Two-variable lower bound on the one-vertex entropy.** -/
theorem maxSurpriseSum_le_localEntropy (hq : 2 ≤ q) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (J : ℕ) :
    maxSurpriseSum d q (J + 1) a b ≤ localEntropy d q a b := by
  have hq0 : 0 < q := by omega
  have hp : 0 < monoFrac q d := by
    unfold monoFrac
    have : (0 : ℝ) < q := by exact_mod_cast hq0
    positivity
  let t : Fin q := ⟨0, hq0⟩
  set α := monoFrac q d * a with hα
  set β := monoFrac q d * b with hβ
  have hα0 : 0 < α := mul_pos hp ha
  have hβ0 : 0 < β := mul_pos hp hb
  have hρ : α / β = a / b := mul_div_mul_left _ _ hp.ne'
  have hW (τ : Fin q → ℕ) :
      ∏ r : Fin q, poissonWeight (monoFrac q d * if r.val = 0 then a else b) (τ r) =
        poissonProfile α β t τ := by
    unfold poissonProfile
    refine Finset.prod_congr rfl fun r _ => ?_
    by_cases hr : r = t
    · rw [if_pos hr, if_pos (by rw [hr])]
    · rw [if_neg hr, if_neg (fun h : r.val = 0 => hr (Fin.ext h))]
  have hbox : ∑ τ ∈ profileBox q J, poissonProfile α β t τ * localSurprise (a / b) τ t ≤
      localEntropy d q a b := by
    rw [← hρ, box_surprise_eq_entropy hq0 J hα0 hβ0 t, hρ]
    unfold localEntropy
    simp only [hW]
    refine Summable.sum_le_tsum _ (fun τ _ => mul_nonneg
      (poissonProfile_nonneg' hα0.le hβ0.le t τ) (softmaxEntropy_nonneg _)) ?_
    have hs := localEntropy_summable (d := d) (q := q) ha.le hb.le
    simpa only [hW] using hs
  refine le_trans ?_ hbox
  have hfib : ∑ τ ∈ profileBox q J, poissonProfile α β t τ * localSurprise (a / b) τ t =
      ∑ m ∈ Finset.range (J + 1), ∑ τ ∈ slab t m (J + 1),
        poissonProfile α β t τ * localSurprise (a / b) τ t := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (J + 1)) (g := fun τ => τ t)
      fun τ hτ => Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (mem_profileBox.mp hτ t))]
    refine Finset.sum_congr rfl fun m hm => Finset.sum_congr ?_ fun _ _ => rfl
    ext τ
    rw [Finset.mem_filter, mem_profileBox, mem_slab]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, fun r _ => Nat.lt_succ_iff.mpr (h1 r)⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun r => ?_, h1⟩
      by_cases hr : r = t
      · rw [hr, h1]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      · exact Nat.lt_succ_iff.mp (h2 r hr)
  rw [hfib]
  unfold maxSurpriseSum
  refine Finset.sum_le_sum fun m _ => ?_
  have h := slab_surprise_ge hα0 hβ0 t hq m (J + 1)
  rwa [hρ] at h

/-- **Recovery from the two-variable bound.** -/
theorem weakRecovery_of_maxSurpriseSum (hq : 2 ≤ q) (hd : 2 ≤ d) {a b : ℝ} (hb : 0 < b)
    (hab : b ≤ a) {J : ℕ} (hJ : 0 < J)
    (h : Real.log q < likelihoodRate d q a b + maxSurpriseSum d q J a b) :
    WeakRecovery d q a b := by
  obtain ⟨j, rfl⟩ : ∃ j, J = j + 1 := ⟨J - 1, by omega⟩
  exact weakRecovery_of_localEntropy hq hd hb hab (h.trans_le (add_le_add le_rfl
    (maxSurpriseSum_le_localEntropy hq (hb.trans_le hab) hb j)))

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
