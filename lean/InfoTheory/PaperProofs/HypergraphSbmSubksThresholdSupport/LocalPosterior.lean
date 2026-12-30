import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.Concentration
import InfoTheory.PaperProofs.HypergraphSbmSubksThresholdSupport.GaussianBox

/-! The neighbourhood profile of a vertex and the local posterior entropy. -/

open Finset BigOperators Filter Topology

namespace InfoTheory.PaperProofs.HypergraphSbmSubksThreshold

variable {n q d : ℕ}

/-- Binomial probability, with `A` trials. -/
def binomialWeight (A : ℕ) (x : ℝ) (t : ℕ) : ℝ := (A.choose t : ℝ) * x ^ t * (1 - x) ^ (A - t)

/-- Poisson probability with mean `m`. -/
noncomputable def poissonWeight (m : ℝ) (t : ℕ) : ℝ := Real.exp (-m) * m ^ t / t.factorial

/-- The number of trials for color `r` at a vertex of color `t`. -/
def profileTrials (d : ℕ) (m : Fin q → ℕ) (t r : Fin q) : ℕ :=
  (m r - if r = t then 1 else 0).choose (d - 1)

/-- Law of the profile at a vertex of color `t`. -/
noncomputable def profileProb (d : ℕ) (x y : ℝ) (m : Fin q → ℕ) (t : Fin q) (τ : Fin q → ℕ) : ℝ :=
  ∏ r, binomialWeight (profileTrials d m t r) (if r = t then x else y) (τ r)

theorem edgeExp_profile (hd : 2 ≤ d) (x y : ℝ) (σ : Fin n → Fin q) (v : Fin n)
    (τ : Fin q → ℕ) :
    edgeExp (slots n d) (edgeProb x y σ) (fun G => if profile σ G v = τ then 1 else 0) =
      profileProb d x y (classSize σ) (σ v) τ := by
  let A (r : Fin q) : Hypergraph n := starSlots d v (fun u => σ u = r)
  have hsub (r : Fin q) : A r ⊆ slots n d := Finset.filter_subset _ _
  have hprof (G : Hypergraph n) (hG : G ⊆ slots n d) (r : Fin q) :
      profile σ G v r = (G ∩ A r).card := by
    unfold profile
    congr 1
    ext e
    simp only [A, starSlots, Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun h => ⟨h.1, hG h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have hother (e : Finset (Fin n)) (he : e ∈ slots n d) (hv : v ∈ e) : ∃ u ∈ e, u ≠ v := by
    have hc : e.card = d := (Finset.mem_powersetCard.mp he).2
    obtain ⟨u, hu, huv⟩ := Finset.exists_mem_ne (by omega : 1 < e.card) v
    exact ⟨u, hu, huv⟩
  have hdisj : ((univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint A := by
    intro r _ s _ hrs
    change Disjoint (A r) (A s)
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [A, starSlots, Finset.mem_filter] at he he'
    obtain ⟨u, hu, huv⟩ := hother e he.1 he.2.1
    exact hrs ((he.2.2 u hu huv).symm.trans (he'.2.2 u hu huv))
  have h1 := edgeExp_prod (E := slots n d) (edgeProb x y σ) univ A hdisj
    (fun r G => if G.card = τ r then 1 else 0)
  rw [show edgeExp (slots n d) (edgeProb x y σ) (fun G => if profile σ G v = τ then 1 else 0) =
      edgeExp (slots n d) (edgeProb x y σ)
        (fun G => ∏ r, if (G ∩ A r).card = τ r then (1 : ℝ) else 0) from
    edgeExp_congr (fun _ _ => rfl) fun G hG => by
      rw [Finset.prod_ite_zero]
      simp only [Finset.prod_const_one, mem_univ, true_implies, funext_iff, hprof G hG], h1]
  refine Finset.prod_congr rfl fun r _ => ?_
  have hcard : (A r).card = profileTrials d (classSize σ) (σ v) r := by
    rw [starSlots_card (by omega), card_class_erase]
    unfold profileTrials
    simp only [eq_comm]
  rw [← hcard]
  refine edgeExp_card _ (hsub r) (fun e he => ?_) (τ r)
  simp only [A, starSlots, Finset.mem_filter] at he
  obtain ⟨u, hu, huv⟩ := hother e he.1 he.2.1
  have hur := he.2.2 u hu huv
  unfold edgeProb
  by_cases hr : r = σ v
  · rw [if_pos hr, if_pos]
    have hz (z) (hz : z ∈ e) : σ z = σ v := by
      by_cases hzv : z = v
      · rw [hzv]
      · rw [he.2.2 z hz hzv, hr]
    intro z hz1 w hw; rw [hz z hz1, hz w hw]
  · rw [if_neg hr, if_neg]
    intro hm
    exact hr (hur.symm.trans (hm u hu v he.2.1))

/-- Limits that hold along balanced tuples of class sizes hold uniformly. -/
theorem uniform_of_nearBalanced_pi (hq : 0 < q) {f : ℕ → (Fin q → ℕ) → ℝ} {L : ℝ}
    (h : ∀ ν : Fin q → ℕ → ℕ, (∀ r, NearBalanced q (ν r)) →
      Tendsto (fun n => f n (fun r => ν r n)) atTop (𝓝 L)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m : Fin q → ℕ, (∀ r, |(q : ℝ) * m r - n| ≤ q) → |f n m - L| < ε := by
  classical
  let bad (n : ℕ) (m : Fin q → ℕ) : Prop :=
    (∀ r, |(q : ℝ) * m r - n| ≤ q) ∧ ¬ |f n m - L| < ε
  let ν : Fin q → ℕ → ℕ := fun r n => if hb : ∃ m, bad n m then hb.choose r else n / q
  have hν : ∀ r, NearBalanced q (ν r) := by
    intro r n
    by_cases hb : ∃ m, bad n m
    · simp only [ν, dif_pos hb]; exact hb.choose_spec.1 r
    · simp only [ν, dif_neg hb]
      have h1 : (q : ℝ) * (n / q : ℕ) + (n % q : ℕ) = n := by exact_mod_cast Nat.div_add_mod n q
      have h2 : ((n % q : ℕ) : ℝ) ≤ q := by exact_mod_cast (Nat.mod_lt n hq).le
      rw [abs_le]; constructor <;> [linarith; linarith [Nat.cast_nonneg (α := ℝ) (n % q)]]
  filter_upwards [(Metric.tendsto_nhds.mp (h ν hν)) ε hε] with n hn m hm
  by_contra hc
  have hb : ∃ m, bad n m := ⟨m, hm, hc⟩
  simp only [ν, dif_pos hb, Real.dist_eq] at hn
  exact hb.choose_spec.2 hn

/-- Poisson limit of the profile law. -/
theorem profileProb_tendsto (hq : 0 < q) (hd : 2 ≤ d) {x y : ℕ → ℝ} {α β : ℝ}
    (hx : Tendsto (fun n => slotDegree n d * x n) atTop (𝓝 α))
    (hy : Tendsto (fun n => slotDegree n d * y n) atTop (𝓝 β)) {ν : Fin q → ℕ → ℕ}
    (hν : ∀ r, NearBalanced q (ν r)) (t : Fin q) (τ : Fin q → ℕ) :
    Tendsto (fun n => profileProb d (x n) (y n) (fun r => ν r n) t τ) atTop
      (𝓝 (∏ r, poissonWeight ((if r = t then α else β) * (1 / (q : ℝ)) ^ (d - 1)) (τ r))) := by
  have hN := slotDegree_tendsto hd
  refine tendsto_finsetProd _ fun r _ => ?_
  have hθ : (0 : ℝ) < (1 / (q : ℝ)) ^ (d - 1) := by positivity
  refine binomial_tendsto (N := fun n => slotDegree n d) (y := fun n => if r = t then x n else y n)
    (A := fun n => profileTrials d (fun r => ν r n) t r) hN hθ ?_ ?_ (τ r)
  · split_ifs <;> assumption
  · exact class_choose_ratio hq (hν r) _

/-- Surprise of the color `t` under the local posterior with likelihood ratio `ρ`. -/
noncomputable def localSurprise (ρ : ℝ) (τ : Fin q → ℕ) (t : Fin q) : ℝ :=
  Real.log ((∑ r, ρ ^ τ r) / ρ ^ τ t)

theorem localSurprise_nonneg {ρ : ℝ} (hρ : 0 < ρ) (τ : Fin q → ℕ) (t : Fin q) :
    0 ≤ localSurprise ρ τ t :=
  Real.log_nonneg ((one_le_div (pow_pos hρ _)).mpr
    (Finset.single_le_sum (f := fun r => ρ ^ τ r) (fun r _ => (pow_pos hρ _).le) (mem_univ t)))

theorem localSurprise_le {ρ : ℝ} (hρ : 1 ≤ ρ) {τ : Fin q → ℕ} {J : ℕ} (hτ : ∀ r, τ r ≤ J)
    (t : Fin q) : localSurprise ρ τ t ≤ Real.log (q * ρ ^ J) := by
  have hρ0 : 0 < ρ := by linarith
  have hs : 0 < ∑ r, ρ ^ τ r := Finset.sum_pos (fun r _ => pow_pos hρ0 _) ⟨t, mem_univ _⟩
  refine Real.log_le_log (by positivity) ?_
  calc _ ≤ ∑ r, ρ ^ τ r := div_le_self hs.le (one_le_pow₀ hρ)
    _ ≤ ∑ _r : Fin q, ρ ^ J := Finset.sum_le_sum fun r _ => pow_le_pow_right₀ hρ (hτ r)
    _ = _ := by simp

/-- Entropy of the local posterior is the average surprise. -/
theorem sum_localSurprise {ρ : ℝ} (hρ : 0 < ρ) (hq : 0 < q) (τ : Fin q → ℕ) :
    ∑ t, ρ ^ τ t * localSurprise ρ τ t =
      (∑ r, ρ ^ τ r) * softmaxEntropy (fun r => (τ r : ℝ) * Real.log ρ) := by
  have hZ : 0 < ∑ r, ρ ^ τ r :=
    Finset.sum_pos (fun r _ => pow_pos hρ _) ⟨⟨0, hq⟩, mem_univ _⟩
  have he (r : Fin q) : Real.exp ((τ r : ℝ) * Real.log ρ) = ρ ^ τ r := by
    rw [Real.exp_nat_mul, Real.exp_log hρ]
  unfold softmaxEntropy softmax localSurprise
  simp only [he]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : 0 < ρ ^ τ t := pow_pos hρ _
  rw [Real.negMulLog, Real.log_div hZ.ne' ht.ne', Real.log_div ht.ne' hZ.ne']
  field_simp
  ring

/-- Law of the limiting profile at a vertex of color `t`. -/
noncomputable def poissonProfile (α β : ℝ) (t : Fin q) (τ : Fin q → ℕ) : ℝ :=
  ∏ r, poissonWeight (if r = t then α else β) (τ r)

/-- Cubes of profiles. -/
def profileBox (q J : ℕ) : Finset (Fin q → ℕ) := Fintype.piFinset fun _ => Finset.range (J + 1)

theorem mem_profileBox {J : ℕ} {τ : Fin q → ℕ} : τ ∈ profileBox q J ↔ ∀ r, τ r ≤ J := by
  simp [profileBox, Nat.lt_succ_iff]

theorem poissonProfile_eq {α β : ℝ} (hβ : 0 < β) (t : Fin q) (τ : Fin q → ℕ) :
    poissonProfile α β t τ =
      (Real.exp (β - α) * ∏ r, poissonWeight β (τ r)) * (α / β) ^ τ t := by
  unfold poissonProfile
  rw [← Finset.mul_prod_erase _ _ (mem_univ t), ← Finset.mul_prod_erase (a := t) _
    (fun r => poissonWeight β (τ r)) (mem_univ t), if_pos rfl,
    Finset.prod_congr rfl fun r hr => by rw [if_neg (Finset.ne_of_mem_erase hr)]]
  unfold poissonWeight
  rw [div_pow, show Real.exp (-α) = Real.exp (β - α) * Real.exp (-β) by
    rw [← Real.exp_add]; congr 1; ring]
  have : β ^ τ t ≠ 0 := (pow_pos hβ _).ne'
  field_simp

theorem sum_profileBox_perm (J : ℕ) (π : Equiv.Perm (Fin q)) (F : (Fin q → ℕ) → ℝ) :
    ∑ τ ∈ profileBox q J, F (τ ∘ π) = ∑ τ ∈ profileBox q J, F τ := by
  refine Finset.sum_equiv (π.arrowCongr (Equiv.refl _)).symm (fun τ => ?_) fun τ _ => ?_
  · have : (π.arrowCongr (Equiv.refl ℕ)).symm τ = τ ∘ π := by
      funext i; simp [Equiv.arrowCongr]
    rw [this, mem_profileBox, mem_profileBox]
    exact ⟨fun h r => h (π r), fun h r => by simpa using h (π.symm r)⟩
  · congr 1

theorem box_symm (J : ℕ) (α β : ℝ) (φ : Fin q → (Fin q → ℕ) → ℝ)
    (hφ : ∀ (π : Equiv.Perm (Fin q)) t τ, φ (π t) τ = φ t (τ ∘ π)) (t t' : Fin q) :
    ∑ τ ∈ profileBox q J, poissonProfile α β t τ * φ t τ =
      ∑ τ ∈ profileBox q J, poissonProfile α β t' τ * φ t' τ := by
  set π := Equiv.swap t t' with hπ
  have ht : π t = t' := Equiv.swap_apply_left _ _
  rw [← sum_profileBox_perm J π (fun τ => poissonProfile α β t τ * φ t τ)]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← hφ, ht]
  congr 1
  unfold poissonProfile
  rw [← Equiv.prod_comp π (fun r => poissonWeight (if r = t' then α else β) (τ r))]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [Function.comp_apply]
  congr 1
  by_cases hr : r = t
  · rw [if_pos hr, if_pos (by rw [hr, ht])]
  · rw [if_neg hr, if_neg (fun h => hr (π.injective (h.trans ht.symm)))]

/-- The average surprise of the true color equals the average posterior entropy. -/
theorem box_surprise_eq_entropy (hq : 0 < q) (J : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (t : Fin q) :
    ∑ τ ∈ profileBox q J, poissonProfile α β t τ * localSurprise (α / β) τ t =
      ∑ τ ∈ profileBox q J, poissonProfile α β t τ *
        softmaxEntropy (fun r => (τ r : ℝ) * Real.log (α / β)) := by
  have hρ : 0 < α / β := div_pos hα hβ
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hS := box_symm (q := q) J α β (fun t τ => localSurprise (α / β) τ t) (fun π t τ => by
    unfold localSurprise
    rw [← Equiv.sum_comp π (fun r => (α / β) ^ τ r)]; rfl)
  have hH := box_symm (q := q) J α β (fun _ τ => softmaxEntropy (fun r => (τ r : ℝ) * Real.log (α / β)))
    (fun π t τ => by
      unfold softmaxEntropy softmax
      rw [← Equiv.sum_comp π, ← Equiv.sum_comp π (fun j => Real.exp (_ * _))]; rfl)
  have h1 : ∑ t', ∑ τ ∈ profileBox q J, poissonProfile α β t' τ * localSurprise (α / β) τ t' =
      ∑ t', ∑ τ ∈ profileBox q J, poissonProfile α β t' τ *
        softmaxEntropy (fun r => (τ r : ℝ) * Real.log (α / β)) := by
    rw [Finset.sum_comm, Finset.sum_comm (s := univ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [poissonProfile_eq hβ, mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_localSurprise hρ hq, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun t' _ => hS t' t, Finset.sum_congr rfl fun t' _ => hH t' t] at h1
  simpa [hq'] using h1

end InfoTheory.PaperProofs.HypergraphSbmSubksThreshold
