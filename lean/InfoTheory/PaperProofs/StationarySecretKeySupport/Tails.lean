import InfoTheory.PaperProofs.StationarySecretKeySupport.Hashing

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! Exponentially small tails are needed because secrecy is unnormalized. -/
open Filter Topology
variable {Ω A W : Type} [Fintype Ω] [Fintype A] [Fintype W]

def tilt (p : ProbDist Ω) (f : Ω → ℝ) (t : ℝ) :=
  ∑ i, p.pmf i * Real.exp (t*f i)

theorem tilt_drop (p : ProbDist Ω) (f : Ω → ℝ) (h : ∑ i, p.pmf i * f i < 0) :
    ∃ t : ℝ, 0 < t ∧ tilt p f t < 1 := by
  have d : HasDerivAt (tilt p f) (∑ i, p.pmf i * f i) 0 := by
    have t (i : Ω) : HasDerivAt (fun z : ℝ => p.pmf i * Real.exp (z*f i))
        (p.pmf i * f i) 0 := by
      simpa using ((((hasDerivAt_id' (0:ℝ)).mul_const (f i)).exp).const_mul (p.pmf i))
    have eq : tilt p f = ∑ i, fun z : ℝ => p.pmf i * Real.exp (z*f i) := by
      funext z
      simp [tilt,Finset.sum_apply]
    rw [eq]
    exact HasDerivAt.sum (fun i _ => t i)
  have g := d.tendsto_slope_zero_right.eventually (gt_mem_nhds h)
  obtain ⟨t,ht,hg⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and g).exists
  change 0 < t at ht
  exact ⟨t,ht,by
    have he : tilt p f 0 = 1 := by simp [tilt,p.sum_one]
    simp only [zero_add,smul_eq_mul,he] at hg
    exact sub_neg.mp (neg_of_mul_neg_right hg (inv_pos.mpr ht).le)⟩

open Classical in
theorem exp_tail (p : ProbDist Ω) (f : Ω → ℝ) (h : ∑ i, p.pmf i * f i < 0)
    (bad : (k : ℕ) → (Fin k → Ω) → Prop)
    (hb : ∀ k w, 0 < (iidDist p k).pmf w → bad k w → 0 ≤ ∑ j, f (w j)) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k,
      (∑ w, if bad k w then (iidDist p k).pmf w else 0) ≤ ρ^k := by
  classical
  obtain ⟨t,ht,g⟩ := tilt_drop p f h
  refine ⟨tilt p f t, Finset.sum_nonneg fun i _ =>
    mul_nonneg (p.nonneg i) (Real.exp_pos _).le, g, ?_⟩
  intro k
  have eq : tilt p f t ^ k =
      ∑ w : Fin k → Ω, (iidDist p k).pmf w * Real.exp (t * ∑ j, f (w j)) := by
    have e := Fintype.prod_sum (fun (_ : Fin k) (i : Ω) => p.pmf i * Real.exp (t*f i))
    simpa only [tilt,Finset.prod_const, Finset.card_univ, Fintype.card_fin, iidDist,
      Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum] using e
  rw [eq]
  apply Finset.sum_le_sum
  intro w _
  have hp := (iidDist p k).nonneg w
  split
  next a =>
    rcases hp.eq_or_lt with g' | g'
    · simp [← g']
    exact le_mul_of_one_le_right hp
      (Real.one_le_exp_iff.mpr (mul_nonneg ht.le (hb k w g' a)))
  next => exact mul_nonneg hp (Real.exp_pos _).le

def info (p : ProbDist Ω) (x : Ω → A) (w : Ω → W) (i : Ω) :=
  log2 (mass p w i) - log2 (mass p (x ⊙ w) i)

theorem info_mean (p : ProbDist Ω) (x : Ω → A) (w : Ω → W) :
    ∑ i, p.pmf i * info p x w i = HC p x w := by
  rw [HC,H_log,H_log]
  simp only [info,mul_sub,Finset.sum_sub_distrib]
  ring

theorem mass_copies (p : ProbDist Ω) (k : ℕ) (x : Ω → A) (v : Fin k → Ω) :
    mass (iidDist p k) (copies k x) v = ∏ i, mass p x (v i) := by
  rw [mass,copies_map]
  rfl

theorem joint_mass (p : ProbDist Ω) (k : ℕ) (x : Ω → A) (w : Ω → W) (v : Fin k → Ω) :
    mass (iidDist p k) (copies k x ⊙ copies k w) v =
      mass (iidDist p k) (copies k (x ⊙ w)) v := by
  classical
  simp only [mass, ProbDist.map]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [copies, pair, Prod.mk.injEq, funext_iff, forall_and]

theorem log_copies (p : ProbDist Ω) (k : ℕ) (x : Ω → A) (v : Fin k → Ω)
    (h : 0 < (iidDist p k).pmf v) :
    log2 (mass (iidDist p k) (copies k x) v) = ∑ i, log2 (mass p x (v i)) := by
  rw [mass_copies,log2, Real.log_prod,Finset.sum_div]
  · rfl
  intro i hi
  apply ne_of_gt
  apply lt_of_lt_of_le _ (mass_self p _ (v i))
  apply (p.nonneg _).lt_of_ne
  intro he
  have g : (iidDist p k).pmf v = 0 := Finset.prod_eq_zero hi he.symm
  exact h.ne' g

theorem info_sum (p : ProbDist Ω) (k : ℕ) (x : Ω → A) (w : Ω → W) (v : Fin k → Ω)
    (h : 0 < (iidDist p k).pmf v) :
    info (iidDist p k) (copies k x) (copies k w) v = ∑ i, info p x w (v i) := by
  rw [info,joint_mass,log_copies _ _ _ _ h,log_copies _ _ _ _ h]
  simp only [info,Finset.sum_sub_distrib]

def scale (x : ℝ) := Real.exp (x * Real.log 2)

theorem scale_pos (x : ℝ) : 0 < scale x := Real.exp_pos _
theorem scale_lt {x y : ℝ} (h : x < y) : scale x < scale y :=
  Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right h (Real.log_pos (by norm_num)))

theorem log_scale (x : ℝ) (k : ℕ) : log2 ((scale x)^k) = k*x := by
  rw [log2,Real.log_pow,scale,Real.log_exp,← mul_assoc,mul_div_cancel_right₀]
  exact (Real.log_pos (show (1:ℝ)<2 by norm_num)).ne'

theorem log_monotone {x y : ℝ} (hp : 0 < x) (h : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hp h) (Real.log_pos (by norm_num)).le

theorem heavy_bound (p : ProbDist Ω) (x : Ω → A) (w : Ω → W)
    (t : ℝ) (ht : t < HC p x w) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k,
      (∑ v, if (1 / scale t ^ k) * mass (iidDist p k) (copies k w) v <
          mass (iidDist p k) (copies k x ⊙ copies k w) v
        then (iidDist p k).pmf v else 0) ≤ ρ ^ k := by
  classical
  let f := fun i => t - info p x w i
  have m : ∑ i, p.pmf i * f i < 0 := by
    simp only [f,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,p.sum_one,info_mean]
    linarith
  let bad := fun k v => (1 / scale t ^ k) * mass (iidDist p k) (copies k w) v <
    mass (iidDist p k) (copies k x ⊙ copies k w) v
  have u : ∀ k v, 0 < (iidDist p k).pmf v → bad k v → 0 ≤ ∑ i, f (v i) := by
    intro k v hv hb
    unfold bad at hb
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ (pow_pos (scale_pos _) k)] at hb
    have g := log_monotone (hv.trans_le (mass_self _ _ v)) hb.le
    rw [log2_mul_pos (hv.trans_le (mass_self _ _ v)) (pow_pos (scale_pos _) k),log_scale] at g
    simp only [f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul]
    rw [← info_sum _ _ _ _ _ hv,info]
    linarith only [g]
  exact exp_tail p f m bad u

open Classical in
def candidates (p : ProbDist Ω) (x : Ω → A) (y : Ω → W) (L : ℝ) (w : W) :=
  Finset.univ.filter fun a => 0 < (p.map y).pmf w ∧
    (p.map y).pmf w ≤ (p.map (x ⊙ y)).pmf (a,w) * L

theorem candidate_count (p : ProbDist Ω) (x : Ω → A) (y : Ω → W)
    (L : ℝ) (hl : 0 < L) (w : W) : ((candidates p x y L w).card : ℝ) ≤ L := by
  classical
  let s := candidates p x y L w
  by_cases h : 0 < (p.map y).pmf w
  · have e : ∑ a, (p.map (x ⊙ y)).pmf (a,w) = (p.map y).pmf w := by
      simp only [ProbDist.map, pair, Prod.mk.injEq]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases t : y i = w <;> simp [t]
    have g : ∑ _a ∈ s, (p.map y).pmf w ≤ ∑ a ∈ s, (p.map (x ⊙ y)).pmf (a,w) * L :=
      Finset.sum_le_sum fun a ha => (Finset.mem_filter.mp ha).2.2
    have d : ∑ a ∈ s, (p.map (x ⊙ y)).pmf (a,w) ≤ ∑ a, (p.map (x ⊙ y)).pmf (a,w) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => (p.map _).nonneg _
    rw [Finset.sum_const,nsmul_eq_mul,← Finset.sum_mul] at g
    rw [e] at d
    exact le_of_mul_le_mul_right ((g.trans (mul_le_mul_of_nonneg_right d hl.le)).trans_eq
      (mul_comm _ _)) h
  · simp [candidates,h,hl.le]

open Classical in
theorem missing_bound (p : ProbDist Ω) (x : Ω → A) (w : Ω → W)
    (t : ℝ) (ht : HC p x w < t) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k,
      (∑ v, if copies k x v ∉ candidates (iidDist p k) (copies k x) (copies k w)
          (scale t ^ k) (copies k w v)
        then (iidDist p k).pmf v else 0) ≤ ρ ^ k := by
  classical
  let f := fun i => info p x w i - t
  have m : ∑ i, p.pmf i * f i < 0 := by
    simp only [f,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,p.sum_one,info_mean]
    linarith
  let bad := fun k v => copies k x v ∉ candidates (iidDist p k) (copies k x) (copies k w)
    (scale t ^ k) (copies k w v)
  have u : ∀ k v, 0 < (iidDist p k).pmf v → bad k v → 0 ≤ ∑ i, f (v i) := by
    intro k v hv hb
    have a := hv.trans_le (mass_self (iidDist p k) (copies k w) v)
    have c := hv.trans_le (mass_self (iidDist p k) (copies k x ⊙ copies k w) v)
    have l : mass (iidDist p k) (copies k x ⊙ copies k w) v * scale t ^ k <
        mass (iidDist p k) (copies k w) v := by
      by_contra! g
      exact hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,g⟩)
    have g := log_monotone (mul_pos c (pow_pos (scale_pos t) k)) l.le
    rw [log2_mul_pos c (pow_pos (scale_pos t) k),log_scale] at g
    simp only [f,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [← info_sum _ _ _ _ _ hv,info]
    linarith only [g]
  obtain ⟨ρ,l,g,h⟩ := exp_tail p f m bad u
  refine ⟨ρ,l,g,fun k => le_trans (le_of_eq ?_) (h k)⟩
  apply Finset.sum_congr rfl
  intro v _
  by_cases e : bad k v <;> unfold bad at e ⊢ <;> simp only [e,↓reduceIte]

run_cmd do
  for result in #[``tilt_drop,
      ``exp_tail,
      ``info_mean,
      ``mass_copies,
      ``joint_mass,
      ``log_copies,
      ``info_sum,
      ``scale_pos,
      ``scale_lt,
      ``log_scale,
      ``log_monotone,
      ``heavy_bound,
      ``candidate_count,
      ``missing_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
