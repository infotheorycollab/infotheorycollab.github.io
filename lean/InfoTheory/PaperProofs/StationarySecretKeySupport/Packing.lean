import InfoTheory.PaperProofs.StationarySecretKeySupport.Tails

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

/-! Finite binning estimates, with deterministic selection for all decoders. -/

variable {Ω A W G I : Type} [Fintype Ω] [Fintype A] [Fintype W] [Fintype G]

open Classical in
theorem err_sum [DecidableEq A] (p : ProbDist Ω) (a b : Ω → A) :
    err p a b = ∑ i, if b i ≠ a i then p.pmf i else 0 := by
  classical
  have e := sum_pmf_mul_comp p (a ⊙ b) (fun t => if t.2 ≠ t.1 then (1:ℝ) else 0)
  simp only [pair,mul_ite,mul_one,mul_zero] at e
  refine Eq.trans (show err p a b = _ from ?_) (e.symm.trans ?_)
  · unfold err estErrorProb
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.2 = i.1 <;> simp [h]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : b i = a i <;> simp [h]

theorem err_lift {Y : Type} [Fintype Y] (p : ProbDist Ω) (f : Ω → Y) (a b : Y → A) :
    err (p.map f) a b = err p (a ∘ f) (b ∘ f) := by
  unfold err
  rw [map_comp_eq]
  rfl

theorem err_old {Y : Type} [Fintype Y] (p : ProbDist Ω) (q : ProbDist Y) (a b : Ω → A) :
    err (p.prod q) (liftPast a) (liftPast b) = err p a b := by
  rw [liftPast,liftPast,← err_lift,push_fst]

theorem err_image {Z : Type} [Fintype Z] (p : ProbDist Ω) (a b : Ω → A) (f : A → Z) :
    err p (f ∘ a) (f ∘ b) ≤ err p a b := by
  classical
  rw [err_sum,err_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : b i = a i <;> by_cases g : f (b i) = f (a i) <;> simp [h,g,p.nonneg]

def binSize (s : ℝ) (k : ℕ) := ⌈scale s ^ k⌉₊
theorem bin_lower (s : ℝ) (k : ℕ) : scale s ^ k ≤ (binSize s k : ℝ) := Nat.le_ceil _
theorem bin_pos (s : ℝ) (k : ℕ) : 0 < (binSize s k : ℝ) :=
  (pow_pos (scale_pos _) _).trans_le (bin_lower _ _)
instance sizeNeZero (s : ℝ) (k : ℕ) : NeZero (binSize s k) :=
  ⟨Nat.ne_of_gt (by exact_mod_cast bin_pos s k)⟩

theorem bin_upper {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : (binSize s k : ℝ) ≤ 2 * scale s ^ k := by
  have a : 1 ≤ scale s := Real.one_le_exp_iff.mpr (mul_nonneg hs (Real.log_pos (by norm_num)).le)
  have h := one_le_pow₀ a (n := k)
  unfold binSize
  linarith only [h,Nat.ceil_lt_add_one (pow_pos (scale_pos s) k).le]

theorem log_lower (s : ℝ) (k : ℕ) : (k:ℝ)*s ≤ log2 (binSize s k) := by
  simpa only [log_scale] using log_monotone (pow_pos (scale_pos s) k) (bin_lower s k)

theorem log_upper {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : log2 (binSize s k) ≤ 1+(k:ℝ)*s := by
  have h := log_monotone (bin_pos s k) (bin_upper hs k)
  have g : log2 2 = 1 := div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  rwa [log2_mul_pos (by norm_num) (pow_pos (scale_pos s) k),g,log_scale] at h

abbrev Labels (A : Type) (m l : ℕ) := A → Fin m × Fin l

open Classical in
def randomLabel (A : Type) [Fintype A] [DecidableEq A] (m l : ℕ) [NeZero m] [NeZero l] :
    ProbDist (Labels A m l) := ProbDist.uniform

variable {m l : ℕ} [NeZero m] [NeZero l]

def pubBin (g : Labels A m l) (a : A) := (g a).1
def secBin (g : Labels A m l) (a : A) := (g a).2

open Classical in
def guess [Nonempty A] (p : ProbDist Ω) (a : Ω → A) (y : Ω → W) (L : ℝ)
    (g : Labels A m l) (b : Fin m) (w : W) :=
  secBin g (chooseBin (candidates p a y L) (pubBin g) w b)

def mismatch [Nonempty A] (p : ProbDist Ω) (a : Ω → A) (y : Ω → W) (L : ℝ)
    (g : Labels A m l) :=
  err p (secBin g ∘ a) (fun i => guess p a y L g (pubBin g (a i)) (y i))

def leakage (p : ProbDist Ω) (a : Ω → A) (w : Ω → W) (g : Labels A m l) :=
  log2 l - HC p (secBin g ∘ a) ((pubBin g ∘ a) ⊙ w)

omit [Fintype A] [NeZero m] in
theorem leak_nn (p : ProbDist Ω) (a : Ω → A) (w : Ω → W) (g : Labels A m l) :
    0 ≤ leakage p a w g := by
  apply sub_nonneg.mpr
  rw [HC_dist]
  simpa only [Fintype.card_fin] using condEntropy_le_log2_card
    (p.map ((secBin g ∘ a) ⊙ (pubBin g ∘ a) ⊙ w))

open Classical in
theorem mean_error [DecidableEq A] [Nonempty A] (p : ProbDist Ω) (a : Ω → A) (y : Ω → W)
    (L : ℝ) (hl : 0 < L) (m l : ℕ) [NeZero m] [NeZero l] :
    (∑ g, (randomLabel A m l).pmf g * mismatch p a y L g) ≤
    (∑ i, if a i ∉ candidates p a y L (y i) then p.pmf i else 0) + L / m := by
  classical
  let q := randomLabel A m l
  let r (g : Labels A m l) (i : Ω) := chooseBin (candidates p a y L) (pubBin g) (y i) (pubBin g (a i))
  have hc : Collision q pubBin (m:ℝ) := by
    have e := uniform_collision (A := A) (AddMonoidHom.fst (Fin m) (Fin l))
      (fun i => ⟨(i,0),rfl⟩)
    rw [Fintype.card_fin] at e
    exact e
  calc
    _ ≤ ∑ g, q.pmf g * err p a (r g) :=
      Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
        (err_image p a (r g) (secBin g)) (q.nonneg g)
    _ ≤ _ := by
      simp_rw [err_sum,Finset.mul_sum]
      rw [Finset.sum_comm]
      have t : L / (m:ℝ) = ∑ i, p.pmf i * (L / m) := by rw [← Finset.sum_mul,p.sum_one,one_mul]
      conv_rhs => rhs; rw [t]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
      have e : (∑ g, q.pmf g * (if r g i ≠ a i then p.pmf i else 0)) =
          p.pmf i * ∑ g, if r g i ≠ a i then q.pmf g else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro g _
        split <;> simp [mul_comm]
      rw [e]
      by_cases h : a i ∈ candidates p a y L (y i)
      · simp only [h,not_true_eq_false,↓reduceIte,zero_add]
        apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
        apply le_trans _ ((list_error q _ _ _ hm hc _ _ h).trans
          (div_le_div_of_nonneg_right (candidate_count _ _ _ L hl _) hm.le))
        refine Finset.sum_le_sum fun g _ => ?_
        by_cases j : r g i = a i <;> unfold r at j ⊢ <;> simp [j]
      · simp only [h,not_false_eq_true,↓reduceIte]
        apply le_add_of_le_of_nonneg _ (mul_nonneg (p.nonneg i) (div_pos hl hm).le)
        apply mul_le_of_le_one_right (p.nonneg i)
        rw [← q.sum_one]
        exact Finset.sum_le_sum fun g _ => by split <;> simp [q.nonneg]

open Classical in
theorem mean_leak [DecidableEq A] (p : ProbDist Ω) (a : Ω → A) (w : Ω → W)
    (τ : ℝ) (ht : 0 ≤ τ) (m l : ℕ) [NeZero m] [NeZero l] :
    (∑ g, (randomLabel A m l).pmf g * leakage p a w g) ≤
      ((m:ℝ) * l) * τ / Real.log 2 +
      (∑ i, if τ * mass p w i < mass p (a ⊙ w) i then p.pmf i else 0) *
        (log2 m + log2 l) := by
  classical
  let q := randomLabel A m l
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hl : 0 < (l:ℝ) := Nat.cast_pos.mpr (NeZero.pos l)
  have hc : Collision q id ((m:ℝ)*l) := by
    have e := uniform_collision (A := A) (AddMonoidHom.id (Fin m × Fin l))
      (fun i => ⟨i,rfl⟩)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul] at e
    exact e
  have h := privacy_bound p q a w id _ τ (mul_pos hm hl) hc ht
  rw [log2_mul_pos hm hl] at h
  refine le_trans (Finset.sum_le_sum ?_) h
  intro g _
  apply mul_le_mul_of_nonneg_left _ (q.nonneg g)
  have t := public_label p (pubBin g ∘ a) (secBin g ∘ a) w (log2 l)
  rw [Fintype.card_fin] at t
  exact t

theorem select_seed (q : ProbDist G) (s : Finset I) (u : G → ℝ) (v : I → G → ℝ)
    (hu : ∀ g, 0 ≤ u g) (hv : ∀ i g, 0 ≤ v i g) (δ : ℝ) (hd : 0 < δ)
    (a : (∑ g, q.pmf g * u g) ≤ δ / (s.card + 2 : ℝ))
    (d : ∀ i ∈ s, (∑ g, q.pmf g * v i g) ≤ δ / (s.card + 2 : ℝ)) :
    ∃ g, u g ≤ δ ∧ ∀ i ∈ s, v i g ≤ δ := by
  classical
  let c := δ / (s.card + 2 : ℝ)
  have bound : (∑ g, q.pmf g * (u g + ∑ i ∈ s, v i g)) < ∑ g, q.pmf g * δ := by
    simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := s), ← Finset.sum_mul,q.sum_one,one_mul]
    apply lt_of_le_of_lt (add_le_add a (Finset.sum_le_sum d))
    rw [Finset.sum_const,nsmul_eq_mul]
    have e : c * ((s.card : ℝ)+2) = δ := div_mul_cancel₀ δ (by positivity)
    change c + s.card * c < δ
    have z : 0 < c := by unfold c; positivity
    linarith only [e,z]
  obtain ⟨g,_,hg⟩ := Finset.exists_lt_of_sum_lt bound
  have t := lt_of_mul_lt_mul_left hg (q.nonneg g)
  refine ⟨g,by linarith only [t,Finset.sum_nonneg (s := s) (fun i _ => hv i g)],?_⟩
  intro i hi
  have e := Finset.single_le_sum (f := fun j => v j g) (fun j _ => hv j g) hi
  linarith only [t,e,hu g]

run_cmd do
  for result in #[``err_sum,
      ``err_lift,
      ``err_old,
      ``err_image,
      ``bin_lower,
      ``bin_pos,
      ``bin_upper,
      ``log_lower,
      ``log_upper,
      ``leak_nn,
      ``mean_error,
      ``mean_leak,
      ``select_seed] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
