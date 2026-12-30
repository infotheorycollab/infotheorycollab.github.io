import InfoTheory.PaperProofs.StationarySecretKeySupport.Blocks

/-!
# One-shot conditional extraction by random binning

We bound the expected *unnormalized entropy deficit* directly. The key step
is the tangent bound for the logarithm on light conditional atoms. Heavy
atoms cost at most the logarithm of the number of bins. The hash can label
a pair consisting of a public bin and a secret bin.
-/

open InfoTheory InfoTheory.Bridge
noncomputable section
namespace InfoTheory.PaperProofs.StationarySecretKey

variable {Ω A W B G : Type} [Fintype Ω] [Fintype A] [Fintype W] [Fintype B] [Fintype G]

/-- Probability of the fiber of `x` through `i`. -/
def mass (p : ProbDist Ω) (x : Ω → A) (i : Ω) := (p.map x).pmf (x i)

theorem mass_self (p : ProbDist Ω) (x : Ω → A) (i : Ω) : p.pmf i ≤ mass p x i := by
  classical
  have t := Finset.single_le_sum (f := fun j => if x j = x i then p.pmf j else 0)
    (fun j _ => by split_ifs <;> simp [p.nonneg]) (Finset.mem_univ i)
  simpa [mass, ProbDist.map] using t

theorem mass_pair_le (p : ProbDist Ω) (x : Ω → A) (w : Ω → W) (i : Ω) :
    mass p (x ⊙ w) i ≤ mass p w i := by
  classical
  simp only [mass, ProbDist.map, pair, Prod.mk.injEq]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : w j = w i <;> by_cases k : x j = x i <;> simp [h,k,p.nonneg]

theorem H_log (p : ProbDist Ω) (x : Ω → A) :
    H p x = -(∑ i, p.pmf i * log2 (mass p x i)) := by
  have e := sum_pmf_mul_comp p x (fun a => log2 ((p.map x).pmf a))
  unfold H shannonEntropy mass
  rw [e, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold negPLogP
  by_cases h : (p.map x).pmf a ≤ 0
  · have hz := le_antisymm h ((p.map x).nonneg a)
    simp [hz]
  · simp [h]

open Classical in
def Collision (q : ProbDist G) (f : G → A → B) (L : ℝ) : Prop :=
  ∀ x y, x ≠ y → (∑ g, if f g x = f g y then q.pmf g else 0) ≤ 1 / L

theorem expected_mass (p : ProbDist Ω) (q : ProbDist G) (x : Ω → A) (w : Ω → W)
    (f : G → A → B) (L : ℝ) (hl : 0 < L) (hc : Collision q f L) (i : Ω) :
    (∑ g, q.pmf g * mass p ((f g ∘ x) ⊙ w) i) ≤
      mass p (x ⊙ w) i + mass p w i / L := by
  classical
  simp only [mass, ProbDist.map, Function.comp_apply, pair, Prod.mk.injEq,
    Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases e : w j = w i
  · by_cases t : x j = x i
    · simp [t,e,← Finset.sum_mul,q.sum_one,div_nonneg (p.nonneg j) hl.le]
    · have h := mul_le_mul_of_nonneg_right (hc _ _ t) (p.nonneg j)
      rw [Finset.sum_mul, one_div, inv_mul_eq_div] at h
      simp only [e,t,and_true,↓reduceIte,zero_add]
      simpa only [ite_mul, mul_ite, zero_mul, mul_zero] using h
  · simp [e]

/-- Tangent bound at 1, averaged after fixing one input atom. -/
theorem log_tangent (q : ProbDist G) (u : G → ℝ) (hu : ∀ g, 0 < u g)
    (a L τ : ℝ) (ha : 0 < a) (hl : 0 < L)
    (avg : (∑ g, q.pmf g * u g) ≤ τ * a + a / L) :
    (∑ g, q.pmf g * (log2 L + log2 (u g) - log2 a)) ≤ L * τ / Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ ∑ g, q.pmf g * ((L / a * u g - 1) / Real.log 2) := by
      refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (q.nonneg g)
      rw [← log2_mul_pos hl (hu g), ← log2_div_pos (mul_pos hl (hu g)) ha, log2]
      apply div_le_div_of_nonneg_right _ h2.le
      rw [div_mul_eq_mul_div]
      exact Real.log_le_sub_one_of_pos (div_pos (mul_pos hl (hu g)) ha)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left avg (div_pos hl ha).le
      have e : L / a * (τ * a + a / L) = L * τ + 1 := by field_simp
      simp only [← mul_div_assoc, mul_sub, mul_one, mul_left_comm (q.pmf _) (L/a),
        ← Finset.sum_div, Finset.sum_sub_distrib, q.sum_one, ← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (by linarith only [h,e]) h2.le

theorem deficit_sum (p : ProbDist Ω) (x : Ω → A) (w : Ω → W) (L : ℝ) :
    log2 L - HC p x w =
    ∑ i, p.pmf i * (log2 L + log2 (mass p (x ⊙ w) i) - log2 (mass p w i)) := by
  rw [HC, H_log, H_log]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, p.sum_one]
  ring

/-- One-shot privacy bound with an arbitrary threshold `τ` on conditional
probability. The first term is small for `Lτ ≪ 1`. On the heavy set only
its total probability times the number of label bits is charged. -/
theorem privacy_bound (p : ProbDist Ω) (q : ProbDist G) (x : Ω → A) (w : Ω → W)
    (f : G → A → B) (L τ : ℝ) (hl : 0 < L) (hc : Collision q f L) (ht : 0 ≤ τ) :
    (∑ g, q.pmf g * (log2 L - HC p (f g ∘ x) w)) ≤
      L * τ / Real.log 2 +
      (∑ i, if τ * mass p w i < mass p (x ⊙ w) i then p.pmf i else 0) * log2 L := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp_rw [deficit_sum, Finset.mul_sum]
  rw [Finset.sum_comm, show L*τ/Real.log 2 =
      ∑ i, p.pmf i * (L*τ/Real.log 2) by rw [← Finset.sum_mul, p.sum_one, one_mul],
    Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (p.nonneg i).eq_or_lt with he | hp
  · simp [← he]
  have ha := hp.trans_le (mass_self p w i)
  let u := fun g => mass p ((f g ∘ x) ⊙ w) i
  have hu : ∀ g, 0 < u g := fun g => hp.trans_le (mass_self p _ i)
  simp_rw [mul_left_comm (q.pmf _) (p.pmf i), ← Finset.mul_sum]
  by_cases h : τ * mass p w i < mass p (x ⊙ w) i
  · simp only [h, ↓reduceIte]
    apply le_add_of_nonneg_of_le (mul_nonneg hp.le (div_nonneg (mul_nonneg hl.le ht) h2.le))
    apply mul_le_mul_of_nonneg_left _ hp.le
    calc
      _ ≤ ∑ g, q.pmf g * log2 L := by
        refine Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (q.nonneg g)
        have b : log2 (u g) ≤ log2 (mass p w i) :=
          div_le_div_of_nonneg_right (Real.log_le_log (hu g) (mass_pair_le p _ _ _)) h2.le
        exact (sub_le_iff_le_add.mpr (add_le_add_right b _))
      _ = log2 L := by rw [← Finset.sum_mul, q.sum_one, one_mul]
  · simp only [h, ↓reduceIte, zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left (log_tangent q u hu _ L τ ha hl
      ((expected_mass p q x w f L hl hc i).trans
        (add_le_add_left (le_of_not_gt h) _))) hp.le

/-- Convert a joint-label deficit into a secrecy deficit conditioned on the
announced label. No normalization by block length occurs. -/
theorem public_label [Nonempty A] (p : ProbDist Ω) (pub : Ω → A) (key : Ω → B)
    (w : Ω → W) (bits : ℝ) :
    bits - HC p key (pub ⊙ w) ≤
    log2 (Fintype.card A) + bits - HC p (pub ⊙ key) w := by
  rw [HC_swap]
  have h := condEntropy_le_log2_card (p.map (pub ⊙ w))
  rw [← HC_dist] at h
  linarith only [h]

/-- One seed, two applications. Use a product group as label space, first with
the identity homomorphism (joint bin), then the first projection (public bin).
Translating just one input makes all label differences equiprobable. -/
theorem uniform_collision {V : Type} [Fintype V] [AddCommGroup V] [AddCommGroup B]
    [DecidableEq A] (h : V →+ B) (onto : Function.Surjective h) :
    Collision (ProbDist.uniform (α := A → V)) (fun f a => h (f a))
      (Fintype.card B : ℝ) := by
  classical
  intro x y hxy
  let q := ProbDist.uniform (α := A → V)
  let P (b : B) := ∑ f : A → V, if h (f x) - h (f y) = b then q.pmf f else 0
  have same (b : B) : P 0 = P b := by
    obtain ⟨v,hv⟩ := onto b
    let t : A → V := fun a => if a = x then v else 0
    unfold P
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
    intro f
    have e : h ((f + t) x) - h ((f + t) y) = h (f x) - h (f y) + b := by
      simp [t, hxy.symm, hv]
      abel
    change (if h (f x) - h (f y) = 0 then q.pmf f else 0) =
      (if h ((f+t) x) - h ((f+t) y) = b then q.pmf (f+t) else 0)
    rw [e]
    simp [q,ProbDist.uniform]
  have total : ∑ b, P b = 1 := by
    unfold P
    rw [Finset.sum_comm]
    simp [q.sum_one]
  have eq : (Fintype.card B : ℝ) * P 0 = 1 := by
    simpa using ((Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun b _ => same b)).trans total)
  have pos : (0 : ℝ) < Fintype.card B := Nat.cast_pos.mpr Fintype.card_pos
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm]
  simpa only [P, sub_eq_zero] using eq.le

open Classical in
def chooseBin [Nonempty A] (listAt : W → Finset A) (f : A → B) (w : W) (b : B) : A :=
  if h : ∃ a ∈ listAt w, f a = b then h.choose else Classical.arbitrary A

open Classical in
omit [Fintype A] [Fintype W] [Fintype B] in
theorem list_error [Nonempty A] (q : ProbDist G) (listAt : W → Finset A) (f : G → A → B)
    (L : ℝ) (hl : 0 < L) (hc : Collision q f L) (a : A) (w : W) (ha : a ∈ listAt w) :
    (∑ g, if chooseBin listAt (f g) w (f g a) ≠ a then q.pmf g else 0) ≤
      ((listAt w).card : ℝ) / L := by
  classical
  let S := (listAt w).erase a
  have bound (g : G) :
      (if chooseBin listAt (f g) w (f g a) ≠ a then q.pmf g else 0) ≤
        ∑ v ∈ S, if f g v = f g a then q.pmf g else 0 := by
    have nn (v : A) (_ : v ∈ S) : 0 ≤ if f g v = f g a then q.pmf g else 0 := by
      split <;> simp [q.nonneg]
    split
    next err =>
      have ex : ∃ v ∈ listAt w, f g v = f g a := ⟨a,ha,rfl⟩
      have he : chooseBin listAt (f g) w (f g a) = ex.choose := by simp only [chooseBin, ex, ↓reduceDIte]
      rw [he] at err
      have hv : ex.choose ∈ S := Finset.mem_erase.mpr ⟨err,ex.choose_spec.1⟩
      have t := Finset.single_le_sum nn hv
      simpa only [ex.choose_spec.2, ↓reduceIte] using t
    next => exact Finset.sum_nonneg nn
  apply (Finset.sum_le_sum (s := Finset.univ) (fun g _ => bound g)).trans
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _v ∈ S, 1 / L :=
      Finset.sum_le_sum fun v hv => hc v a (Finset.mem_erase.mp hv).1
    _ = (S.card : ℝ) / L := by simp [div_eq_mul_inv]
    _ ≤ _ := by
      exact div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.erase_subset _ _))) hl.le

run_cmd do
  for result in #[``mass_self,
      ``mass_pair_le,
      ``H_log,
      ``expected_mass,
      ``log_tangent,
      ``deficit_sum,
      ``privacy_bound,
      ``public_label,
      ``uniform_collision,
      ``list_error] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.StationarySecretKey
