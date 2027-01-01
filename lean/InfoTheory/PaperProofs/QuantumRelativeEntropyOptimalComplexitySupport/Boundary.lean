module
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-! Theorems 2(c) and 6(a) share a single pair of binary witnesses.
The reference eigenvalues are p and 1-p. The target is the point mass
on the first coordinate. Choosing the second reference with ratio
1 + 14ε/5 avoids a limit at the separation boundary. -/
@[expose] public section
noncomputable section
open Real MeasureTheory
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity

def mixCurve (p t : ℝ) := Real.binEntropy (p + t * (1 - p))
def goodOutputs (p ε : ℝ) := Set.Icc (-log p - ε) (-log p + ε)

lemma ratio_gap {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1/4) :
    2*ε < log (1+14*ε/5) := by
  rw [lt_log_iff_exp_lt (by positivity)]
  have he' : exp (1/2) < 17/10 := by
    have hs : exp (1/2)^2 = exp 1 := by rw [sq,← exp_add]; norm_num
    nlinarith [exp_one_lt_d9]
  have hh := convexOn_exp.2 (Set.mem_univ (1/2 : ℝ)) (Set.mem_univ (0 : ℝ))
    (show 0 ≤ 4*ε by positivity) (show 0 ≤ 1-4*ε by linarith) (by ring)
  simp only [smul_eq_mul, exp_zero, mul_zero, add_zero] at hh
  rw [show 4*ε*(1/2) = 2*ε by ring] at hh
  nlinarith only [hh,mul_lt_mul_of_pos_left he' he]

lemma binary_witness {κ ε : ℝ} (hk : 1 < κ) (he : 0 < ε)
    (hu : ε ≤ 1/4) (hl : ε ≤ log κ / 4) :
    let p := 1/κ
    let q := (1+14*ε/5)/κ
    0 < p ∧ p < q ∧ q < 1 ∧ 1 ≤ κ*p ∧ 1 ≤ κ*q ∧ 2*ε < -log p - (-log q) := by
  have hp := zero_lt_one.trans hk
  have hq : 1+14*ε/5 < κ := by linarith only [hl,he,log_le_sub_one_of_pos hp]
  dsimp
  refine ⟨by positivity,(div_lt_div_iff_of_pos_right hp).mpr (by linarith),
    (div_lt_one hp).mpr hq,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ hp.ne']
  · rw [mul_div_cancel₀ _ hp.ne']; linarith
  · rw [log_div one_ne_zero hp.ne',log_one,log_div (by positivity) hp.ne']
    linarith only [ratio_gap he hu]

lemma upper_witness {κ ε : ℝ} (hk : 2 ≤ κ) (hl : ε ≤ log κ / 4) :
    (1+14*ε/5)/κ ≤ 1-1/κ^2 := by
  have hp : 0 < κ := by linarith
  have ht := log_le_sub_one_of_pos (show 0 < κ/2 by positivity)
  rw [log_div hp.ne' (by norm_num)] at ht
  have hh : 1+14*ε/5 ≤ κ-1/2 := by linarith only [hl,ht,log_two_lt_d9,hk]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hh hp.le,hk]

lemma slope_uniform {κ z u : ℝ} (hk : 2 ≤ κ) (hz : 0 < z) (hz' : z ≤ 1)
    (hu : 1/κ ≤ u) (hu' : z/κ^2 ≤ 1-u) :
    |(log (1-u) - log u)*z| ≤ 2*log κ := by
  have hp : 0 < κ := by linarith
  have hu₀ := (show 0 < 1/κ by positivity).trans_le hu
  have hu₁ := (show 0 < z/κ^2 by positivity).trans_le hu'
  have hx := log_le_log (show 0 < z/κ^2 by positivity) hu'
  have hy := log_le_log (show 0 < 1/κ by positivity) hu
  rw [log_div hz.ne' (by positivity), log_pow] at hx
  push_cast at hx
  rw [log_div one_ne_zero hp.ne',log_one] at hy
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [log_inv,← one_div] at ht
  have hzt := (le_div_iff₀ hz).mp (le_sub_iff_add_le.mp ht)
  have hlog : 1 ≤ 2*log κ := by
    linarith only [log_two_gt_d9,log_le_log (show (0 : ℝ) < 2 by norm_num) hk]
  have h₁ := Real.log_nonpos hu₀.le (by linarith only [hu₁])
  have h₂ := Real.log_nonpos hu₁.le (by linarith only [hu₀])
  apply abs_le.mpr
  constructor
  · nlinarith only [hzt, mul_le_mul_of_nonneg_right hx hz.le, mul_nonpos_of_nonpos_of_nonneg h₁ hz.le,
      mul_nonneg (sub_nonneg.mpr hlog) (sub_nonneg.mpr hz')]
  · nlinarith only [mul_le_mul_of_nonneg_right hy hz.le, mul_nonpos_of_nonpos_of_nonneg h₂ hz.le,
      mul_nonneg (show 0 ≤ log κ by linarith only [hlog]) (sub_nonneg.mpr hz'), hlog]

lemma binary_curve_distance {p q κ t : ℝ} (hk : 2 ≤ κ) (hp : 1/κ ≤ p)
    (hq : q ≤ 1-1/κ^2) (hpq : p < q) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    |mixCurve p t - mixCurve q t| ≤ 2*log κ*(q-p) := by
  have hk' : 0 < κ := by linarith
  have hl := log_nonneg (show 1 ≤ κ by linarith)
  rcases ht.2.eq_or_lt with he|hu
  · rw [he]
    simp [mixCurve]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hpq.le)
  let a := p + t*(1-p)
  let b := q + t*(1-q)
  have he : b-a = (1-t)*(q-p) := by unfold a b; ring
  have hab : a < b := sub_pos.mp (he.symm ▸ mul_pos (sub_pos.mpr hu) (sub_pos.mpr hpq))
  have hl₀ : 1/κ ≤ a := hp.trans (le_add_of_nonneg_right (mul_nonneg ht.1
    (by linarith only [hpq,hq, show 0 ≤ 1/κ^2 by positivity])))
  have hl₁ : (1-t)/κ^2 ≤ 1-b := by
    unfold b
    rw [div_eq_mul_one_div]
    nlinarith only [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hu.le)]
  have h₀ : 0 < a := (show 0 < 1/κ by positivity).trans_le hl₀
  have h₁ : b < 1 := sub_pos.mp ((div_pos (sub_pos.mpr hu) (by positivity)).trans_le hl₁)
  have hd (u : ℝ) (hx : u ∈ Set.Icc a b) :=
    hasDerivAt_binEntropy (h₀.trans_le hx.1).ne' (hx.2.trans_lt h₁).ne
  obtain ⟨u,hx,hm⟩ := exists_hasDerivAt_eq_slope binEntropy
    (fun x => log (1-x) - log x) hab
    (fun x h => (hd x h).continuousAt.continuousWithinAt)
    (fun x h => hd x (Set.Ioo_subset_Icc_self h))
  have hs := slope_uniform hk (sub_pos.mpr hu) (by linarith only [ht.1])
    (hl₀.trans hx.1.le) (hl₁.trans (sub_le_sub_left hx.2.le _))
  change |binEntropy a - binEntropy b| ≤ _
  rw [abs_sub_comm, ← (eq_div_iff (sub_pos.mpr hab).ne').mp hm, he, ← mul_assoc, abs_mul,
    abs_of_pos (sub_pos.mpr hpq)]
  exact mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hpq.le)

theorem curve_barrier {κ ε : ℝ} (hk : 2 ≤ κ) (he : 0 < ε)
    (he' : ε ≤ 1/4) (he'' : ε ≤ log κ / 4) :
    ∃ p q : ℝ, 0 < p ∧ p < q ∧ q < 1 ∧ 1 ≤ κ*p ∧ 1 ≤ κ*q ∧
      2*ε < -log p - (-log q) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, |mixCurve p t - mixCurve q t| ≤ 28*ε*log κ/(5*κ)) ∧
      (∀ δ : ℝ, 3*ε*log κ/κ ≤ δ →
        ∃ f : ℝ → ℝ, (∀ t ∈ Set.Icc (0:ℝ) 1,
          |f t - mixCurve p t| ≤ δ ∧ |f t - mixCurve q t| ≤ δ) ∧
          ∀ μ : Measure ℝ, IsProbabilityMeasure μ →
            μ.real (goodOutputs p ε) ≤ 1/2 ∨ μ.real (goodOutputs q ε) ≤ 1/2) := by
  have hk₁ : 1 < κ := by linarith
  have hk₀ := zero_lt_one.trans hk₁
  let p := 1/κ
  let q := (1+14*ε/5)/κ
  obtain ⟨h₀,hpq,h₁,hp,hq,hgap⟩ := binary_witness hk₁ he he' he''
  have hcurve (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      |mixCurve p t - mixCurve q t| ≤ 28*ε*log κ/(5*κ) := by
    apply (binary_curve_distance hk le_rfl (upper_witness hk he'') hpq ht).trans
    apply le_of_eq
    field_simp
    ring
  refine ⟨p,q,h₀,hpq,h₁,hp,hq,hgap,hcurve,?_⟩
  intro δ hδ
  refine ⟨fun t => (mixCurve p t + mixCurve q t)/2,?_,?_⟩
  · intro t ht
    have ht' := abs_le.mp (hcurve t ht)
    have hdom : 28*ε*log κ/(5*κ) ≤ 2*δ := by
      apply le_trans _ (mul_le_mul_of_nonneg_left hδ (by norm_num : (0:ℝ) ≤ 2))
      have hl := log_pos hk₁
      field_simp
      norm_num
    dsimp
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [ht'.1,ht'.2,hdom]
  · intro μ hμ
    have hd : Disjoint (goodOutputs p ε) (goodOutputs q ε) := by
      apply Set.disjoint_left.mpr
      intro r hp' hq'
      change 2*ε < -log p - (-log q) at hgap
      linarith only [hp'.1,hq'.2,hgap]
    have hh : μ.real (goodOutputs p ε ∪ goodOutputs q ε) ≤ 1 := measureReal_le_one
    rw [measureReal_union hd (show MeasurableSet (goodOutputs q ε) from measurableSet_Icc) (measure_ne_top _ _) (measure_ne_top _ _)] at hh
    by_cases h : μ.real (goodOutputs p ε) ≤ 1/2
    · exact Or.inl h
    · exact Or.inr (by linarith)

def distanceSq (p q : ℝ) := (√p-√q)^2 + (√(1-p)-√(1-q))^2
def entry (p : ℝ) (x : Bool) := if x then √p else √(1-p)
def amp {n : ℕ} (p : ℝ) (x : Fin n → Bool) := ∏ i, entry p (x i)
def testProb {n : ℕ} (p : ℝ) (f : (Fin n → Bool) → ℝ) := ∑ x, f x * amp p x ^ 2

lemma root_dist_le {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    (√p-√q)^2 ≤ (p-q)^2/p := by
  rw [le_div_iff₀ hp]
  have hs : p ≤ (√p+√q)^2 := by
    nlinarith only [sq_sqrt hp.le,sq_nonneg (√q),mul_nonneg (sqrt_nonneg p) (sqrt_nonneg q)]
  apply (mul_le_mul_of_nonneg_left hs (sq_nonneg (√p-√q))).trans
  rw [← mul_pow, mul_comm (√p-√q), ← sq_sub_sq, sq_sqrt hp.le, sq_sqrt hq]

lemma overlap (n : ℕ) (p q : ℝ) :
    (∑ x : Fin n → Bool, amp p x * amp q x) =
      (√p*√q + √(1-p)*√(1-q))^n := by
  simp only [amp, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => entry p b * entry q b)]
  simp [entry]

lemma amp_total (n : ℕ) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    ∑ x : Fin n → Bool, amp p x ^ 2 = 1 := by
  simp only [sq, overlap, mul_self_sqrt hp.1, mul_self_sqrt (sub_nonneg.mpr hp.2),
    show p + (1-p) = 1 by ring, one_pow]

lemma amp_dist (n : ℕ) {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (∑ x : Fin n → Bool, (amp p x - amp q x)^2) ≤ n * distanceSq p q := by
  let r := √p*√q + √(1-p)*√(1-q)
  have h₀ : 0 ≤ r := by unfold r; positivity
  have hd : distanceSq p q = 2 - 2*r := by
    unfold distanceSq r
    nlinarith only [sq_sqrt hp.1,sq_sqrt hq.1,sq_sqrt (sub_nonneg.mpr hp.2),
      sq_sqrt (sub_nonneg.mpr hq.2)]
  have hb : 1 + n*(r-1) ≤ r^n := by
    simpa only [show 1+(r-1) = r by ring] using one_add_mul_le_pow (by linarith : (-2:ℝ) ≤ r-1) n
  simp only [sub_sq, mul_assoc, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, amp_total n hp, amp_total n hq, overlap, hd]
  unfold r at *
  linarith only [hb]

lemma decision_bound {ι : Type} [Fintype ι] (a b f : ι → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) (hb : ∑ i, b i ^ 2 = 1) (hf : ∀ i, f i ∈ Set.Icc (0 : ℝ) 1) :
    ((∑ i, f i * a i^2) - ∑ i, f i * b i^2)^2 ≤ ∑ i, (a i-b i)^2 := by
  let h := fun i => (a i + b i) * (2*f i - 1)
  have h₂ : ∑ i, h i^2 ≤ 4 := by
    calc
      _ ≤ ∑ i, (2 * a i^2 + 2 * b i^2) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hm : (2*f i - 1)^2 ≤ 1 := by
          nlinarith only [mul_nonneg (hf i).1 (sub_nonneg.mpr (hf i).2)]
        unfold h
        rw [mul_pow]
        apply (mul_le_of_le_one_right (sq_nonneg _) hm).trans
        nlinarith only [sq_nonneg (a i-b i)]
      _ = 4 := by rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,ha,hb]; norm_num
  have h₁ : ∑ i, (a i-b i) * h i = 2*((∑ i, f i * a i^2) - ∑ i, f i * b i^2) := by
    calc
      _ = ∑ i, (2*(f i * a i^2 - f i * b i^2) - (a i^2 - b i^2)) :=
        Finset.sum_congr rfl fun i _ => by unfold h; ring
      _ = _ := by simp only [Finset.sum_sub_distrib,← Finset.mul_sum,ha,hb,sub_self,sub_zero]
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => a i-b i) h
  rw [h₁] at hc
  have h₀ : 0 ≤ ∑ i, (a i-b i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hc,mul_le_mul_of_nonneg_left h₂ h₀]

lemma boundary_close {κ ε : ℝ} (hk : 1 < κ) (he : 0 < ε)
    (hu : ε ≤ 1/4) (hl : ε ≤ log κ/4) :
    distanceSq (1/κ) ((1+14*ε/5)/κ) ≤ (196/25) * ε^2/(κ-1) := by
  have hk₀ := zero_lt_one.trans hk
  obtain ⟨hp,hpq,hq,_⟩ := binary_witness hk he hu hl
  have h₁ := root_dist_le hp (hp.trans hpq).le
  have h₂ := root_dist_le (sub_pos.mpr (hpq.trans hq)) (sub_nonneg.mpr hq.le)
  unfold distanceSq
  apply (add_le_add h₁ h₂).trans
  have ht : 1-1/κ = (κ-1)/κ := by field_simp
  rw [ht]
  apply le_of_eq
  have hs := sub_pos.mpr hk
  field_simp
  ring


theorem copy_converse {κ ε : ℝ} (hk : 1 < κ) (he : 0 < ε)
    (hu : ε ≤ 1/4) (hl : ε ≤ log κ/4) {n : ℕ}
    (f : (Fin n → Bool) → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hp : 2/3 ≤ testProb (1/κ) f) (hq : testProb ((1+14*ε/5)/κ) f ≤ 1/3) :
    2 * (κ-1) / (153*ε^2) ≤ (n : ℝ) := by
  obtain ⟨hp₀,hpq,hq₁,_⟩ := binary_witness hk he hu hl
  have hp' : 1/κ ∈ Set.Icc (0 : ℝ) 1 := ⟨hp₀.le,(hpq.trans hq₁).le⟩
  have hq' : (1+14*ε/5)/κ ∈ Set.Icc (0 : ℝ) 1 := ⟨(hp₀.trans hpq).le,hq₁.le⟩
  have hd := (decision_bound _ _ f (amp_total n hp') (amp_total n hq') hf).trans
    ((amp_dist n hp' hq').trans (mul_le_mul_of_nonneg_left (boundary_close hk he hu hl)
      (Nat.cast_nonneg n)))
  unfold testProb at hp hq
  have hc := (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3)
    (show 1/3 ≤ testProb (1/κ) f - testProb ((1+14*ε/5)/κ) f by unfold testProb; linarith) 2).trans hd
  rw [← mul_div_assoc, le_div_iff₀ (sub_pos.mpr hk)] at hc
  rw [div_le_iff₀ (by positivity)]
  linarith only [hc,hk]


/-! The controlled-rotation lower bound for purified queries.
The real and imaginary components of a complex register may be stored
on two copies of the workspace. At each call, independently on each
pair of coordinates, one can choose the rotation, its inverse or the
identity. The free gates may be arbitrary distance preserving maps. -/
variable {ι : Type} [Fintype ι]
abbrev StateVec (ι : Type) := ι × Bool → ℝ

def energy (x : StateVec ι) := ∑ i, x i ^ 2
def chord (x y : StateVec ι) := √(energy (x - y))

def call (kind : ι → Option Bool) (p : ℝ) (x : StateVec ι) : StateVec ι :=
  fun (i,t) => match kind i with
    | none => x (i,t)
    | some dir =>
      let a := √p
      let b := if dir then √(1-p) else -√(1-p)
      if t then a*x (i,true) - b*x (i,false) else b*x (i,true) + a*x (i,false)

structure FreeGate (ι : Type) [Fintype ι] where
  map : StateVec ι → StateVec ι
  norm : ∀ x, energy (map x) = energy x
  iso : ∀ x y, chord (map x) (map y) = chord x y

structure Circuit (ι : Type) [Fintype ι] where
  init : StateVec ι
  unit : energy init = 1
  kind : ℕ → ι → Option Bool
  gate : ℕ → FreeGate ι
  readout : StateVec ι
  valid : ∀ i, readout i ∈ Set.Icc (0 : ℝ) 1

def Circuit.run (C : Circuit ι) (p : ℝ) : ℕ → StateVec ι
  | 0 => C.init
  | n+1 => (C.gate n).map (call (C.kind n) p (C.run p n))

def Circuit.accept (C : Circuit ι) (p : ℝ) (n : ℕ) :=
  ∑ i, C.readout i * C.run p n i ^ 2

lemma energy_nn (x : StateVec ι) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma chord_triangle (x y z : StateVec ι) :
    chord x z ≤ chord x y + chord y z := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (x-y) (y-z)
  have hh : (∑ i, (x-y) i * (y-z) i) ≤ chord x y * chord y z := by
    apply (le_abs_self _).trans
    rw [← sqrt_sq_eq_abs,chord,chord,← sqrt_mul (energy_nn _)]
    exact sqrt_le_sqrt hcs
  have he : energy (x - z) = energy (x-y) + energy (y-z) + 2 * ∑ i, (x-y) i * (y-z) i := by
    unfold energy
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    ring
  apply le_of_sq_le_sq _ (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
  unfold chord at *
  rw [add_sq, sq_sqrt (energy_nn _),sq_sqrt (energy_nn _),sq_sqrt (energy_nn _)]
  linarith only [he,hh]

lemma call_unit (kind : ι → Option Bool) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (x : StateVec ι) : energy (call kind p x) = energy x := by
  simp only [energy,Fintype.sum_prod_type,Fintype.sum_bool]
  apply Finset.sum_congr rfl
  intro i _
  have hr : ∀ a b : ℝ, a^2+b^2=1 →
      (a*x (i,true) - b*x (i,false))^2 + (b*x (i,true) + a*x (i,false))^2 =
      x (i,true)^2 + x (i,false)^2 := by
    intro a b h
    calc
      _ = (a^2+b^2)*(x (i,true)^2 + x (i,false)^2) := by ring
      _ = _ := by rw [h,one_mul]
  cases e : kind i with
  | none => simp [call,e]
  | some dir =>
    cases dir <;> simp only [call,e, Bool.false_eq_true, ↓reduceIte] <;>
      apply hr <;> simp [sq_sqrt hp.1,sq_sqrt (sub_nonneg.mpr hp.2)]

lemma call_iso (kind : ι → Option Bool) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (x y : StateVec ι) : chord (call kind p x) (call kind p y) = chord x y := by
  have he : call kind p x - call kind p y = call kind p (x-y) := by
    funext ⟨i,t⟩
    cases e : kind i with
    | none => simp [call,e]
    | some dir => cases dir <;> cases t <;> simp [call,e] <;> ring
  rw [chord,he,call_unit kind hp]; rfl

lemma call_change (kind : ι → Option Bool) (p q : ℝ) {x : StateVec ι} (hx : energy x = 1) :
    chord (call kind p x) (call kind q x) ≤ √(distanceSq p q) := by
  apply sqrt_le_sqrt
  rw [← mul_one (distanceSq p q), ← hx]
  simp only [energy,Fintype.sum_prod_type,Fintype.sum_bool,Finset.mul_sum, Pi.sub_apply]
  apply Finset.sum_le_sum
  intro i _
  cases e : kind i with
  | none => simp [call,e]; unfold distanceSq; positivity
  | some dir =>
    apply le_of_eq
    cases dir <;> simp [call,e,distanceSq] <;> ring

lemma Circuit.unit_run (C : Circuit ι) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) : energy (C.run p n) = 1 := by
  induction n with
  | zero => exact C.unit
  | succ n ih => rw [Circuit.run,FreeGate.norm,call_unit _ hp,ih]

lemma Circuit.hybrid (C : Circuit ι) {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    chord (C.run p n) (C.run q n) ≤ n * √(distanceSq p q) := by
  induction n with
  | zero => simp [chord,energy,Circuit.run]
  | succ n ih =>
    rw [Circuit.run,Circuit.run, FreeGate.iso, Nat.cast_succ, add_mul, one_mul]
    apply (chord_triangle _ (call (C.kind n) p (C.run q n)) _).trans
    rw [call_iso _ hp]
    exact add_le_add ih (call_change _ _ _ (C.unit_run hq n))

lemma Circuit.hybrid_test (C : Circuit ι) {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (hq : q ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    C.accept p n - C.accept q n ≤ n * √(distanceSq p q) := by
  apply le_trans _ (C.hybrid hp hq n)
  have hd := decision_bound (C.run p n) (C.run q n) C.readout
    (C.unit_run hp n) (C.unit_run hq n) C.valid
  apply (le_abs_self _).trans
  rw [← sqrt_sq_eq_abs]
  exact sqrt_le_sqrt hd

theorem query_converse {κ ε : ℝ} (hk : 1 < κ) (he : 0 < ε)
    (hu : ε ≤ 1/4) (hl : ε ≤ log κ/4) {n : ℕ}
    (C : Circuit ι) (hp : 2/3 ≤ C.accept (1/κ) n)
    (hq : C.accept ((1+14*ε/5)/κ) n ≤ 1/3) :
    √(2/17) / 3 * (√(κ-1) / ε) ≤ (n : ℝ) := by
  obtain ⟨hp₀,hpq,hq₁,_⟩ := binary_witness hk he hu hl
  have hd := C.hybrid_test (p := 1/κ) (q := (1+14*ε/5)/κ)
    ⟨hp₀.le,(hpq.trans hq₁).le⟩ ⟨(hp₀.trans hpq).le,hq₁.le⟩ n
  have hb := (show 1/3 ≤ C.accept (1/κ) n - C.accept ((1+14*ε/5)/κ) n by
    linarith only [hp,hq]).trans hd
  have hc := boundary_close hk he hu hl
  have hg := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/3) hb 2
  have hn : 0 ≤ distanceSq (1/κ) ((1+14*ε/5)/κ) := by unfold distanceSq; positivity
  rw [mul_pow,sq_sqrt hn] at hg
  have hm := hg.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  rw [← mul_div_assoc,le_div_iff₀ (sub_pos.mpr hk)] at hm
  apply le_of_sq_le_sq _ (Nat.cast_nonneg _)
  rw [mul_pow,div_pow,div_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2/17),
    sq_sqrt (sub_nonneg.mpr hk.le),← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hm,hk]

/-- Full precision range used for the constant-rank converse. Clipping
(1 + 1.72 ε)²/κ at one keeps strict separation and removes the need
to take a limit of the estimator as the second mass varies. -/
theorem full_range_binary {κ ε : ℝ} (hk : 2 ≤ κ) (he : 0 < ε)
    (hu : ε < 1) (hl : ε < log κ/2) :
    ∃ p q, p ∈ Set.Icc (0:ℝ) 1 ∧ q ∈ Set.Icc (0:ℝ) 1 ∧ 1 ≤ κ*p ∧ 1 ≤ κ*q ∧
      2*ε < -log p - -log q ∧ distanceSq p q ≤ 44*ε^2/κ := by
  have hk₀ : 0 < κ := by linarith
  let a := 1 + 43*ε/25
  have ha : 1 < a := by unfold a;linarith
  have ha' : 0 < a := zero_lt_one.trans ha
  have hh := convexOn_exp.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ))
    he.le (sub_nonneg.mpr hu.le) (by ring)
  simp only [smul_eq_mul,exp_zero,mul_zero,mul_one,add_zero] at hh
  have hae : exp ε < a := by
    unfold a
    linarith only [hh,mul_lt_mul_of_pos_right exp_one_lt_d9 he,he]
  let p := 1/κ
  let q := min 1 (a^2/κ)
  have hq : q ≤ 1 := min_le_left _ _
  have h₀ : q ≤ a^2/κ := min_le_right _ _
  have hp : 0 < p := by unfold p;positivity
  have hs : p < 1 := (div_lt_one hk₀).mpr (by linarith)
  have heq : exp (2*ε) < q*κ := by
    apply (div_lt_iff₀ hk₀).mp
    apply lt_min
    · apply (div_lt_one hk₀).mpr
      exact (lt_log_iff_exp_lt hk₀).mp (by linarith)
    · apply (div_lt_div_iff_of_pos_right hk₀).mpr
      rw [two_mul,exp_add,← sq]
      nlinarith only [hae,exp_pos ε]
  have hpq : p < q := (div_lt_iff₀ hk₀).mpr ((one_lt_exp_iff.mpr (by positivity)).trans heq)
  have hb := hp.trans hpq
  refine ⟨p,q,⟨hp.le,hs.le⟩,⟨hb.le,hq⟩,?_,?_,?_,?_⟩
  · unfold p;rw [mul_div_cancel₀ _ hk₀.ne']
  · linarith only [heq,one_lt_exp_iff.mpr (show 0 < 2*ε by positivity)]
  · have hl' := (lt_log_iff_exp_lt (by positivity : 0 < q*κ)).mpr heq
    rw [log_mul hb.ne' hk₀.ne'] at hl'
    rw [show p = 1/κ from rfl,log_div one_ne_zero hk₀.ne',log_one]
    linarith
  · have hroot : (√p-√q)^2 ≤ (43/25:ℝ)^2*ε^2/κ := by
      have h₁ : √q ≤ a * √p := by
        apply le_of_sq_le_sq _ (by positivity)
        rw [mul_pow,sq_sqrt hp.le,sq_sqrt hb.le]
        unfold p
        exact h₀.trans_eq (by ring)
      rw [show (√p-√q)^2 = (√q-√p)^2 by ring]
      apply (pow_le_pow_left₀ (sub_nonneg.mpr (sqrt_le_sqrt hpq.le))
        (show √q-√p ≤ a*√p-√p by linarith) 2).trans_eq
      rw [show a * √p-√p = (43/25)*ε*√p by unfold a;ring,mul_pow,sq_sqrt hp.le]
      unfold p
      ring
    have hs' := root_dist_le (sub_pos.mpr hs) (sub_nonneg.mpr hq)
    have hd : q - p ≤ (32/5)*ε/κ := by
      have ht : a^2 - 1 ≤ (32/5)*ε := by
        unfold a
        nlinarith only [he,hu,mul_lt_mul_of_pos_left hu he]
      unfold p
      calc
        _ ≤ a^2/κ-1/κ := by linarith only [h₀]
        _ = (a^2-1)/κ := by ring
        _ ≤ _ := div_le_div_of_nonneg_right ht hk₀.le
    have hf : ((1-p)-(1-q))^2/(1-p) ≤ (32/5:ℝ)^2*ε^2/κ := by
      rw [show 1-p-(1-q)=q-p by ring]
      apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr hpq.le) hd 2)
        (sub_nonneg.mpr hs.le)).trans
      rw [show 1-p=(κ-1)/κ by unfold p;field_simp]
      have hh : 0 < κ-1 := by linarith
      field_simp
      <;> nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg ε)]
    exact (add_le_add hroot (hs'.trans hf)).trans (by
      rw [← add_div];apply div_le_div_of_nonneg_right _ hk₀.le;linarith only [sq_nonneg ε])

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity
end
