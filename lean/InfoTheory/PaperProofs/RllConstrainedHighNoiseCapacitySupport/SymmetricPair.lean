import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.SymmetricEntropy
import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ErasureConverse

/-! BSC finite-window pair converse by prediction with raw lag moments. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge
noncomputable section

variable {A : Type} [Fintype A] (P : ProbDist A)

def av (f : A → ℝ) := ∑ x, P.pmf x * f x

lemma av_sub (f g : A → ℝ) :
    av P (fun x => f x - g x) = av P f - av P g := by
  simp [av, mul_sub, sum_sub_distrib]

lemma av_scale (c : ℝ) (f : A → ℝ) :
    av P (fun x => c * f x) = c * av P f := by
  simp only [av, mul_sum, mul_left_comm c]

lemma av_sum {K : ℕ} (f : Fin K → A → ℝ) :
    av P (fun x => ∑ i, f i x) = ∑ i, av P (f i) := by
  simp only [av, mul_sum]
  rw [sum_comm]

lemma av_const (c : ℝ) : av P (fun _ => c) = c := by
  simp [av, ← sum_mul, P.sum_one]

lemma av_sign (f : A → Bool) : av P (fun x => spin (f x)) = meanSign (P.map f) := by
  unfold av
  rw [sum_pmf_mul_comp P f spin, Fintype.sum_bool]
  have h := (P.map f).sum_one
  rw [Fintype.sum_bool] at h
  simp [spin, meanSign]
  linarith

variable {n K : ℕ} (Q : ProbDist (Words n)) (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1)

def noisy := (((bsc p hp hu).power n).joint Q).snd

theorem bsc_character (s : Finset (Fin n)) :
    av (noisy Q p hp hu) (fun y => ∏ i ∈ s, spin (y i)) =
    av Q (fun x => ∏ i ∈ s, ((1-2*p)*spin (x i))) := by
  let W := bsc p hp hu
  unfold av
  change (∑ y : Words n, (∑ x, Q.pmf x * ∏ i, W.trans (x i) (y i)) *
    ∏ i ∈ s, spin (y i)) = _
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum]
  congr 1
  let F := fun (i : Fin n) (b : Bool) => W.trans (x i) b * (if i ∈ s then spin b else 1)
  calc
    _ = ∑ y : Words n, ∏ i, F i (y i) := by
      refine sum_congr rfl fun y _ => ?_
      simp only [F, prod_mul_distrib]
      simp
    _ = ∏ i, ∑ b, F i b := (Fintype.prod_sum F).symm
    _ = ∏ i, if i ∈ s then (1-2*p)*spin (x i) else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ s
      · cases hx : x i <;> simp [F, W, bsc, h, hx, spin] <;> ring
      · simp only [F, ite_eq_right h, mul_one, W.sum_one]
    _ = _ := by simp

theorem bsc_single (i : Fin n) :
    av (noisy Q p hp hu) (fun y => spin (y i)) =
      (1-2*p) * av Q (fun x => spin (x i)) := by
  simpa only [prod_singleton, av_scale] using bsc_character Q p hp hu {i}

theorem bsc_double (i j : Fin n) (h : i ≠ j) :
    av (noisy Q p hp hu) (fun y => spin (y i)*spin (y j)) =
      (1-2*p)^2 * av Q (fun x => spin (x i)*spin (x j)) := by
  have H := bsc_character Q p hp hu {i,j}
  simp only [prod_insert (notMem_singleton.mpr h), prod_singleton] at H
  rw [H, ← av_scale]
  congr 1
  funext x
  ring

lemma spin_bound (f g : A → Bool) :
    |av P (fun x => spin (f x)*spin (g x))| ≤ 1 := by
  unfold av
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [← P.sum_one]
  refine sum_le_sum fun x _ => ?_
  cases hf : f x <;> cases hg : g x <;> simp [spin, hf, hg, abs_of_nonneg (P.nonneg x)]

/-- A raw-correlation predictor. The diagonal term uses the exact second moment
of a sign before centering, and each off-diagonal error costs at most t³. -/
theorem raw_predict (z : A → ℝ) (w : Fin K → A → ℝ) (a : Fin K → ℝ)
    (m t : ℝ) (ht : 0 ≤ t) (hz : av P z = m) (hw : ∀ i, av P (w i) = m)
    (ha : ∀ i, |a i| ≤ t)
    (hc : ∀ i, av P (fun x => z x * w i x) = a i)
    (hd : ∀ i, av P (fun x => w i x * w i x) = 1)
    (ho : ∀ i j, i ≠ j → |av P (fun x => w i x * w j x)| ≤ t) :
    let f := fun x => m + ∑ i, a i * w i x
    (1-2*(K:ℝ)*t)*(m^2/2) + (∑ i, a i ^ 2)/2 - (K:ℝ)^2*t^3/2 ≤
      av P (fun x => z x * f x - (f x)^2/2) := by
  intro f
  have diag : (∑ i, ∑ j, (a i*a j)*av P (fun x => w i x*w j x)) ≤
      (∑ i, a i^2) + (K:ℝ)^2*t^3 := by
    calc
      _ ≤ ∑ i, ∑ j, ((if i = j then a i^2 else 0) + t^3) := by
        refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
        by_cases h : i = j
        · subst j
          rw [ite_eq_left rfl, hd]
          linarith [show 0 ≤ t^3 by positivity]
        rw [ite_eq_right h, zero_add]
        apply le_trans (le_abs_self _)
        rw [abs_mul, abs_mul, pow_succ t 2, sq]
        exact mul_le_mul (mul_le_mul (ha i) (ha j) (abs_nonneg _) ht)
          (ho i j h) (abs_nonneg _) (by positivity)
      _ = _ := by simp [sum_add_distrib]; ring
  have lin : (∑ i, (m*a i*m - a i*a i)) ≤ (K:ℝ)*t*m^2 - ∑ i, a i^2 := by
    rw [sum_sub_distrib]
    simp only [← sq]
    refine sub_le_sub ?_ le_rfl
    calc
      _ ≤ ∑ _i : Fin K, t*m^2 := by
        refine sum_le_sum fun i _ => ?_
        linarith only [mul_le_mul_of_nonneg_right (abs_le.mp (ha i)).2 (sq_nonneg m)]
      _ = _ := by simp; ring
  have e : (fun x => z x*f x - (f x)^2/2) = fun x =>
      m*z x - m^2/2 -
        (∑ i, (m*a i*w i x - a i*(z x*w i x))) -
        (1/2:ℝ)*(∑ i, ∑ j, (a i*a j)*(w i x*w j x)) := by
    funext x
    have h1 : (∑ i, (m*a i*w i x - a i*(z x*w i x))) =
        m*(∑ i, a i*w i x) - z x*(∑ i, a i*w i x) := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    have h2 : (∑ i, ∑ j, (a i*a j)*(w i x*w j x)) = (∑ i, a i*w i x)^2 := by
      rw [sq, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [h1, h2]
    unfold f
    ring
  rw [e]
  simp only [av_sub, av_const, av_scale, av_sum, hz, hw, hc]
  linarith only [diag, lin]

theorem bsc_window_pair (S : StationaryInput) (k : ℕ) :
    let t := (1-2*p)^2
    let D := outputGap (bscWindow (S.law (k+1)) p hp hu)
    t*S.bias^2/2 ≤ D ∧
      (1-2*(k:ℝ)*t)*(t*S.bias^2/2) + t^2*(∑ i : Fin k, S.r (k-i.val)^2)/2 -
        (k:ℝ)^2*t^3/2 ≤ D := by
  intro t D
  let X := S.law (k+1)
  let Y := noisy X p hp hu
  let z := fun y : Words (k+1) => spin (y (Fin.last k))
  let w := fun (i : Fin k) (y : Words (k+1)) => spin (y i.castSucc)
  let m := (1-2*p)*S.bias
  let a := fun i => av Y (fun y => z y*w i y)
  have hm : ∀ i : Fin (k+1), av Y (fun y => spin (y i)) = m := by
    intro i
    rw [bsc_single X p hp hu, av_sign X (fun x => x i)]
    have h := S.moments.single _ _ i.isLt
    rw [show @bitAt (k+1) i.val = (fun x => x i) by
      funext x
      simp [bitAt, i.isLt]] at h
    exact congrArg ((1-2*p)*·) h
  have bound : ∀ i j : Fin (k+1), i ≠ j →
      |av Y (fun y => spin (y i)*spin (y j))| ≤ t := by
    intro i j hij
    rw [bsc_double X p hp hu i j hij, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (spin_bound X (· i) (· j))
  have ht : 0 ≤ t := sq_nonneg _
  have mm : m^2 = t*S.bias^2 := mul_pow _ _ _
  have pred (f : Words k → ℝ) :
      av Y (fun y => z y * f (fun i => y i.castSucc) - (f (fun i => y i.castSucc))^2/2) ≤ D := by
    have h := outputGap_predictor (bscWindow X p hp hu) f
    unfold bscWindow at h
    rw [← sum_pmf_mul_comp] at h
    exact h
  constructor
  · have h := pred (fun _ => m)
    change av Y (fun y => z y*m - m^2/2) ≤ D at h
    simp only [av_sub, av_const, mul_comm (z _) m, av_scale] at h
    have hz : av Y z = m := hm _
    linarith only [mm, h, congrArg (m*·) hz]
  have aa (i : Fin k) : a i ^ 2 = t^2 * S.r (k-i.val)^2 := by
    change (av Y (fun y => spin (y (Fin.last k))*spin (y i.castSucc)))^2 = _
    rw [bsc_double X p hp hu _ _ (Fin.castSucc_ne_last i).symm, mul_pow]
    congr 1
    have h := S.moments.pair (k+1) k (k-i.val) (by omega) (by omega)
    rw [← h, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
    rw [show k-(k-i.val) = i.val by omega]
    have he : (fun x : Words (k+1) => spin (x (Fin.last k))*spin (x i.castSucc)) =
        fun x => spin (bitAt k x ^^ bitAt i.val x) := by
      funext x
      simp only [bitAt, dite_eq_left (Nat.lt_succ_self k), dite_eq_left (show i.val < k+1 by omega)]
      change spin (x (Fin.last k))*spin (x i.castSucc) =
        spin (x (Fin.last k) ^^ x i.castSucc)
      cases x (Fin.last k) <;> cases x i.castSucc <;> norm_num [spin]
    rw [he, av_sign X (fun x => bitAt k x ^^ bitAt i.val x)]
  have hd (i : Fin k) : av Y (fun x => w i x * w i x) = 1 := by
    have h : (fun x => w i x*w i x) = fun _ => (1:ℝ) := by
      funext x
      unfold w
      cases x i.castSucc <;> simp [spin]
    rw [h, av_const]
  have h := raw_predict Y z w a m t ht (hm _) (fun i => hm i.castSucc)
    (fun i => bound _ _ (Fin.castSucc_ne_last i).symm) (fun _ => rfl) hd
    (fun i j hij => bound i.castSucc j.castSucc (fun e => hij (Fin.castSucc_injective _ e)))
  dsimp only at h
  simp only [aa, mm, ← mul_sum] at h
  exact h.trans (pred (fun y => m + ∑ i, a i*spin (y i)))

end

run_cmd do
  for result in #[``bsc_character, ``bsc_single, ``bsc_double, ``raw_predict, ``bsc_window_pair] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
