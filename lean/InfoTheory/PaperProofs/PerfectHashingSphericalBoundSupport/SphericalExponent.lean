import InfoTheory.PaperProofs.PerfectHashingSphericalBoundSupport.CitedInputs
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Order.LiminfLimsup
import Lean.Util.CollectAxioms

/-! The angular normalization of the cited spherical-code bound and the unique
root of the perfect-hash rate equation. -/

noncomputable section

open InfoTheory Filter Set Topology Real
open scoped InnerProductSpace

open scoped Nat

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

/-- The spherical exponent in the paper's inner-product normalization. -/
def klExponent (s : ℝ) : ℝ := klSineExponent (√(1-s^2))

theorem kl_sine_eq_cosine {θ : ℝ} (hθ : 0 < θ) (hacute : θ < π/2) :
    klSineExponent (Real.sin θ) = klExponent (Real.cos θ) := by
  rw [klExponent, ← abs_sin_eq_sqrt_one_sub_cos_sq,abs_of_pos (sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos]))]

theorem kabatiansky_levenshtein_cosine (hKL : KabatianskyLevenshteinBound)
    (θ : ℝ) (hθ : 0 < θ) (hacute : θ < π/2) :
    limsup (fun N : ℕ => log2 (sphericalCodeMax N (Real.cos θ) : ℝ) / N) atTop ≤
      klExponent (Real.cos θ) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [← kl_sine_eq_cosine hθ hacute]
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x:=0) (fun N => ?_)) (hKL θ hθ hacute ε hε)
  apply div_nonneg _ (Nat.cast_nonneg _)
  cases h : sphericalCodeMax N (Real.cos θ) with
  | zero => simp [log2,h]
  | succ m => exact div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m)))) (Real.log_nonneg (by norm_num))

theorem spherical_code_count_bounded {N : ℕ} {s : ℝ} (hs : s < 1) :
    BddAbove (sphericalCodeSizes N s) := by
  classical
  let r := Real.sqrt (2*(1-s))/2
  have hr : 0 < r := div_pos (Real.sqrt_pos.2 (by linarith)) zero_lt_two
  have hcomp := isCompact_sphere (0 : EuclideanSpace ℝ (Fin N)) 1
  obtain ⟨T,_,hT,hcov⟩ := finite_cover_balls_of_compact hcomp hr
  refine ⟨T.ncard,?_⟩
  rintro m ⟨p,hunit,hpair⟩
  have hc (i : Fin m) : ∃ y ∈ T, dist (p i) y < r := by
    have hp : p i ∈ Metric.sphere 0 1 := by simp [Metric.mem_sphere,hunit i]
    simpa using hcov hp
  choose q hq hdist using hc
  have hsep (i j : Fin m) (hij : i ≠ j) : 2*r ≤ dist (p i) (p j) := by
    apply (sq_le_sq₀ (by positivity) dist_nonneg).mp
    rw [show 2*r = Real.sqrt (2*(1-s)) by dsimp [r]; ring,Real.sq_sqrt (by linarith),
      dist_eq_norm, norm_sub_sq_real,hunit i,hunit j]
    linarith only [hpair i j hij]
  have hqinj : Function.Injective q := by
    intro i j he
    by_contra hij
    have hdi := hdist i
    rw [he] at hdi
    linarith only [dist_triangle_right (p i) (p j) (q j), hdi, hdist j, hsep i j hij]
  letI : Fintype T := hT.fintype
  have hi : Function.Injective (fun i : Fin m => (⟨q i,hq i⟩ : T)) :=
    fun _ _ h => hqinj (congrArg Subtype.val h)
  have h := Fintype.card_le_of_injective _ hi
  rwa [Fintype.card_fin,Set.fintypeCard_eq_ncard] at h

theorem le_sphericalCodeMax {N : ℕ} {s : ℝ} (hs : s < 1) {m : ℕ}
    (p : Fin m → EuclideanSpace ℝ (Fin N))
    (hunit : ∀ i, ‖p i‖ = 1) (hpair : ∀ i j, i ≠ j → ⟪p i,p j⟫_ℝ ≤ s) :
    m ≤ sphericalCodeMax N s :=
  le_csSup (spherical_code_count_bounded hs) ⟨p,hunit,hpair⟩

private def klDifference (w : ℝ) : ℝ := (1+w)*log2 (1+w)-w*log2 w

private theorem klSineExponent_eq {S : ℝ} (hS : S ≠ 0) :
    klSineExponent S = klDifference ((1-S)/(2*S)) := by
  have he : (1+S)/(2*S) = 1+(1-S)/(2*S) := by field_simp <;> ring
  simp only [klSineExponent, klDifference, ← he]

private theorem klDifference_continuous : Continuous klDifference := by
  have h : Continuous (fun x : ℝ => x * log2 x) := by
    simp only [log2, ← mul_div_assoc]
    exact Real.continuous_mul_log.div_const _
  exact (h.comp (continuous_const.add continuous_id)).sub h

private theorem klDifference_strictMono : StrictMonoOn klDifference (Set.Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0) klDifference_continuous.continuousOn
  intro w hw
  rw [interior_Ioi] at hw
  have hw0 : 0 < w := hw
  have h1 : 0 < 1+w := by linarith
  have hD : HasDerivAt (fun z : ℝ => z * log2 z)
      ((Real.log w+1)/Real.log 2) w := by
    simpa only [log2,mul_div_assoc] using (Real.hasDerivAt_mul_log hw0.ne').div_const (Real.log 2)
  have hD1 : HasDerivAt (fun z : ℝ => z * log2 z)
      ((Real.log (1+w)+1)/Real.log 2) (1+w) := by
    simpa only [log2,mul_div_assoc] using (Real.hasDerivAt_mul_log h1.ne').div_const (Real.log 2)
  have hP : HasDerivAt (fun z : ℝ => (1+z)*log2 (1+z))
      ((Real.log (1+w)+1)/Real.log 2) w := by
    simpa only [Function.comp_def,zero_add,mul_one,id_eq] using
      hD1.comp w ((hasDerivAt_const w (1:ℝ)).add (hasDerivAt_id w))
  change 0 < deriv (fun z : ℝ => (1+z)*log2 (1+z)-z*log2 z) w
  rw [(hP.fun_sub hD).deriv]
  simp only [zero_add,mul_one,← sub_div]
  exact div_pos (by linarith [Real.log_lt_log hw0 (show w < 1+w by linarith)])
    (Real.log_pos one_lt_two)

private theorem klDifference_pos {w : ℝ} (hw : 0 < w) : 0 < klDifference w := by
  have hp : 0 < Real.log (1+w) := Real.log_pos (by linarith)
  have hd := Real.log_lt_log hw (show w < 1+w by linarith)
  unfold klDifference log2
  rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
  apply div_pos _ (Real.log_pos one_lt_two)
  have h := mul_pos hw (sub_pos.mpr hd)
  nlinarith only [h,hp]

theorem klExponent_zero : klExponent 0 = 0 := by
  simp [klExponent,klSineExponent,log2]

theorem klExponent_continuous : ContinuousOn klExponent (Set.Ico 0 1) := by
  let S := fun s : ℝ => √(1-s^2)
  have hS : Continuous S := Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))
  have hp (s : ℝ) (hs : s ∈ Set.Ico (0:ℝ) 1) : 0 < S s :=
    Real.sqrt_pos.2 (by nlinarith [hs.1,hs.2,mul_pos (sub_pos.2 hs.2) (show 0 < 1+s by linarith [hs.1])])
  have hQ : ContinuousOn (fun s => (1-S s)/(2*S s)) (Set.Ico 0 1) :=
    (continuous_const.sub hS).continuousOn.div (continuous_const.mul hS).continuousOn
      (fun s hs => (mul_pos zero_lt_two (hp s hs)).ne')
  apply (klDifference_continuous.comp_continuousOn hQ).congr
  intro s hs
  exact klSineExponent_eq (hp s hs).ne'

theorem klExponent_strictMono : StrictMonoOn klExponent (Set.Ioo 0 1) := by
  intro s hs t ht hst
  have hpS : 0 < 1-s^2 := by nlinarith [hs.1,hs.2,mul_pos (sub_pos.2 hs.2) (show 0 < 1+s by linarith [hs.1])]
  have hpT : 0 < 1-t^2 := by nlinarith [ht.1,ht.2,mul_pos (sub_pos.2 ht.2) (show 0 < 1+t by linarith [ht.1])]
  have hST : √(1-t^2) < √(1-s^2) :=
    Real.sqrt_lt_sqrt hpT.le (by nlinarith [sq_lt_sq' (show -t < s by linarith [hs.1,ht.1]) hst])
  have hS := Real.sqrt_pos.2 hpS
  have hT := Real.sqrt_pos.2 hpT
  have hS1 : √(1-s^2) < (1:ℝ) := calc
    _ < √(1:ℝ) := Real.sqrt_lt_sqrt hpS.le (by nlinarith [sq_pos_of_pos hs.1])
    _ = _ := Real.sqrt_one
  have hT1 := hST.trans hS1
  unfold klExponent
  rw [klSineExponent_eq hS.ne', klSineExponent_eq hT.ne']
  have hS2 : 0 < 2*√(1-s^2) := mul_pos zero_lt_two hS
  have hT2 : 0 < 2*√(1-t^2) := mul_pos zero_lt_two hT
  apply klDifference_strictMono (div_pos (sub_pos.2 hS1) hS2) (div_pos (sub_pos.2 hT1) hT2)
  apply (div_lt_div_iff₀ hS2 hT2).mpr
  change (1-√(1-s^2))*(2*√(1-t^2)) < (1-√(1-t^2))*(2*√(1-s^2))
  linear_combination 2*hST

theorem klExponent_pos {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) : 0 < klExponent s := by
  have hp : 0 < 1-s^2 := by nlinarith [hs.1,hs.2,mul_pos (sub_pos.2 hs.2) (show 0 < 1+s by linarith [hs.1])]
  have hS := Real.sqrt_pos.2 hp
  have hS1 : √(1-s^2) < (1:ℝ) := calc
    _ < √(1:ℝ) := Real.sqrt_lt_sqrt hp.le (by nlinarith [sq_pos_of_pos hs.1])
    _ = _ := Real.sqrt_one
  rw [klExponent,klSineExponent_eq hS.ne']
  exact klDifference_pos (div_pos (sub_pos.2 hS1) (by positivity))

/-- Fredman–Komlós rate scale. -/
def fkConstant (k : ℕ) : ℝ := (((k)! : ℕ) : ℝ)/(k:ℝ)^(k-1)

theorem spherical_root_unique {k : ℕ} (hk : 4 ≤ k) :
    ∃! ρ : ℝ, 0 < ρ ∧ ρ < fkConstant k ∧
      ρ = ((k-1 : ℕ) : ℝ) * klExponent (1-ρ/fkConstant k) := by
  let F := fkConstant k
  let d : ℝ := ((k-1 : ℕ) : ℝ)
  let Φ (r : ℝ) := r-d*klExponent (1-r/F)
  have hd : 0 < d := by dsimp [d]; exact_mod_cast (show 0 < k-1 by omega)
  have hF : 0 < F := by
    have hk0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
    exact div_pos (by exact_mod_cast Nat.factorial_pos k) (pow_pos hk0 _)
  have harg (r : ℝ) (hr : r ∈ Set.Ioo 0 F) : 1-r/F ∈ Set.Ioo (0:ℝ) 1 :=
    ⟨sub_pos.2 ((div_lt_one hF).mpr hr.2),by linarith [div_pos hr.1 hF]⟩
  have hmono : StrictMonoOn Φ (Set.Ioo 0 F) := by
    intro r hr s hs hrs
    have h := klExponent_strictMono (harg s hs) (harg r hr)
      (by linarith [div_lt_div_of_pos_right hrs hF])
    have h' := mul_lt_mul_of_pos_left h hd
    dsimp [Φ]
    linarith
  let l := min (F/4) (d*klExponent (1/2)/2)
  have hhalf : (1/2:ℝ) ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  have hl : 0 < l := lt_min (by positivity)
    (div_pos (mul_pos hd (klExponent_pos hhalf)) (by norm_num))
  have hlF : l < F := (min_le_left _ _).trans_lt (by linarith)
  have hlΦ : Φ l < 0 := by
    have ha : (1/2:ℝ) < 1-l/F := by
      have h' := div_le_div_of_nonneg_right (show l ≤ F/4 from min_le_left _ _) hF.le
      rw [div_right_comm F (4:ℝ) F, div_self hF.ne'] at h'
      linarith
    have h := mul_lt_mul_of_pos_left
      (klExponent_strictMono hhalf (harg l ⟨hl,hlF⟩) ha) hd
    dsimp [Φ]
    linarith [show l ≤ d*klExponent (1/2)/2 from min_le_right _ _,
      mul_pos hd (klExponent_pos hhalf)]
  have hFΦ : Φ F = F := by simp [Φ,hF.ne',klExponent_zero]
  have hcont : ContinuousOn Φ (Set.Icc l F) := by
    apply continuous_id.continuousOn.sub
    apply continuous_const.continuousOn.mul
    apply klExponent_continuous.comp ((continuous_const.sub (continuous_id.div_const F)).continuousOn)
    intro r hr
    change 1-r/F ∈ Set.Ico (0:ℝ) 1
    exact ⟨sub_nonneg.mpr ((div_le_one hF).mpr hr.2),by linarith [div_pos (hl.trans_le hr.1) hF]⟩
  obtain ⟨ρ,hρ,hzero⟩ := intermediate_value_Icc hlF.le hcont
    (show 0 ∈ Set.Icc (Φ l) (Φ F) from ⟨hlΦ.le,by simpa only [hFΦ] using hF.le⟩)
  have hρ' : ρ ∈ Set.Ioo 0 F :=
    ⟨hl.trans_le hρ.1, lt_of_le_of_ne hρ.2 (fun h => by
      have hz : Φ F = 0 := by simpa only [h] using hzero
      exact hF.ne' (hFΦ.symm.trans hz))⟩
  refine ⟨ρ, ⟨hρ'.1,hρ'.2,sub_eq_zero.mp hzero⟩,fun r hr => ?_⟩
  have hr' : r ∈ Set.Ioo 0 F := ⟨hr.1,hr.2.1⟩
  have hz : Φ r = 0 := sub_eq_zero.mpr hr.2.2
  exact hmono.injOn hr' hρ' (hz.trans hzero.symm)

run_cmd do
  for result in #[``kabatiansky_levenshtein_cosine, ``klExponent_zero,
      ``klExponent_continuous, ``klExponent_strictMono, ``klExponent_pos,
      ``spherical_code_count_bounded, ``le_sphericalCodeMax,
      ``spherical_root_unique] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
