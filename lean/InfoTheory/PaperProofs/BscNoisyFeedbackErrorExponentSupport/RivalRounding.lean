import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.CutProbability
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.PrefixSelection
import InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponentSupport.RivalProbability

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open scoped InnerProductSpace ENNReal
open Submodule MeasureTheory Metric Set
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
variable {I : Type} [Fintype I]

def cutLoss (x y : I → E) (i : I) (z : E) :=
  arccos ⟪x i,y i⟫_ℝ / π - cutValue (x i) (y i) z

theorem cut_selectable (x y : I → E) (hx : ∀ i, ‖x i‖ = 1) (hy : ∀ i, ‖y i‖ = 1)
    (hxy : ∀ i, -1 < ⟪x i,y i⟫_ℝ ∧ ⟪x i,y i⟫_ℝ < 1) : Selectable (cutLoss x y) := by
  constructor
  · intro i z
    have ha := div_nonneg (arccos_nonneg ⟪x i,y i⟫_ℝ) pi_pos.le
    have hb : arccos ⟪x i,y i⟫_ℝ / π ≤ 1 := (div_le_iff₀ pi_pos).mpr (by
      rw [one_mul]; exact arccos_le_pi _)
    rw [cutLoss,cutValue_eq,abs_le]
    split <;> constructor <;> linarith
  · intro w _
    let B := ball (0:E) 1
    let A := fun i => arccos ⟪x i,y i⟫_ℝ / π
    let f := fun i z => w i*cutLoss x y i z
    have hc (i) : IntegrableOn (fun _ : E => A i) B := integrableOn_const measure_ball_lt_top.ne
    have hf (i) : IntegrableOn (f i) B :=
      ((hc i).sub (cut_integrable (x i) (y i))).const_mul (w i)
    have hz (i) : ∫ z in B, f i z = 0 := by
      change (∫ z in B, w i * (A i - cutValue (x i) (y i) z)) = 0
      rw [integral_const_mul,integral_sub (hc i) (cut_integrable _ _),setIntegral_const]
      change w i * (volume.real B * A i - cutVolume (x i) (y i)) = 0
      rw [cut_probability (hx i) (hy i) (hxy i).1 (hxy i).2]
      simp [B,A]
    let G := fun z => ∑ i, f i z
    have hg : IntegrableOn G B := integrable_finsetSum _ (fun i _ => hf i)
    have he : ∫ z in B, G z = 0 := by
      unfold G
      rw [integral_finsetSum _ (fun i _ => hf i)]
      simp [hz]
    by_contra! hn
    have hp (z) : 0 < G z := hn z
    have hs : Function.support G = Set.univ := by
      ext z
      simp [Function.mem_support,(hp z).ne']
    have hu : 0 < ∫ z in B, G z := by
      apply (integral_pos_iff_support_of_nonneg (fun z => (hp z).le) hg).mpr
      rw [hs,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter]
      exact measure_ball_pos volume _ zero_lt_one
    exact hu.ne' he

end
open Lean Elab Command in
run_cmd do
  for result in #[``cut_selectable] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open scoped InnerProductSpace
variable {M : ℕ}

def rivalPoint (i : Fin M) (w : RivalVector M) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (rivalEmbedding i w)

theorem rivalPoint_inner (i j : Fin M) (w v : RivalVector M) :
    ⟪rivalPoint i w,rivalPoint j v⟫_ℝ =
      rivalOverlap (rivalEmbedding i w) (rivalEmbedding j v) := by
  rw [rivalPoint,rivalPoint,EuclideanSpace.inner_toLp_toLp]
  simp [dotProduct,rivalOverlap,mul_comm]

theorem rivalPoint_unit {i : Fin M} {w : RivalVector M} (hw : ValidRival i w) :
    ‖rivalPoint i w‖ = 1 := by
  have he := rivalPoint_inner i i w w
  rw [real_inner_self_eq_norm_sq] at he
  have hh : ‖rivalPoint i w‖^2 = 1 := by
    simpa only [rivalEnergy,rivalOverlap,sq] using he.trans (by
      simpa only [rivalEnergy,rivalOverlap,sq] using embedding_unit hw)
  nlinarith [norm_nonneg (rivalPoint i w)]

theorem rival_weight_range {i : Fin M} {w : RivalVector M} (hw : ValidRival i w) :
    0 ≤ ownWeight w * sqrt (2/5) ∧ ownWeight w * sqrt (2/5) ≤ 3/4 := by
  have h₀ : 0 ≤ rivalEnergy w := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h₁ : 0 ≤ ownWeight w := sqrt_nonneg _
  have h₂ : ownWeight w ≤ 1 := by nlinarith [(own_weight hw).1]
  have h₃ : sqrt (2/5) ≤ 3/4 := by nlinarith [sq_sqrt (show (0:ℝ) ≤ 2/5 by norm_num)]
  exact ⟨by positivity,(mul_le_mul h₂ h₃ (sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)⟩

theorem rivalPoint_range {i j : Fin M} {w v : RivalVector M} (hij : i ≠ j)
    (hw : ValidRival i w) (hv : ValidRival j v) :
    -1 < ⟪rivalPoint i w,rivalPoint j v⟫_ℝ ∧ ⟪rivalPoint i w,rivalPoint j v⟫_ℝ < 1 := by
  have hh : 0 ≤ rivalOverlap w v :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hw.range k).1 (hv.range k).1
  have hh' : rivalOverlap w v ≤ 5/4 := by
    have h := interference_bound hw hv
    unfold rivalInterference at h
    linarith [hw.energy,hv.energy,sq_nonneg (w j),sq_nonneg (v i)]
  obtain ⟨ha,hb⟩ := rival_weight_range hw
  obtain ⟨hc,hd⟩ := rival_weight_range hv
  rw [rivalPoint_inner,embedding_inner hij]
  constructor
  · linarith only [hh,mul_le_mul hb (hv.range i).2 (hv.range i).1 (by norm_num),
      mul_le_mul hd (hw.range j).2 (hw.range j).1 (by norm_num)]
  · linarith only [hh',mul_nonneg ha (hv.range i).1,mul_nonneg hc (hw.range j).1]

end
open Lean Elab Command in
run_cmd do
  for result in #[``rivalPoint_inner,``rivalPoint_unit,``rivalPoint_range,``rival_weight_range] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent

namespace InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
open Real
noncomputable section

open scoped InnerProductSpace
variable {M K l : ℕ} {τ : ℝ}

abbrev RivalIndex (M K : ℕ) (τ : ℝ) := Fin M × RivalState M K τ
abbrev RivalTest (M K : ℕ) (τ : ℝ) :=
  {a : RivalIndex M K τ × RivalIndex M K τ // a.1.1 ≠ a.2.1}

def statePoint (a : RivalIndex M K τ) := rivalPoint a.1 (rivalOutput a.1 a.2)

def suffixAngle (i j : Fin M) (s t : RivalState M K τ) :=
  arccos ⟪statePoint (i,s),statePoint (j,t)⟫_ℝ / π

def roundSuffix (u : Fin l → EuclideanSpace ℝ (Fin M)) (i : Fin M) (s : RivalState M K τ) :
    Word l := fun k => roundBit (statePoint (i,s)) (u k)

theorem rounded_distance (u : Fin l → EuclideanSpace ℝ (Fin M))
    (i j : Fin M) (s t : RivalState M K τ) :
    (wordDistance (roundSuffix u i s) (roundSuffix u j t):ℝ) =
      ∑ k, cutValue (statePoint (i,s)) (statePoint (j,t)) (u k) := by
  rw [wordDistance,Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cutValue_eq,roundSuffix,roundSuffix]
  split <;> norm_num

theorem rival_rounding (ht : RivalGrid K τ) (l : ℕ) {a L : ℝ} (ha : 0 < a)
    (hc : (Fintype.card (RivalTest M K τ):ℝ) ≤ exp L) :
    ∃ c : Fin M → RivalState M K τ → Word l, ∀ i j, i ≠ j → ∀ s t,
      l*suffixAngle i j s t - (L/a+l*a/2) ≤ (wordDistance (c i s) (c j t):ℝ) := by
  let X := fun v : RivalTest M K τ => statePoint v.val.1
  let Y := fun v : RivalTest M K τ => statePoint v.val.2
  have hx : ∀ i, ‖X i‖ = 1 := fun _ => rivalPoint_unit (rivalOutput_valid ht _ _)
  have hy : ∀ i, ‖Y i‖ = 1 := fun _ => rivalPoint_unit (rivalOutput_valid ht _ _)
  have hxy : ∀ i, -1 < ⟪X i,Y i⟫_ℝ ∧ ⟪X i,Y i⟫_ℝ < 1 := fun i =>
    rivalPoint_range i.property (rivalOutput_valid ht _ _) (rivalOutput_valid ht _ _)
  obtain ⟨u,hu⟩ := select_uniform (cut_selectable X Y hx hy hxy) l ha hc
  refine ⟨roundSuffix u,fun i j hij s t => ?_⟩
  let v : RivalTest M K τ := ⟨((i,s),(j,t)),hij⟩
  have h := hu v
  change ∑ k, (suffixAngle i j s t - cutValue (statePoint (i,s)) (statePoint (j,t)) (u k)) ≤ _ at h
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  rw [rounded_distance]
  linarith

theorem suffix_gain (ht : RivalGrid K τ) {i j : Fin M} (hij : i ≠ j)
    (s t : RivalState M K τ) :
    1-2*τ ≤ angularFactor*(suffixAngle i j s t-1/2) +
      (rivalCost τ j (rivalOutput i s)+rivalCost τ i (rivalOutput j t))/2 := by
  simp only [suffixAngle,statePoint,rivalPoint_inner]
  exact rival_cost_gain hij (rivalOutput_valid ht _ _) (rivalOutput_valid ht _ _) ht.pos.le

end
open Lean Elab Command in
run_cmd do
  for result in #[``rounded_distance,``rival_rounding,``suffix_gain] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.BscNoisyFeedbackErrorExponent
