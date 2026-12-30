import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.Middle
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.QuadraticScore
import InfoTheory.PaperProofs.DeletionSubstitutionLossSupport.BoxCovariance
namespace InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
open Real InfoTheory MeasureTheory Filter Topology
variable {b m k : ℕ} {δ s H h ρ : ℝ}
noncomputable section

def signs (z : Word k) (i d : ℕ) :=
  sign (Translation.bit z i) * sign (Translation.bit z (i+d+1))

theorem signs_abs (z : Word k) (i d : ℕ) : |signs z i d| = 1 := by
  unfold signs
  cases Translation.bit z i <;> cases Translation.bit z (i+d+1) <;> simp [sign]

def tileSigns (z : Word k) (H h : ℝ) (t : ℝ × ℝ) :=
  signs z ⌊t.1*H⌋₊ ⌊t.2*h⌋₊

theorem signs_on (z : Word k) (hH : 0 < H) (hh : 0 < h) (i d : ℕ) {t : ℝ × ℝ}
    (ht : t ∈ box H h i d) : tileSigns z H h t = signs z i d := by
  rw [tileSigns,((tile_iff hH).mp ht.1).2,((tile_iff hh).mp ht.2).2]

theorem signs_step (z : Word k) (hH : 0 < H) (hh : 0 < h) (g : Fin k → Fin k → ℝ) :
    (fun t => step k H h g t * tileSigns z H h t) =
      step k H h (fun i d => g i d * signs z i.val d.val) := by
  ext t
  simp only [step,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases ht : t ∈ box H h i.val d.val
  · simp [ht,signs_on z hH hh _ _ ht]
  simp [ht]

theorem signs_lag (z : Word k) (i : Fin k) (g : ℝ → ℝ) :
    (∑ j : Fin k, (if i.val < j.val then g ((j.val:ℝ)-i.val) else 0) *
      sign (z i) * sign (z j)) =
    ∑ d : Fin k, (if i.val+d.val+1 < k then g ((d.val:ℝ)+1) else 0) * signs z i.val d.val := by
  refine Eq.trans ?_ ((lag_sum i (fun r =>
    g r * sign (z i) * sign (Translation.bit z (i.val+⌊r⌋₊)))).trans ?_)
  · apply Finset.sum_congr rfl
    intro j _
    split
    next hij =>
      rw [← Nat.cast_sub hij.le,Nat.floor_natCast,Nat.add_sub_of_le hij.le,
        Translation.bit,dif_pos j.isLt]
    simp
  · apply Finset.sum_congr rfl
    intro d _
    split
    next =>
      rw [← Nat.cast_succ,Nat.floor_natCast,signs,show Translation.bit z i.val = z i by simp [Translation.bit]]
      simp [Nat.add_assoc,mul_assoc]
    simp

theorem raw_lag (z : Word k) (u : Bins b m) :
    meanStat (boxTest δ s) H h ρ z u =
      ρ^4 * ∑ i : Fin k, ∑ d : Fin k, (if i.val+d.val+1 < k then
        boxTest δ s u (((i.val:ℝ)+1)/H,((d.val:ℝ)+1)/h) else 0) * signs z i.val d.val := by
  change ρ^2 * statistic (pairForm k (boxTest δ s u) H h ρ) (fair _) z = _
  rw [centered_fair,pair_quad,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold forward
  rw [signs_lag z i (fun r => ρ^2 * boxTest δ s u (((i.val:ℝ)+1)/H,r/h))]
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  split <;> ring

theorem box_squared (hd : 0 < δ) (hs : 0 < s) (u : Bins b m) (t) :
    √(δ*s)*(boxTest δ s u t)^2 = boxTest δ s u t := by
  have hp : 0 < √(δ*s) := by positivity
  by_cases ht : t ∈ boxSet δ s u
  · simp only [boxTest,Set.indicator_of_mem ht]
    field_simp
  simp [boxTest,ht]

def scaledGrid (k : ℕ) (H h ρ δ s : ℝ) (u : Bins b m) (t : ℝ × ℝ) :=
  (ρ^4*H*h*√(δ*s)) * grid k H h (boxTest δ s u) t

theorem raw_integral (z : Word k) (hd : 0 < δ) (hs : 0 < s)
    (hH : 0 < H) (hh : 0 < h) (u : Bins b m) :
    Integrable (fun t => scaledGrid k H h ρ δ s u t * tileSigns z H h t) ∧
    (∫ t, scaledGrid k H h ρ δ s u t * tileSigns z H h t) =
      meanStat (boxTest δ s) H h ρ z u := by
  let g (i d : Fin k) := if i.val+d.val+1 < k then
    boxTest δ s u (((i.val:ℝ)+1)/H,((d.val:ℝ)+1)/h)^2 else 0
  let f (i d : Fin k) := g i d * signs z i.val d.val
  have he : (fun t => scaledGrid k H h ρ δ s u t * tileSigns z H h t) =
      (fun t => (ρ^4*H*h*√(δ*s))*step k H h f t) := by
    ext t
    rw [scaledGrid,mul_assoc]
    exact congrArg ((ρ^4*H*h*√(δ*s))*·) (congrFun (signs_step z hH hh g) t)
  rw [he]
  refine ⟨(step_integral hH hh f).1.const_mul _,?_⟩
  rw [integral_const_mul,(step_integral hH hh f).2,← mul_assoc,
    show ρ^4*H*h*√(δ*s)*(1/H*(1/h)) = ρ^4*√(δ*s) by field_simp,
    raw_lag,mul_assoc]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_
  dsimp only [f,g]
  split <;> simp [← mul_assoc,box_squared hd hs]

end

run_cmd do
  for result in #[``signs_abs, ``signs_on, ``signs_step, ``signs_lag, ``raw_lag, ``box_squared, ``raw_integral] do
    let axs ← Lean.collectAxioms result
    let extra := axs.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DeletionSubstitutionLoss.Quadratic
