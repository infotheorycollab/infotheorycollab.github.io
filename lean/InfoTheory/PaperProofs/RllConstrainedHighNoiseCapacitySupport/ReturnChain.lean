import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ReturnCorrector

/-! Corrected signs and the two-step prediction estimate. No
irreducibility or conditioning on a null context is required. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset
noncomputable section

structure ReturnChain (X : Type) [Fintype X] where
  P : X → ProbDist X
  A : X
  B : X
  C : X
  q : ℝ
  hq : 0 ≤ q
  hu : q ≤ 1
  sign : X → ℝ
  bound : ∀ x, |sign x| ≤ 1
  pos : sign A = 1
  neg : sign B = -1
  moveA : ∀ f, av (P A) f = (1-q)*f B+q*f C
  moveB : ∀ f, av (P B) f = f A

variable {X : Type} [Fintype X] (M : ReturnChain X)

lemma ReturnChain.distinct : M.A ≠ M.B := by
  intro h
  have hp := M.pos
  rw [h,M.neg] at hp
  norm_num at hp

open scoped Classical in
def ReturnChain.iA (x : X) : ℝ := if x = M.A then 1 else 0

open scoped Classical in
def ReturnChain.bad (x : X) : ℝ := if x = M.A ∨ x = M.B then 0 else 1

def ReturnChain.next (g : X → ℝ) (x : X) := av (M.P x) g

lemma av_abs_bound {p : ProbDist X} {f g : X → ℝ} (h : ∀ x, |f x| ≤ g x) :
    |av p f| ≤ av p g := by
  unfold av
  apply le_trans (abs_sum_le_sum_abs _ _)
  refine sum_le_sum fun x _ => ?_
  rw [abs_mul,abs_of_nonneg (p.nonneg _)]
  exact mul_le_mul_of_nonneg_left (h x) (p.nonneg _)

lemma ReturnChain.bound_bad (x : X) : 0 ≤ M.bad x ∧ M.bad x ≤ 1 := by
  unfold bad
  split <;> norm_num

structure Correction (f : X → ℝ) (l : ℝ) : Prop where
  unit : ∀ x, |f x| ≤ 1
  one : f M.A = 1
  neg : f M.B = -1
  scale : 0 ≤ l ∧ l ≤ 2*M.q
  step : ∀ x, M.next f x = -f x+l*M.iA x

lemma ReturnChain.correct :
    ∃ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 ∧ ∃ f, Correction M f (2*M.q*u) := by
  classical
  obtain ⟨f,ha,hf,he⟩ := return_corrector M.P M.A
  have hb : f M.B = -1 := by
    have h := he M.B M.distinct.symm
    rw [M.moveB,ha] at h
    linarith
  let u := (1+f M.C)/2
  have hu : u ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨h1,h2⟩ := abs_le.mp (hf M.C)
    unfold u
    constructor <;> linarith
  refine ⟨u,hu,f,hf,ha,hb,⟨mul_nonneg (by linarith [M.hq]) hu.1,
    mul_le_of_le_one_right (by linarith [M.hq]) hu.2⟩,?_⟩
  intro x
  unfold next iA
  split
  · next hx => rw [hx,M.moveA,ha,hb]; unfold u; ring
  next hx => rw [he x hx]; ring

lemma ReturnChain.two_step {f : X → ℝ} {l : ℝ} (h : Correction M f l) (x : X) :
    |M.next (M.next f) x-(1-l)*f x| ≤ 2*M.q*(M.bad x+M.q*M.iA x) := by
  classical
  have he : M.next (M.next f) x-(1-l)*f x =
      l * (f x - M.iA x + M.next M.iA x) := by
    have h1 : M.next (M.next f) x = l*M.next M.iA x - M.next f x := by
      change av (M.P x) (M.next f) = _
      change _ = l*av (M.P x) M.iA-av (M.P x) f
      rw [← av_scale,← av_sub]
      apply congrArg (av (M.P x))
      funext y
      rw [h.step]
      ring
    rw [h1,h.step]
    ring
  rw [he,abs_mul,abs_of_nonneg h.scale.1]
  apply mul_le_mul h.scale.2 _ (abs_nonneg _) (by linarith [M.hq])
  by_cases hx : x = M.A
  · rw [hx,h.one,show M.next M.iA M.A = _ from M.moveA M.iA]
    simp [iA,bad,M.distinct.symm]
    split <;> simp [abs_of_nonneg M.hq,M.hq]
  by_cases hy : x = M.B
  · rw [hy,h.neg,show M.next M.iA M.B = _ from M.moveB M.iA]
    norm_num [iA,bad,M.distinct.symm]
  have hz : M.iA x = 0 := by simp [iA,hx]
  have hp : M.bad x = 1 := by simp [bad,hx,hy]
  have hr : M.next f x = -f x := by rw [h.step,hz]; ring
  rw [hz,hp,mul_zero,add_zero,sub_zero,← neg_neg (f x),← hr,neg_add_eq_sub]
  change |av (M.P x) M.iA-av (M.P x) f| ≤ 1
  rw [← av_sub,← av_const (M.P x) 1]
  apply av_abs_bound
  intro y
  by_cases hy' : y = M.A
  · simp [hy',iA,h.one]
  simp [iA,hy',h.unit]

end
run_cmd do
  for result in #[``ReturnChain.distinct, ``av_abs_bound, ``ReturnChain.bound_bad, ``ReturnChain.correct,
      ``ReturnChain.two_step] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
