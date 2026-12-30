import InfoTheory.Bridge.Coding

/-! A direct sum-of-squares certificate for the spectral estimate in Theorem 4(c).
No diagonalization is needed. Distinct modes are orthogonal, while within a mode
the three pairwise correlations are R, C and C. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor

variable {Ω ι : Type*} [Fintype Ω] [Fintype ι]
def dot (P : ProbDist Ω) (f g : Ω → ℝ) := ∑ w, P.pmf w * (f w * g w)

theorem dot_comm (P : ProbDist Ω) (f g : Ω → ℝ) : dot P f g = dot P g f := by
  simp only [dot, mul_comm (f _) (g _)]

theorem dot_nonneg (P : ProbDist Ω) (f : Ω → ℝ) : 0 ≤ dot P f f := by
  exact Finset.sum_nonneg fun w _ => mul_nonneg (P.nonneg w) (mul_self_nonneg _)

theorem dot_sum (P : ProbDist Ω) (f : Ω → ℝ) (v : ι → Ω → ℝ) :
    dot P f (fun w => ∑ i, v i w) = ∑ i, dot P f (v i) := by
  simp only [dot, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem dot_combine (P : ProbDist Ω) (f a b x : Ω → ℝ) (A B k : ℝ) :
    dot P f (fun w => A * a w + B * b w - k * x w) =
      A * dot P f a + B * dot P f b - k * dot P f x := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

private lemma residual (P : ProbDist Ω) (f g : Ω → ℝ) (t : ℝ) :
    0 ≤ t^2 * dot P f f - 2*t*dot P f g + dot P g g := by
  refine (dot_nonneg P (fun w => t*f w - g w)).trans_eq ?_
  simp only [dot, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun w _ => by ring

private theorem certificate {d R C A B X : ℝ}
    (h : d ≤ R ∧ d ≤ C^2-R ∨ A = 0 ∧ B = 0) :
    let t := 1-d
    let k := C*(A+B)/2
    (A^2+B^2+2*R*A*B+k^2-2*C*k*(A+B)) - 2*t*(A*A+B*B-k*X)
      ≤ t^2*X^2 - t*(A^2+B^2) := by
  dsimp only
  rcases h with ⟨h₁,h₂⟩ | ⟨rfl,rfl⟩
  · linarith only [sq_nonneg ((1-d)*X-C*(A+B)/2),
      mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg (A-B)),
      mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg (A+B))]
  · simpa using mul_nonneg (sq_nonneg (1-d)) (sq_nonneg X)

def orthogonal [DecidableEq ι] (P : ProbDist Ω) (a b : ι → Ω → ℝ) (R : ι → ℝ) : Prop :=
  ∀ i j, dot P (a i) (b j) = if i = j then R i else 0

private lemma swap [DecidableEq ι] {P : ProbDist Ω} {a b : ι → Ω → ℝ} {R : ι → ℝ}
    (h : orthogonal P a b R) : orthogonal P b a R := by
  intro i j
  rw [dot_comm, h j i]
  by_cases e : i = j
  · subst j; simp
  simp [e,Ne.symm e]

set_option maxHeartbeats 800000 in
theorem spectral [DecidableEq ι] (P : ProbDist Ω) (a b x : ι → Ω → ℝ) (R C : ι → ℝ)
    (ha : orthogonal P a a (fun _ => 1)) (hb : orthogonal P b b (fun _ => 1))
    (hx : orthogonal P x x (fun _ => 1)) (hab : orthogonal P a b R)
    (hax : orthogonal P a x C) (hbx : orthogonal P b x C)
    (f : Ω → ℝ) {d : ℝ} (h₀ : 0 ≤ d) (hd : d < 1)
    (h : ∀ i, d ≤ R i ∧ d ≤ (C i)^2-R i ∨ dot P f (a i) = 0 ∧ dot P f (b i) = 0) :
    d * dot P f f ≤ dot P f f + (∑ i, dot P f (x i)^2) -
      (∑ i, dot P f (a i)^2) - (∑ i, dot P f (b i)^2) := by
  let A i := dot P f (a i)
  let B i := dot P f (b i)
  let X i := dot P f (x i)
  let k i := C i * (A i + B i) / 2
  let v (i : ι) (w : Ω) := A i * a i w + B i * b i w - k i * x i w
  let g (w : Ω) := ∑ i, v i w
  let L i := A i ^ 2 + B i ^ 2 + 2*R i*A i*B i + k i^2 - 2*C i*k i*(A i+B i)
  have hv (i j : ι) : dot P (v i) (v j) = if i = j then L i else 0 := by
    unfold v
    rw [dot_combine, dot_comm _ _ (a j), dot_comm _ _ (b j), dot_comm _ _ (x j),
      dot_combine, dot_combine, dot_combine, ha, hb, hx, hab, hax, hbx, swap hab, swap hax, swap hbx]
    by_cases e : i = j
    · subst j
      simp only [L, if_true]
      ring
    simp [e,Ne.symm e]
  have hg : dot P g g = ∑ i, L i := by
    rw [show g = fun w => ∑ i, v i w from rfl, dot_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dot_comm, dot_sum]
    simp [hv]
  have hh := residual P f g (1-d)
  rw [hg, show g = fun w => ∑ i, v i w from rfl, dot_sum] at hh
  have he : (∑ i, L i) - 2*(1-d)*(∑ i, dot P f (v i)) ≤
      (1-d)^2*(∑ i, X i^2) - (1-d)*((∑ i, A i^2)+(∑ i, B i^2)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    unfold v
    rw [dot_combine]
    exact certificate (X := X i) (h i)
  apply le_of_mul_le_mul_left _ (show 0 < 1-d by linarith)
  dsimp only [A,B,X] at he
  linarith only [hh,he, mul_nonneg (mul_nonneg h₀ (sub_nonneg.mpr hd.le)) (show 0 ≤ ∑ i, dot P f (x i)^2 from Finset.sum_nonneg fun i _ => sq_nonneg _)]

run_cmd do
  for result in [``dot_sum, ``dot_combine, ``spectral] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance.Tensor
