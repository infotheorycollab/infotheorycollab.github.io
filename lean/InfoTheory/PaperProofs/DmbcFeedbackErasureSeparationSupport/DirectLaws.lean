import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.DirectDescription
import InfoTheory.PaperProofs.DmbcFeedbackErasureSeparationSupport.CardLog

/-! Conditional description and reconstructed-noise laws. At null conditioning
values the choice of fallback distribution has no effect on any score. -/
open InfoTheory.Bridge Finset
namespace InfoTheory.PaperProofs.Dmbc.Direct
noncomputable section
open scoped Classical

variable {Z X U Y I : Type} [Fintype Z] [Fintype X] [Fintype U] [Fintype Y]

def normalize [Nonempty X] (q : X → ℝ) (hq : 0 ≤ q) : ProbDist X :=
  if h : 0 < ∑ i, q i then
    ⟨fun i => q i / ∑ j, q j, fun i => div_nonneg (hq i) h.le, by
      rw [← sum_div, div_self h.ne']⟩
  else .uniform

lemma normalize_pos [Nonempty X] {q : X → ℝ} (hq : 0 ≤ q) {x : X} (h : 0 < q x) :
    0 < (normalize q hq).pmf x := by
  have ht := h.trans_le (single_le_sum (f := q) (fun i _ => hq i) (mem_univ x))
  simp [normalize, ht, div_pos h ht]

lemma row_loss [Nonempty Y] (f : X → Y) (q : X → ℝ) (_hq : 0 ≤ q)
    (h : 0 ≤ pushRow f q) :
    rowEnt (pushRow f q) = ∑ x, q x * (-log2 ((normalize _ h).pmf (f x))) := by
  let w := pushRow f q
  rw [rowEnt_eq_log _ h]
  trans ∑ y, w y * (-log2 ((normalize _ h).pmf y))
  · apply sum_congr rfl
    intro y _
    rcases (h y).eq_or_lt with hz|hy
    · simp [w, ← hz]
    · have ht := hy.trans_le (single_le_sum (f := w) (fun i _ => h i) (mem_univ y))
      simp [normalize, show 0 < ∑ i, pushRow f q i from ht, w]
  · unfold w
    simp only [pushRow, sum_mul]
    rw [sum_comm]
    simp [ite_mul]

variable (μ : ProbDist (Z × X)) (K : Z → X → U → ℝ) (hK : Valid K)

def kernel (zx : Z × X) : ProbDist U := ⟨K zx.1 zx.2, (hK _ _).1, (hK _ _).2⟩

def mass (z : Z) (u : U) := ∑ x, μ.pmf (z,x) * K z x u

include hK in
lemma mass_nn (z : Z) : 0 ≤ mass μ K z :=
  fun u => sum_nonneg fun _ _ => mul_nonneg (μ.nonneg _) ((hK _ _).1 u)

include hK in
lemma mass_sum (z : Z) : ∑ u, mass μ K z u = μ.fst.pmf z := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  rw [← mul_sum, (hK z x).2, mul_one]

def proposal [Nonempty U] (z : Z) := normalize _ (mass_nn μ K hK z)

lemma proposal_pos [Nonempty U] (zx : Z × X) (u : U)
    (hp : 0 < (pair μ (kernel K hK)).pmf (zx,u)) : 0 < (proposal μ K hK zx.1).pmf u := by
  apply normalize_pos
  exact hp.trans_le (single_le_sum (f := fun x => μ.pmf (zx.1,x) * K zx.1 x u)
    (fun i _ => mul_nonneg (μ.nonneg _) ((hK _ _).1 _)) (mem_univ zx.2))

variable {Yp : I → Type} [∀ i, Fintype (Yp i)] (f : ∀ i, X → Yp i)

lemma rate_identity [Nonempty U] :
    avg (pair μ (kernel K hK)) (density (kernel K hK) Prod.fst (proposal μ K hK)) =
      (gains μ f K).1 := by
  rw [gains_log μ f K hK, avg, Fintype.sum_prod_type]
  apply sum_congr rfl
  rintro ⟨z,x⟩ _
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  have hh : μ.pmf (z,x) ≤ μ.fst.pmf z :=
    single_le_sum (f := fun i => μ.pmf (z,i)) (fun i _ => μ.nonneg _) (mem_univ x)
  rcases (μ.nonneg (z,x)).eq_or_lt with hz|hz
  · simp [pair, ← hz]
  · simp [pair, density, proposal, normalize, mass_sum μ K hK, hz.trans_le hh, kernel,
      mul_assoc, show mass μ K z u = ∑ y, μ.pmf (z,y) * K z y u from rfl]


include hK in
lemma weight_nn (z : Z) (u : U) : 0 ≤ fun x => μ.pmf (z,x) * K z x u :=
  fun _ => mul_nonneg (μ.nonneg _) ((hK _ _).1 _)

include hK in
lemma pushed_nn (z : Z) (u : U) (i : I) :
    0 ≤ pushRow (f i) (fun x => μ.pmf (z,x) * K z x u) := by
  intro y
  apply sum_nonneg
  intro x _
  split
  · exact weight_nn μ K hK z u x
  · exact le_rfl

variable [∀ i, Nonempty (Yp i)]

def posterior (i : I) (z : Z) (u : U) := normalize _ (pushed_nn μ K hK f z u i)

lemma posterior_pos (i : I) (zx : Z × X) (u : U)
    (hp : 0 < (pair μ (kernel K hK)).pmf (zx,u)) :
    0 < (posterior μ K hK f i zx.1 u).pmf (f i zx.2) := by
  apply normalize_pos
  let q (x : X) := if f i x = f i zx.2 then μ.pmf (zx.1,x) * K zx.1 x u else 0
  have h : 0 < q zx.2 := by simpa [q, pair, kernel] using hp
  apply h.trans_le
  apply single_le_sum (f := q) _ (mem_univ _)
  intro x _
  unfold q
  split
  · exact weight_nn μ K hK _ _ _
  · exact le_rfl

def loss (i : I) (a : (Z × X) × U) :=
  -log2 ((posterior μ K hK f i a.1.1 a.2).pmf (f i a.1.2))

lemma loss_identity (i : I) : avg (pair μ (kernel K hK)) (loss μ K hK f i) =
    (residual μ f K).2 i := by
  simp only [avg, Fintype.sum_prod_type, residual, Prod.snd_sum, entVec, Finset.sum_apply]
  apply sum_congr rfl
  intro z _
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  exact (row_loss (f i) _ (weight_nn μ K hK z u) (pushed_nn μ K hK f z u i)).symm

end
end InfoTheory.PaperProofs.Dmbc.Direct
