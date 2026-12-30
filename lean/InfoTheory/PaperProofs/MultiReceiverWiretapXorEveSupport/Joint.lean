import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Segments
import InfoTheory.PaperProofs.MultiReceiverWiretapXorEveSupport.Reduction

/-! A restricted oracle accepting joint channels can be used on the perturbed
marginals by taking their independent product conditional on the input. -/
noncomputable section
namespace InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Reduction
open Finset Segments Continuity
variable {X Z A B : Type} [Fintype X] [Fintype Z] [Fintype A] [Fintype B]
  {K : ℕ} {D : Fin K → Type} [∀ j, Fintype (D j)]

def project (W : DMC X A) (f : A → B) : DMC X B where
  trans x := ((rows W x).map f).pmf
  nonneg x := ((rows W x).map f).nonneg
  sum_one x := ((rows W x).map f).sum_one

variable (W : ∀ j, DMC X (D j)) (E : DMC X Z)

def product : DMC X ((∀ i, D i) × Z) where
  trans x y := (bundled W).trans x y.1 * E.trans x y.2
  nonneg x y := mul_nonneg ((bundled W).nonneg _ _) (E.nonneg _ _)
  sum_one x := by
    rw [Fintype.sum_prod_type]
    simp [← mul_sum,E.sum_one,(bundled W).sum_one]

theorem product_pos (hw : ∀ i, PositiveRows (W i)) (he : PositiveRows E) :
    PositiveRows (product W E) :=
  fun x y => mul_pos (prod_pos (s := univ) fun i _ => hw i x (y.1 i)) (he x y.2)

theorem product_rat (hw : ∀ i, RationalRows (W i)) (he : RationalRows E) :
    RationalRows (product W E) := by
  rintro x ⟨y,z⟩
  choose q hq using fun i => hw i x (y i)
  obtain ⟨r,hr⟩ := he x z
  exact ⟨(∏ i, q i)*r, by simp [product,bundled,hq,hr]⟩

private theorem ext {U V : DMC X A} (h : ∀ x a, U.trans x a = V.trans x a) : U = V := by
  cases U
  cases V
  congr
  exact funext fun x => funext (h x)

theorem eve_product : project (product W E) Prod.snd = E := by
  classical
  apply ext
  intro x z
  simp [project,rows,ProbDist.map,Fintype.sum_prod_type,product,← sum_mul,(bundled W).sum_one]

theorem receiver_product (i : Fin K) : project (product W E) (fun y => y.1 i) = W i := by
  classical
  apply ext
  intro x a
  have hm := subblock_marginal (ProbDist.uniform (α := Unit))
    (fun j => lift (W j) (fun _ : Unit => x))
    (lift (bundled W) (fun _ : Unit => x)) (fun _ _ => rfl) i
  have g := congrArg (fun Q => Q.pmf a) hm
  simp [ProbDist.map,ProbDist.snd,ProbDist.uniform,DMC.joint,lift] at g
  simp only [project,rows,ProbDist.map,Fintype.sum_prod_type,product]
  rw [← g]
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : y i = a <;> simp [hy,← mul_sum,E.sum_one]

variable [NeZero K] [∀ i, Nonempty (D i)] [Nonempty X] [Nonempty Z] [DecidableEq X]

theorem joint_oracle (hw : ∀ j, RationalRows (W j)) (he : RationalRows E)
    (τ : ℚ) (ht : 0 < τ)
    (oracle : DMC X ((∀ j, D j) × Pad X Z) → ℚ → ℚ)
    (good : ∀ (F : DMC X ((∀ j, D j) × Pad X Z)) (t : ℚ), 0 < t → RationalRows F → PositiveRows F →
      QuadraticSpan (columns (project F Prod.snd)) →
      |capacity (D := D) (fun i => project F (fun y => y.1 i)) (project F Prod.snd) - (oracle F t : ℝ)| ≤ t) :
    let r := weight (size D X Z) τ ht
    |capacity W E - (oracle (product (fun j => blend (W j) (flat X (D j)) r)
      (approxEve E r)) (τ/2) : ℝ)| ≤ τ := by
  apply oracle_transfer W E hw he τ ht (fun V F => oracle (product V F))
  intro V F t hpos hV hF hp hq
  have h := good (product V F) t hpos (product_rat V F (fun i => (hV i).1) hF)
    (product_pos V F (fun i => (hV i).2) hp) (by rwa [eve_product])
  simpa only [receiver_product,eve_product] using h

end InfoTheory.PaperProofs.MultiReceiverWiretapXorEve.Reduction
