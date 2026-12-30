import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.ChannelProjection

/-! A receiver may discard incomplete blocks and the separating symbols. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open InfoTheory.Bridge InfoTheory.Known.Operational Finset
noncomputable section

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I] {T n k : ℕ}

/-- Marginals under an ordered selection of distinct coordinates. The
output type B can also group selected symbols into blocks. -/
theorem product_read_pmf (Q : Fin T → ProbDist A)
    (j : I → Fin T) (hj : Function.Injective j)
    (read : (Fin T → A) → B) (get : B → I → A)
    (hu : Function.Injective get) (he : ∀ x i, get (read x) i = x (j i))
    (y : B) :
    ((piProdDist Q).map read).pmf y = ∏ i, (Q (j i)).pmf (get y i) := by
  classical
  let F := fun l a => if ∀ i, j i = l → a = get y i then (Q l).pmf a else 0
  have h : ∀ x, (if read x = y then (piProdDist Q).pmf x else 0) =
      ∏ l, F l (x l) := by
    intro x
    by_cases hxy : read x = y
    · rw [ite_eq_left hxy]
      change (∏ l, (Q l).pmf (x l)) = _
      refine prod_congr rfl fun l _ => ?_
      exact (ite_eq_left (show ∀ i, j i = l → x l = get y i from
        fun i h => by rw [← h, ← hxy, he])).symm
    rw [ite_eq_right hxy]
    have hx : get (read x) ≠ get y := fun e => hxy (hu e)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    rw [he] at hi
    symm
    refine prod_eq_zero (mem_univ (j i)) ?_
    exact ite_eq_right (fun e => hi (e i rfl))
  have eh : ((piProdDist Q).map read).pmf y = ∑ x : Fin T → A, ∏ l, F l (x l) := by
    unfold ProbDist.map
    dsimp only
    refine sum_congr rfl fun x _ => ?_
    by_cases e : read x = y <;> simpa [e] using h x
  rw [eh, ← Fintype.prod_sum F]
  have hs : (∏ l ∈ univ.image j, ∑ a, F l a) = ∏ l, ∑ a, F l a := by
    refine prod_subset (subset_univ _) fun l _ hl => ?_
    have ha (a : A) : F l a = (Q l).pmf a :=
      ite_eq_left fun i e => False.elim (hl (mem_image.mpr ⟨i,mem_univ _,e⟩))
    simp only [ha, (Q l).sum_one]
  rw [← hs, prod_image hj.injOn]
  refine prod_congr rfl fun i _ => ?_
  rw [sum_eq_single (get y i)]
  · exact ite_eq_left fun i' e => congrArg (get y) (hj e).symm
  · exact fun a _ hne => ite_eq_right fun e => hne (e i rfl)
  · simp

/-- k complete n-symbol input blocks in a T-symbol experiment give
at least k times the n-block information, with no condition on the other
input coordinates. -/
theorem complete_blocks_info (W : DMC Bool B) (P : ProbDist (Words n))
    (J : ProbDist (Words T)) (j : Fin k × Fin n → Fin T) (hj : Function.Injective j)
    (h : J.map (fun x a b => x (j (a,b))) = iidDist P k) :
    k*(W.power n).mutualInfo P ≤ (W.power T).mutualInfo J := by
  let f := fun (x : Words T) (a : Fin k) (b : Fin n) => x (j (a,b))
  let g := fun (x : Fin T → B) (a : Fin k) (b : Fin n) => x (j (a,b))
  let V := dmcPrecomp ((W.power n).power k) f
  have hv : ∀ x, (dmcRow (W.power T) x).map g = dmcRow V x := by
    intro x
    apply probDist_eq_of_pmf
    intro y
    have e := product_read_pmf (fun i => dmcRow W (x i)) j hj g
      (fun z i => z i.1 i.2) (fun _ _ h => funext fun a => funext fun b => congrFun h (a,b))
      (fun _ _ => rfl) y
    rw [Fintype.prod_prod_type] at e
    exact e
  have hle := projected_info _ V g hv J
  unfold V DMC.mutualInfo at hle
  rw [dmcPrecomp_mutualInfo_eq, show J.map f = iidDist P k from h] at hle
  rw [← iid_channel_info]
  exact hle

end
run_cmd do
  for result in #[``product_read_pmf, ``complete_blocks_info] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
