import InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacitySupport.DeficitLocal

/-! For two binary coordinates with a common nonnegative sign bias,
condition on their parity. The opposite-bit context is balanced, and
the equal-bit context accounts for the entire bias. -/
namespace InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
open Finset InfoTheory.Bridge InfoTheory.Known.Operational
noncomputable section

lemma conditional_sign_mass (Q : ProbDist (Bool × Bool)) (u : Bool) :
    Q.fst.pmf u * meanSign (conditionalBit Q u) = Q.pmf (u,false) - Q.pmf (u,true) := by
  have h : Q.fst.pmf u = Q.pmf (u,true)+Q.pmf (u,false) := by
    simp [ProbDist.fst]
  unfold meanSign
  linarith [conditionalBit_mass Q u true]

lemma parity_gap (Q : ProbDist (Bool × Bool)) {d : ℝ} (hd : 0 ≤ d)
    (ha : av Q (fun z => spin z.2) = d)
    (hb : av Q (fun z => spin (z.1 ^^ z.2)) = d) :
    outputGap Q ≤ d := by
  simp [av,Fintype.sum_prod_type,spin] at ha hb
  have h0 : Q.fst.pmf false * meanSign (conditionalBit Q false) = d := by
    rw [conditional_sign_mass]
    linarith
  have h1 : Q.fst.pmf true * meanSign (conditionalBit Q true) = 0 := by
    rw [conditional_sign_mass]
    linarith
  have hu (u : Bool) (h : 0 ≤ Q.fst.pmf u * meanSign (conditionalBit Q u)) :
      Q.fst.pmf u * deficit (meanSign (conditionalBit Q u)) ≤
        Q.fst.pmf u * meanSign (conditionalBit Q u) := by
    rcases (Q.fst.nonneg u).eq_or_lt with hz | hp
    · simp [← hz]
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply deficit_linear (nonneg_of_mul_nonneg_right h hp)
    unfold meanSign
    linarith [(conditionalBit Q u).nonneg true]
  rw [(outputGap_conditional Q).1,Fintype.sum_bool]
  exact (add_le_add (hu true h1.ge) (hu false (hd.trans_eq h0.symm))).trans_eq
    (by rw [h1,h0,zero_add])

lemma pair_parity_bound {A : Type} [Fintype A] (P : ProbDist A)
    (a b : A → Bool) {d : ℝ} (hd : 0 ≤ d)
    (ha : av P (fun x => spin (a x)) = d)
    (hb : av P (fun x => spin (b x)) = d) :
    2*Real.log 2 - Real.log 2 * shannonEntropy (P.map (fun x => (a x ^^ b x,a x))) ≤
      deficit (av P (fun x => spin (a x)*spin (b x))) + d := by
  let f := fun x => (a x ^^ b x,a x)
  let Q := P.map f
  have h1 : av Q (fun z => spin z.2) = d := by
    unfold Q av
    rw [← sum_pmf_mul_comp P f (fun z => spin z.2)]
    exact ha
  have h2 : av Q (fun z => spin (z.1 ^^ z.2)) = d := by
    unfold Q av
    rw [← sum_pmf_mul_comp P f (fun z => spin (z.1 ^^ z.2))]
    have he : (fun x => spin ((f x).1 ^^ (f x).2)) = fun x => spin (b x) := by
      funext x
      unfold f
      cases a x <;> cases b x <;> rfl
    change av P (fun x => spin ((f x).1 ^^ (f x).2)) = d
    rw [he]
    exact hb
  have h3 : av P (fun x => spin (a x)*spin (b x)) = meanSign Q.fst := by
    have he : (fun x => spin (a x)*spin (b x)) = fun x => spin (a x ^^ b x) := by
      funext x
      cases a x <;> cases b x <;> norm_num [spin]
    rw [he,av_sign,← map_fst_eq_fst]
    unfold Q
    rw [map_comp_eq]
    rfl
  rw [h3,(bool_deficit _).1]
  change 2*Real.log 2 - Real.log 2 * shannonEntropy Q ≤ _
  linarith only [show Real.log 2 - Real.log 2 * (shannonEntropy Q - shannonEntropy Q.fst) ≤ d
    from parity_gap Q hd h1 h2]

end
run_cmd do
  for result in #[``conditional_sign_mass, ``parity_gap, ``pair_parity_bound] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.RllConstrainedHighNoiseCapacity
