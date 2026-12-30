import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.GadgetAdjustment
import InfoTheory.PaperProofs.ReedMullerGeneralDmcSupport.DirectionalSampling

/-! Combining disjoint valuation gadgets and equal-weight fill atoms. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open Finset ReedMullerGeneralDmc
open scoped BigOperators Classical

private abbrev Point (m : ℕ) := Fin m → ZMod 2
private abbrev Word (m : ℕ) := Point m → ZMod 2

private theorem weight_add_of_disjoint {m : ℕ} (f g : Word m)
    (h : ∀ x, f x = 0 ∨ g x = 0) :
    rmWordWeight (f + g) = rmWordWeight f + rmWordWeight g := by
  classical
  have hd : Disjoint ((univ : Finset (Point m)).filter (fun x => f x = 1))
      (univ.filter (fun x => g x = 1)) := by
    rw [Finset.disjoint_left]
    intro x hf hg
    have hf' := (Finset.mem_filter.1 hf).2
    have hg' := (Finset.mem_filter.1 hg).2
    rcases h x with hx | hx
    · exact zero_ne_one (hx.symm.trans hf')
    · exact zero_ne_one (hx.symm.trans hg')
  have hu : (univ : Finset (Point m)).filter (fun x => (f + g) x = 1) =
      (univ.filter (fun x => f x = 1)) ∪ (univ.filter (fun x => g x = 1)) := by
    ext x
    rcases h x with hx | hx <;> simp [hx]
  unfold rmWordWeight
  rw [hu, Finset.card_union_of_disjoint hd]

private theorem weight_sum_of_disjoint {m : ℕ} {I : Type*} (S : Finset I) (f : I → Word m)
    (h : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ x, f i x = 0 ∨ f j x = 0) :
    rmWordWeight (∑ i ∈ S, f i) = ∑ i ∈ S, rmWordWeight (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [rmWordWeight]
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, weight_add_of_disjoint]
    · exact congrArg (rmWordWeight (f a) + ·) (ih fun i hi j hj hij =>
        h i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    · intro x
      by_cases hz : f a x = 0
      · exact Or.inl hz
      · right
        rw [Finset.sum_apply]
        refine Finset.sum_eq_zero fun i hi => ?_
        exact (h a (mem_insert_self _ _) i (mem_insert_of_mem hi) (ne_of_mem_of_not_mem hi ha).symm x).resolve_left hz

/-- If a deficit is between the total gadget weight and the fill capacity,
the valuation gadgets and prefix atoms make up that exact deficit. Every
selected gadget and atom vanishes on the main set, so the correction
preserves the original word there. -/
theorem fill_exact_disjoint_reserve {m j d Δ : ℕ} {I : Type*}
    (C : Submodule (ZMod 2) (Word m)) (main : Set (Point m))
    (gadget : ℕ → Word m) (atom : I → Word m) (pool : Finset I)
    (hjd : j ≤ d) (hΔ : 2^j ∣ Δ)
    (hbudget : (∑ i ∈ Ico j d, rmWordWeight (gadget i)) ≤ Δ) (hcapacity : Δ ≤ 2^d * pool.card)
    (hgCode : ∀ i ∈ Ico j d, gadget i ∈ C)
    (haCode : ∀ i ∈ pool, atom i ∈ C)
    (hgVal : ∀ i ∈ Ico j d, 2^i ∣ rmWordWeight (gadget i) ∧ ¬ 2^(i+1) ∣ rmWordWeight (gadget i))
    (haWeight : ∀ i ∈ pool, rmWordWeight (atom i) = 2^d)
    (hgMain : ∀ i ∈ Ico j d, ∀ x ∈ main, gadget i x = 0)
    (haMain : ∀ i ∈ pool, ∀ x ∈ main, atom i x = 0)
    (hgDis : ∀ i ∈ Ico j d, ∀ k ∈ Ico j d, i ≠ k → ∀ x, gadget i x = 0 ∨ gadget k x = 0)
    (haDis : ∀ i ∈ pool, ∀ k ∈ pool, i ≠ k → ∀ x, atom i x = 0 ∨ atom k x = 0)
    (hCross : ∀ i ∈ Ico j d, ∀ k ∈ pool, ∀ x, gadget i x = 0 ∨ atom k x = 0) :
    ∃ z ∈ C, rmWordWeight z = Δ ∧ ∀ x ∈ main, z x = 0 := by
  classical
  obtain ⟨S, hS, hSum, t, ht⟩ := exists_sparse_dyadic_adjustment
    (fun i => rmWordWeight (gadget i)) hjd hΔ hbudget hgVal
  have htCap : t ≤ pool.card := by
    have htMul : 2^d*t ≤ 2^d*pool.card := by
      rw [← ht]
      exact (Nat.sub_le _ _).trans hcapacity
    exact Nat.le_of_mul_le_mul_left htMul (pow_pos (by decide) _)
  obtain ⟨A, hA, hcA⟩ := Finset.exists_subset_card_eq htCap
  let g := ∑ i ∈ S, gadget i
  let a := ∑ i ∈ A, atom i
  have hg : rmWordWeight g = ∑ i ∈ S, rmWordWeight (gadget i) :=
    weight_sum_of_disjoint S gadget fun i hi k hk hik => hgDis i (hS hi) k (hS hk) hik
  have ha : rmWordWeight a = 2^d*t := by
    rw [weight_sum_of_disjoint A atom (fun i hi k hk hik => haDis i (hA hi) k (hA hk) hik)]
    have hsum : ∑ i ∈ A, rmWordWeight (atom i) = ∑ _i ∈ A, 2^d :=
      Finset.sum_congr rfl (fun i hi => haWeight i (hA hi))
    rw [hsum, Finset.sum_const, hcA, smul_eq_mul, mul_comm]
  refine ⟨g+a, C.add_mem (Submodule.sum_mem _ fun i hi => hgCode i (hS hi))
    (Submodule.sum_mem _ fun i hi => haCode i (hA hi)), ?_, ?_⟩
  · have hdis : ∀ x, g x = 0 ∨ a x = 0 := by
      intro x
      by_cases hz : ∀ i ∈ S, gadget i x = 0
      · exact Or.inl (by unfold g; rw [Finset.sum_apply]; exact Finset.sum_eq_zero hz)
      · push_neg at hz
        obtain ⟨i, hi, hix⟩ := hz
        exact Or.inr (by
          unfold a
          rw [Finset.sum_apply]
          exact Finset.sum_eq_zero fun k hk => (hCross i (hS hi) k (hA hk) x).resolve_left hix)
    rw [weight_add_of_disjoint g a hdis, hg, ha, ← ht]
    exact Nat.add_sub_of_le hSum
  · intro x hx
    change g x + a x = 0
    have hg' : g x = 0 := by
      unfold g
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi => hgMain i (hS hi) x hx
    have ha' : a x = 0 := by
      unfold a
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi => haMain i (hA hi) x hx
    simp [hg', ha']

/-- A main-block family whose members admit exact corrections gives equally
many words on the target shell. Restriction to the main set recovers the
original family index. -/
theorem card_le_exact_shell_of_reserved_corrections {m w : ℕ} {I : Type*} [Fintype I]
    (C : Submodule (ZMod 2) (Word m)) (main : Set (Point m)) (source : I → C)
    (hinj : Function.Injective (fun i : I => fun x : main => (source i).val x.val))
    (hsupp : ∀ i x, x ∉ main → (source i).val x = 0)
    (hw : ∀ i, rmWordWeight (source i).val ≤ w)
    (hcor : ∀ i, ∃ z ∈ C, rmWordWeight z = w-rmWordWeight (source i).val ∧
      ∀ x ∈ main, z x = 0) :
    Fintype.card I ≤ Fintype.card {u : C // rmWordWeight u.val = w} := by
  classical
  choose z hzC hzW hzM using hcor
  let lift (i : I) : {u : C // rmWordWeight u.val = w} :=
    ⟨⟨(source i).val + z i, C.add_mem (source i).property (hzC i)⟩, by
      change rmWordWeight ((source i).val + z i) = w
      rw [weight_add_of_disjoint, hzW, Nat.add_sub_of_le (hw i)]
      intro x
      by_cases hx : x ∈ main
      · exact Or.inr (hzM i x hx)
      · exact Or.inl (hsupp i x hx)⟩
  apply Fintype.card_le_of_injective lift
  intro i j he
  apply hinj
  funext x
  have h := congrArg (fun u : {u : C // rmWordWeight u.val = w} => u.val.val x.val) he
  change (source i).val x.val + z i x.val = (source j).val x.val + z j x.val at h
  simpa [hzM i _ x.property, hzM j _ x.property] using h

open Lean in
run_cmd do
  for name in #[``fill_exact_disjoint_reserve, ``card_le_exact_shell_of_reserved_corrections] do
    for ax in ← collectAxioms name do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
