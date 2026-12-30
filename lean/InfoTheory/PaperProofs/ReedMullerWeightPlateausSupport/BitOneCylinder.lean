import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.GadgetBudget
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.GadgetWeights
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReserveAtoms
import InfoTheory.PaperProofs.ReedMullerWeightPlateausSupport.ReservePrefixes

/-! A half-order correction of valuation one, supported on two cylinders. -/

namespace InfoTheory.PaperProofs.ReedMullerWeightPlateaus

open InfoTheory.Problems.ReedMullerCapacityGeneralDmc
open CssStabilizerGvBarriers ReedMullerGeneralDmc Finset

private abbrev Word (m : ℕ) := BitVector m → ZMod 2

private theorem exists_zero_of_ne_one {s : ℕ} (a : BitVector s) (ha : a ≠ 1) :
    ∃ i, a i = 0 := by
  by_contra! hn
  apply ha
  funext i
  exact (by decide : ∀ b : ZMod 2, b ≠ 0 → b = 1) _ (hn i)

/-- At order at least half the dimension, partition the coordinates into
two nearly equal sets, each including its specified half-prefix. The XOR
of the corresponding monomials has valuation one and vanishes on every
whole prefix block outside the union of the two cylinders. -/
theorem exists_bitOne_cylinder_gadget {s n r : ℕ}
    (hs : 0 < s) (hm : 100 ≤ (s+s)+n) (hr : (s+s)+n ≤ 2*r) :
    ∃ f : Word ((s+s)+n), f ∈ reedMullerCode ((s+s)+n) r ∧
      (2 ∣ rmWordWeight f ∧ ¬4 ∣ rmWordWeight f) ∧
      (rmWordWeight f:ℝ)/(2:ℝ)^((s+s)+n) ≤ 3/(2:ℝ)^((((s+s)+n:ℕ):ℝ)/7) ∧
      ∀ x, reservePrefix (show s+s ≤ (s+s)+n by omega) x ∈ outsideTwoCylinders s → f x = 0 := by
  classical
  let m := (s+s)+n
  let q := m/2
  let p := q-s
  have hps : p ≤ n := by dsimp [p,q,m]; omega
  let first : Fin s ↪ Fin m := (Fin.castAddEmb s).trans (Fin.castAddEmb n)
  let second : Fin s ↪ Fin m := (Fin.natAddEmb s).trans (Fin.castAddEmb n)
  let extra : Fin p ↪ Fin m := (Fin.castLEEmb hps).trans (Fin.natAddEmb (s+s))
  let S₀ := Finset.univ.map first
  let S₁ := Finset.univ.map extra
  let S := S₀ ∪ S₁
  let T := Finset.univ \ S
  have hfirst (i : Fin s) : first i ∈ S :=
    Finset.mem_union_left _ (Finset.mem_map.2 ⟨i,Finset.mem_univ _,rfl⟩)
  have hsecond (i : Fin s) : second i ∈ T := by
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ _,?_⟩
    intro hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨j,_,he⟩ := Finset.mem_map.1 hi
      have h := congrArg Fin.val he
      change j.val = s+i.val at h
      omega
    · obtain ⟨j,_,he⟩ := Finset.mem_map.1 hi
      have h := congrArg Fin.val he
      change s+s+j.val = s+i.val at h
      omega
  have hdis : Disjoint S₀ S₁ := by
    rw [Finset.disjoint_left]
    intro i hi₀ hi₁
    obtain ⟨a,_,ha⟩ := Finset.mem_map.1 hi₀
    obtain ⟨b,_,hb⟩ := Finset.mem_map.1 hi₁
    have h := congrArg Fin.val (ha.trans hb.symm)
    change a.val = s+s+b.val at h
    omega
  have hSc : S.card = q := by
    change (S₀ ∪ S₁).card = q
    rw [Finset.card_union_of_disjoint hdis]
    simp only [S₀,S₁,Finset.card_map,Finset.card_univ,Fintype.card_fin]
    dsimp [p,q,m]
    omega
  have hTc : T.card = m-q := by
    change (Finset.univ \ S).card = m-q
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,hSc]
  have hST : S ≠ T := by
    intro h
    let i : Fin s := ⟨0,by omega⟩
    have hi : first i ∈ T := h ▸ hfirst i
    exact (Finset.mem_sdiff.1 hi).2 (hfirst i)
  have hfull : S∪T = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hSdeg : S.card ≤ r := by rw [hSc]; dsimp [q,m]; omega
  have hTdeg : T.card ≤ r := by rw [hTc]; dsimp [q,m]; omega
  have hSfree : 2 ≤ m-S.card := by rw [hSc]; dsimp [q,m]; omega
  have hTfree : 2 ≤ m-T.card := by rw [hTc]; dsimp [q,m]; omega
  let f := xorMonomialSum {S,T}
  have hW : rmWordWeight f ≤ 3*2^(m-q) := by
    have h := two_cylinder_gadget_weight_upper hST hfull
    rw [hSc,hTc,show m-(m-q) = q by dsimp [q]; omega] at h
    have hPow : (2:ℕ)^q ≤ 2^(m-q) :=
      Nat.pow_le_pow_right (by decide) (by dsimp [q]; omega)
    exact h.trans (by omega)
  have hCode : f ∈ reedMullerCode m r := two_cylinder_gadget_mem hSdeg hTdeg
  have hVal : 2 ∣ rmWordWeight f ∧ ¬4 ∣ rmWordWeight f := by
    unfold f
    rw [xorMonomialSum_rmWordWeight]
    exact two_cylinder_gadget_weight hST hfull hSfree hTfree
  have hFrac := gadget_fraction_le_of_weight_le (m := m) (u := q)
    (by dsimp [q]; omega) (by dsimp [q,m]; omega) hW
  refine ⟨f,hCode,hVal,hFrac,?_⟩
  intro x hx
  let a : BitVector s := fun i => x (first i)
  let b : BitVector s := fun i => x (second i)
  have he : Fin.append a b = reservePrefix (show s+s ≤ m by dsimp [m]; omega) x := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [Fin.append_left, a, first, reservePrefix]
      congr 1
    · simp only [Fin.append_right, b, second, reservePrefix]
      congr 1
  rw [← he, append_mem_outsideTwoCylinders_iff] at hx
  obtain ⟨i,hi⟩ := exists_zero_of_ne_one a hx.1
  obtain ⟨j,hj⟩ := exists_zero_of_ne_one b hx.2
  exact two_cylinder_gadget_zero x ⟨first i,hfirst i,hi⟩ ⟨second j,hsecond j,hj⟩

open Lean in
run_cmd do
  for ax in ← collectAxioms ``exists_bitOne_cylinder_gadget do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unexpected axiom {ax} in bit-one cylinder gadget"

end InfoTheory.PaperProofs.ReedMullerWeightPlateaus
