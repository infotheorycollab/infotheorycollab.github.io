import InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponentsSupport.Saturated

/-! The saturated sublevel set uses the actual jump law, including mixed
tilts. Its symmetric section is the last conditional face. -/
noncomputable section
namespace InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Capture
open Set Real Filter Topology Finset Coalition
variable {N : ℕ} {Ω : Type*} {x y p : ℝ}
variable {P : Stationary (State N) Ω} {A : ArrivalLaw} {μ : ℕ → ℝ}
variable (C : Capture P A μ)

lemma sum_rest (q : State N) (i : Fin N) :
    (∑ j : {j : Fin N // j ≠ i}, q j.1) = size (rival q i) := by
  have hs := Fintype.sum_subtype_add_sum_subtype (fun j : Fin N => j = i) q
  letI : Fintype {j : Fin N // j = i} := Subtype.fintype (fun j : Fin N => j = i)
  have he : (∑ j : {j : Fin N // j = i}, q j.1) = q i := by
    rw [sum_eq_single (⟨i,rfl⟩ : {j : Fin N // j = i})]
    · intro j _ h
      exact False.elim (h (Subtype.ext j.property))
    exact fun h => False.elim (h (Finset.mem_univ _))
  refine Nat.add_left_cancel (show q i + _ = q i + _ from ?_)
  exact (congrArg (· + (∑ j : {j : Fin N // j ≠ i}, q j.1)) he.symm).trans
    (hs.trans (size_rival q i).symm)

lemma uniform_jump (hx : 0 < x) (hy : 0 < y) (i : Fin N) (o : Ω) :
    x^((C.full i).tag o) * (∏ j, y^((C.full i).diff o j)) =
      z P x y (fun _ => 1) i o := by
  let q : State N := fun _ => 1
  have hu (j : Fin N) : C.jump o j = (P.next q o j:ℤ) - q j := by
    have := C.update q o j
    change (C.arr o j:ℤ) - C.dep q o j = _
    omega
  change x^(C.jump o i) * (∏ j : {j : Fin N // j ≠ i}, y^(C.jump o j.1)) = z P x y q i o
  simp only [hu,zpow_sub₀ hx.ne',zpow_sub₀ hy.ne',zpow_natCast,prod_div_distrib,
    prod_pow_eq_pow_sum,sum_rest,z,term_eq _ _ hy]
  ring

lemma last (hx : y < x) (hy : 1 ≤ y) (hxR : ↑x < A.radius) (i : Fin N)
    (hi : (C.full i).inside x (fun _ => y)) :
    phi1mCapture A N (N-1) (μ (N-1)) x y ≤ 1 := by
  have hy' := zero_lt_one.trans_le hy
  have hx' := hy'.trans hx
  have hyR := lt_trans (WithTop.coe_lt_coe.mpr hx) hxR
  have hs := C.faces hx' hy' hxR hyR (fun _ => 1) i
  rw [ite_eq_left one_pos,show active (fun _ : Fin N => 1) = N by simp [active]] at hs
  refine le_of_tendsto hs ?_
  filter_upwards with F
  specialize hi F
  simp only [mul_assoc,C.uniform_jump hx' hy'] at hi
  exact hi

end InfoTheory.PaperProofs.SlottedAlohaQueueOverflowExponents.Drift.Capture
end
