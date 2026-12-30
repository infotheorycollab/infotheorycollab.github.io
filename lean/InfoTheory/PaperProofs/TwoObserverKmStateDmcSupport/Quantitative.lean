import InfoTheory.PaperProofs.TwoObserverKmStateDmcSupport.CodeConverse

noncomputable section
namespace InfoTheory.PaperProofs.TwoObserverKmStateDmc
open Set Filter Topology InfoTheory.Bridge InfoTheory.Known
open scoped Classical

open InfoTheory.Problems.TwoObserverDmcCapacity Known.Certificates.TwoObserverDmcCapacity
namespace Frontier
variable {G : Type} [Fintype G] [AddCommGroup G]

theorem rate_constraint (ν : ProbDist G) (hc : 2 ≤ Fintype.card G)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : IsTwoObserverAchievable (km ν) a b r) :
    constraint ν r a b := by
  apply remove_slack
  intro ε he
  obtain ⟨N,hN⟩ := hr.2 ε he
  obtain ⟨m,hm⟩ := exists_nat_gt (3/ε)
  let n := N + m + 1
  have hn : 0 < n := Nat.succ_pos _
  have hl : 3 ≤ (n:ℝ)*ε := by
    apply (div_le_iff₀ he).mp
    exact hm.le.trans (by exact_mod_cast (show m ≤ n by unfold n;omega))
  obtain ⟨enc,o,p,d,hd⟩ := hN n (by unfold n;omega)
  let M := labels (n*r)
  let K := labels (n*(a+ε))
  let L := labels (n*(b+ε))
  have hn' (v : ℝ) : NeZero (labels v) :=
    ⟨(lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 _)).ne'⟩
  letI : NeZero M := hn' _
  letI : NeZero K := hn' _
  letI : NeZero L := hn' _
  exact code_slack (M:=M) (K:=K) (L:=L) ν hc hn enc o p d he hl hd
    (labels_size (mul_nonneg (Nat.cast_nonneg n) hr.1))
    (labels_size (mul_nonneg (Nat.cast_nonneg n) (add_nonneg ha he.le))).2
    (labels_size (mul_nonneg (Nat.cast_nonneg n) (add_nonneg hb he.le))).2

theorem quantitative (ν : ProbDist G) (hc : 2 ≤ Fintype.card G)
    {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : IsTwoObserverAchievable (km ν) a b r ∨ r = twoObserverCapacity (km ν) a b) :
    r ≤ b ∧ constraint ν r a b := by
  let S := {t | IsTwoObserverAchievable (km ν) a b t}
  have hne : S.Nonempty := ⟨0,isTwoObserverAchievable_zero _ _ _⟩
  have hbd : BddAbove S := ⟨_,fun _ h => rate_le_log_card_input _ h⟩
  have hc' : r ∈ closure S := by
    rcases hr with h|h
    · exact subset_closure h
    rw [h]
    exact csSup_mem_closure hne hbd
  have hcap : r ≤ sSup S := by
    exact closure_minimal (show S ⊆ Iic (sSup S) from fun _ h => le_csSup hbd h)
      isClosed_Iic hc'
  have hcl : IsClosed {r | constraint ν r a b} :=
    closed_constraint ν continuous_id continuous_const continuous_const
  exact ⟨hcap.trans ((cut_set ν ha hb).trans ((min_le_right _ _).trans (min_le_left _ _))),
    closure_minimal (show S ⊆ {r | constraint ν r a b} from
      fun _ h => rate_constraint ν hc ha hb h) hcl hc'⟩

theorem necessary (ν : ProbDist G) (hc : 2 ≤ Fintype.card G)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : twoObserverCapacity (km ν) a b = log2 (Fintype.card G)) :
    ∃ z ∈ hull ν, z.1 ≤ a ∧ log2 (Fintype.card G) + z.2 ≤ b := by
  have h := (quantitative ν hc ha hb (.inr he.symm)).2
  have hp : penalty (Fintype.card G) (log2 (Fintype.card G)) = 0 := by
    have hq : (2:ℝ) ≤ Fintype.card G := by exact_mod_cast hc
    have ht : 0 ≤ 1 - 1 / (Fintype.card G:ℝ) := by
      rw [sub_nonneg,div_le_iff₀ (by positivity)]
      linarith
    simp only [penalty,continuityCost,sub_self,mul_zero,zero_div,Real.sqrt_zero,min_eq_right ht,Real.qaryEntropy_zero]
  obtain ⟨z,hz,hx,hy⟩ := h
  rw [hp] at hx hy
  exact ⟨z,hz,by linarith,by linarith⟩

end Frontier

open Lean in
run_cmd do
  for n in #[``Frontier.rate_constraint, ``Frontier.quantitative, ``Frontier.necessary] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.TwoObserverKmStateDmc
end
