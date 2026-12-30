import InfoTheory.PaperProofs.CovertCommunicationSecondOrderSupport.FloorTesting

/-! Recover a bounded inverse-rate parameter for every sufficiently large feasible message count from the unrestricted-key bound. -/

open InfoTheory InfoTheory.Bridge Real Filter Finset
open InfoTheory.Problems.CovertCommunicationSecondOrder
open scoped Topology Classical
namespace InfoTheory.PaperProofs.CovertCommunicationSecondOrder

noncomputable section
variable {n M K : ℕ} {Y Z : Type*} [Fintype Y] [Fintype Z]

theorem floor_rate_bounds {D V ε x : ℝ} (hd : 0 < D) (hv : 0 < V) (hx : 1 ≤ x) :
    let b := √V*gaussQinv (1-ε)
    D*x/2 - b^2/(2*D) ≤ binaryRate D V ε x ∧ binaryRate D V ε x ≤ (D+|b|+1)*x := by
  intro b
  have hx0 := zero_lt_one.trans_le hx
  have h1 : D*x/2-b^2/(2*D) ≤ D*x+b*√x := by
    rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    linarith only [sq_nonneg (D*√x+b),congrArg (fun z => D^2*z) (sq_sqrt hx0.le)]
  have hr : √x ≤ x := sqrt_le_iff.mpr ⟨hx0.le,by nlinarith⟩
  rw [binaryRate,ite_eq_left hv]
  change D*x/2-b^2/(2*D) ≤ D*x+b*√x+1/2*log x ∧ D*x+b*√x+1/2*log x ≤ _
  constructor
  · linarith only [h1,log_nonneg hx]
  linarith only [hx0,log_le_sub_one_of_pos hx0,mul_le_mul (le_abs_self b) hr
    (sqrt_nonneg _) (abs_nonneg _)]

theorem floor_inverse {B : DMC Bool Y} {W : DMC Bool Z}
    {ε a : ℝ} (hd : 0 < klNats (dmcRow B true) (dmcRow B false))
    (hv : 0 < binaryVariance B) (ha : 0 < a)
    (cover : (n : ℕ) → ProbDist (Fin n → Z) → Prop)
    (hkey : ∃ L > 0, ∀ᶠ n : ℕ in atTop,
      let S := {M | KeyedMeasure B W ε n (cover n) M}
      IsGreatest S (sSup S) ∧
      |log ((sSup S : ℕ) : ℝ) - binaryRate (klNats (dmcRow B true) (dmcRow B false))
        (binaryVariance B) ε (a*√n)| ≤ L) :
    let D := klNats (dmcRow B true) (dmcRow B false)
    ∃ A > 0, ∀ᶠ n : ℕ in atTop, ∀ M, KeylessMeasure B W ε n (cover n) M →
      ∀ x ≥ 1, log M = binaryRate D (binaryVariance B) ε x → x ≤ A*√n ∧ 4*x ≤ n := by
  intro D
  obtain ⟨L,hL,h⟩ := hkey
  let b := √(binaryVariance B)*gaussQinv (1-ε)
  let K := D+|b|+1
  let R := L+b^2/(2*D)
  let A := (K*a+R)/(D/2)
  have hd' : 0 < D := hd
  have hR : 0 < R := by unfold R; positivity
  have hA : 0 < A := by unfold A K; positivity
  have he : A*(D/2) = K*a+R := div_mul_cancel₀ _ (by positivity)
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨A,hA,?_⟩
  filter_upwards [h,ht.eventually (eventually_ge_atTop 1),ht.eventually (eventually_ge_atTop (1/a)),
    ht.eventually (eventually_ge_atTop (4*A))] with n hh hn hy hu M hM x hx hm
  let S := {m | KeyedMeasure B W ε n (cover n) m}
  have hp : 0 < M := by obtain ⟨h,_⟩ := hM; exact h
  have hs : log M ≤ log ((sSup S : ℕ) : ℝ) :=
    log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr (hh.1.2 hM.keyed))
  have hl : log ((sSup S : ℕ) : ℝ) - binaryRate D (binaryVariance B) ε (a*√n) ≤ L := (abs_le.mp hh.2).2
  have h1 : 1 ≤ a*√n := (div_le_iff₀' ha).mp hy
  have hl' : binaryRate D (binaryVariance B) ε (a*√n) ≤ K*(a*√n) :=
    (floor_rate_bounds hd hv h1).2
  have hb : D*x/2 - b^2/(2*D) ≤ binaryRate D (binaryVariance B) ε x := (floor_rate_bounds hd hv hx).1
  have hh' : x ≤ A*√n := by
    apply (mul_le_mul_iff_left₀ (half_pos hd')).mp
    have hr := mul_le_mul_of_nonneg_left hn hR.le
    have he' := congrArg (fun z => z*√n) he
    unfold R at hr he'
    linarith only [hs,hl,hl',hm,hb,hr,he']
  refine ⟨hh',?_⟩
  have he' := mul_le_mul_of_nonneg_right hu (sqrt_nonneg (n:ℝ))
  rw [mul_self_sqrt (Nat.cast_nonneg _)] at he'
  linarith

theorem floor_maximum (B : DMC Bool Y) (W : DMC Bool Z) {ε : ℝ} (he : 0 ≤ ε) (he' : ε < 1)
    {cover : ProbDist (Fin n → Z) → Prop} (hN : cover (iidDist (dmcRow W false) n)) :
    let S := {M | KeylessMeasure B W ε n cover M}
    IsGreatest S (sSup S) := by
  intro S
  have hb : BddAbove S := ⟨Fintype.card Y^n,fun _ h => floor_message_bound he' h⟩
  have h : (1:ℕ) ∈ S := by
    refine ⟨one_pos,fun _ _ => false,fun _ => 0,?_,?_⟩
    · intro i
      simpa [Subsingleton.elim (0 : Fin 1) i] using he
    have hext (P Q : ProbDist (Fin n → Z)) (h : P.pmf = Q.pmf) : P = Q := by
      cases P; cases Q; congr
    have heq : codebookWardenLaw W ProbDist.uniform (fun (_ : Fin 1) (_ : Fin n) => false) =
        iidDist (dmcRow W false) n := by
      apply hext
      funext z
      simp [codebookWardenLaw,mixtureDist,ProbDist.uniform]
      <;> rfl
    exact heq.symm ▸ hN
  exact ⟨Nat.sSup_mem ⟨1,h⟩ hb,fun _ hk => le_csSup hb hk⟩

end
open Lean in
run_cmd do
  for decl in [``floor_rate_bounds,
      ``floor_inverse,
      ``floor_maximum] do
    let extra := (← Lean.collectAxioms decl).filter
      (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CovertCommunicationSecondOrder
