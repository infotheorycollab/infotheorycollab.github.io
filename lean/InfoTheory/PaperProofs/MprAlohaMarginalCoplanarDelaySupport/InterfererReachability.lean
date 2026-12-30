import InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelaySupport.InterfererQueueKernels
import Lean.Util.CollectAxioms

/-! Communicating support for the autonomous interferer process. -/

open Set unitInterval
open scoped ENNReal

namespace InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay

noncomputable section

private abbrev reaches (K : (ℕ × ℕ) → PMF (ℕ × ℕ)) :=
  Relation.ReflTransGen (fun q r => r ∈ (K q).support)

private def heldArrival (n : ℕ) (d : Bool) : Bool := decide (0 < n) && d

private theorem mpr_update_held (n : ℕ) (d : Bool) :
    mprGeoGeoUpdate n d (heldArrival n d) = n := by
  cases n <;> cases d <;> simp [mprGeoGeoUpdate, heldArrival]

private theorem mpr_bernoulli_support_full (p : I) (h₀ : 0 < (p : ℝ)) (h₁ : (p : ℝ) < 1)
    (b : Bool) : b ∈ (mprBernoulli p).support := by
  cases b
  · simpa [PMF.mem_support_iff, mpr_bernoulli_apply] using (ENNReal.ofReal_pos.mpr (sub_pos.mpr h₁)).ne'
  · simpa [PMF.mem_support_iff, mpr_bernoulli_apply] using (ENNReal.ofReal_pos.mpr h₀).ne'

private theorem mpr_interferer_support_update (lam₂ lam₃ : I) (D : PMF (Bool × Bool))
    (hA₂ : ∀ a, a ∈ (mprBernoulli lam₂).support) (hA₃ : ∀ a, a ∈ (mprBernoulli lam₃).support)
    (q : ℕ × ℕ) (d a : Bool × Bool) (hd : d ∈ D.support) :
    (mprGeoGeoUpdate q.1 d.1 a.1, mprGeoGeoUpdate q.2 d.2 a.2) ∈
      (mprInterfererKernel lam₂ lam₃ D q).support := by
  refine (PMF.mem_support_bind_iff _ _ _).mpr ⟨d, hd, ?_⟩
  apply (PMF.mem_support_map_iff _ _ _).mpr
  refine ⟨a, ?_, rfl⟩
  rw [PMF.mem_support_iff, show a = (a.1,a.2) from rfl, mpr_independent_pair_apply]
  exact mul_ne_zero (hA₂ a.1) (hA₃ a.2)

/-- With interior ordinary arrival and service probabilities, arbitrary
correlation of the two services still allows every pair of states to communicate. -/
theorem mpr_interferer_reachable_of_interior (lam₂ lam₃ srv₂ srv₃ : I)
    (hArrival₂_pos : 0 < (lam₂ : ℝ)) (hArrival₂_lt_one : (lam₂ : ℝ) < 1)
    (hArrival₃_pos : 0 < (lam₃ : ℝ)) (hArrival₃_lt_one : (lam₃ : ℝ) < 1)
    (hs₂₀ : 0 < (srv₂ : ℝ)) (hs₂₁ : (srv₂ : ℝ) < 1)
    (hs₃₀ : 0 < (srv₃ : ℝ)) (hs₃₁ : (srv₃ : ℝ) < 1)
    (D : PMF (Bool × Bool)) (hD₂ : D.map Prod.fst = mprBernoulli srv₂)
    (hD₃ : D.map Prod.snd = mprBernoulli srv₃) (x y : ℕ × ℕ) :
    reaches (mprInterfererKernel lam₂ lam₃ D) x y := by
  have hm₂ (b : Bool) : ∃ d ∈ D.support, d.1 = b := by
    apply (PMF.mem_support_map_iff _ _ _).mp
    rw [hD₂]
    exact mpr_bernoulli_support_full srv₂ hs₂₀ hs₂₁ b
  have hm₃ (b : Bool) : ∃ d ∈ D.support, d.2 = b := by
    apply (PMF.mem_support_map_iff _ _ _).mp
    rw [hD₃]
    exact mpr_bernoulli_support_full srv₃ hs₃₀ hs₃₁ b
  let K := mprInterfererKernel lam₂ lam₃ D
  have move (q : ℕ × ℕ) (d a : Bool × Bool) (hd : d ∈ D.support) :
      reaches K q (mprGeoGeoUpdate q.1 d.1 a.1, mprGeoGeoUpdate q.2 d.2 a.2) :=
    Relation.ReflTransGen.single (mpr_interferer_support_update lam₂ lam₃ D
      (mpr_bernoulli_support_full lam₂ hArrival₂_pos hArrival₂_lt_one) (mpr_bernoulli_support_full lam₃ hArrival₃_pos hArrival₃_lt_one) q d a hd)
  have up₂ (n m : ℕ) : reaches K (n,m) (n+1,m) := by
    obtain ⟨d, hd, he⟩ := hm₂ false
    have hstep := move (n,m) d (true,heldArrival m d.2) hd
    simp only [mpr_update_held] at hstep
    simpa [he, mprGeoGeoUpdate] using hstep
  have up₃ (n m : ℕ) : reaches K (n,m) (n,m+1) := by
    obtain ⟨d, hd, he⟩ := hm₃ false
    have hstep := move (n,m) d (heldArrival n d.1,true) hd
    simp only [mpr_update_held] at hstep
    simpa [he, mprGeoGeoUpdate] using hstep
  have down₂ (n m : ℕ) : reaches K (n+1,m) (n,m) := by
    obtain ⟨d, hd, he⟩ := hm₂ true
    have hstep := move (n+1,m) d (false,heldArrival m d.2) hd
    simp only [mpr_update_held] at hstep
    simpa [he, mprGeoGeoUpdate] using hstep
  have down₃ (n m : ℕ) : reaches K (n,m+1) (n,m) := by
    obtain ⟨d, hd, he⟩ := hm₃ true
    have hstep := move (n,m+1) d (heldArrival n d.1,false) hd
    simp only [mpr_update_held] at hstep
    simpa [he, mprGeoGeoUpdate] using hstep
  have hdown₂ (n m : ℕ) : reaches K (n,m) (0,m) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact (down₂ n m).trans ih
  have hdown₃ (m : ℕ) : reaches K (0,m) (0,0) := by
    induction m with
    | zero => exact .refl
    | succ m ih => exact (down₃ 0 m).trans ih
  have hup₂ (n : ℕ) : reaches K (0,0) (n,0) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.trans (up₂ n 0)
  have hup₃ (n m : ℕ) : reaches K (n,0) (n,m) := by
    induction m with
    | zero => exact .refl
    | succ m ih => exact ih.trans (up₃ n m)
  exact ((hdown₂ x.1 x.2).trans (hdown₃ x.2)).trans ((hup₂ y.1).trans (hup₃ y.1 y.2))

/-- Interior arrivals give a holding step at every queue pair, even
when the service marks are correlated. -/
theorem mpr_interferer_holding_of_interior (lam₂ lam₃ : I)
    (hArrival₂_pos : 0 < (lam₂ : ℝ)) (hArrival₂_lt_one : (lam₂ : ℝ) < 1)
    (hArrival₃_pos : 0 < (lam₃ : ℝ)) (hArrival₃_lt_one : (lam₃ : ℝ) < 1)
    (D : PMF (Bool × Bool)) (q : ℕ × ℕ) :
    0 < mprInterfererKernel lam₂ lam₃ D q q := by
  obtain ⟨d, hd⟩ := D.support_nonempty
  have h := mpr_interferer_support_update lam₂ lam₃ D
    (mpr_bernoulli_support_full lam₂ hArrival₂_pos hArrival₂_lt_one) (mpr_bernoulli_support_full lam₃ hArrival₃_pos hArrival₃_lt_one)
    q d (heldArrival q.1 d.1, heldArrival q.2 d.2) hd
  have hq : q ∈ (mprInterfererKernel lam₂ lam₃ D q).support := by
    simpa only [mpr_update_held, Prod.eta] using h
  exact (pos_iff_ne_zero).mpr (((mprInterfererKernel lam₂ lam₃ D q).mem_support_iff q).mp hq)

open Lean Elab Command in
run_cmd do
  for n in [``mpr_interferer_reachable_of_interior, ``mpr_interferer_holding_of_interior] do
    let extra := (← Lean.collectAxioms n).filter (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
    unless extra.isEmpty do
      throwError "{n} depends on disallowed axioms {extra}"

end
end InfoTheory.PaperProofs.MprAlohaMarginalCoplanarDelay
