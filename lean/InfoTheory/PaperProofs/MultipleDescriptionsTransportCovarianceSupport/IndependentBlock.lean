import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.SingletonLaw
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.InverseJensen
import InfoTheory.PaperProofs.MultipleDescriptionsTransportCovarianceSupport.Single

namespace InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
open Set Bridge Parametric

theorem single_feasible {r : ℝ} (hr : 0 ≤ r) :
    feasibleCosts 1 r =
    {d | ∃ P : ProbDist Triple, P.fst.pmf true = 1/2 ∧ mutualInfo P.snd ≤ r ∧ d = cost P} := by
  ext d
  constructor
  · rintro ⟨J,hf,hi,hd⟩
    have he := pack_all J
    have h₁ := (pack_fair (J.map unpack)).mp (by rw [he]; exact hf)
    have h₂ := pack_info (J.map unpack)
    have h₃ : blockCost ((J.map unpack).map pack) = cost (J.map unpack) := pack_cost _
    rw [he] at h₂ h₃
    rw [Nat.cast_one,one_mul,max_eq_left hr] at hi
    exact ⟨J.map unpack,h₁,h₂.ge.trans hi,hd.trans h₃⟩
  · rintro ⟨P,hf,hi,hd⟩
    refine ⟨P.map pack,(pack_fair P).mpr hf,?_,hd.trans (pack_cost P).symm⟩
    rwa [pack_info,Nat.cast_one,one_mul,max_eq_left hr]

theorem phiOne_eq {r : ℝ} (hr : 0 ≤ r) : phiOne r = phiN 1 r := by
  rw [phiN,single_feasible hr]
  rfl

theorem phiOne_bound {r : ℝ} (hr : 0 ≤ r) :
    Real.sqrt 2 - 1 - Real.sqrt (Real.log 2 / 2*r) ≤ phiOne r := by
  rw [phiOne_eq hr]
  refine le_csInf (feasible_nonempty 1 r) ?_
  intro d hd
  rw [single_feasible hr] at hd
  obtain ⟨P,hP,hI,rfl⟩ := hd
  exact single_information_bound P hP hI

theorem phiOne_antitone : AntitoneOn phiOne (Ici 0) := by
  intro x hx y hy h
  rw [phiOne_eq hx,phiOne_eq hy]
  exact phiN_antitone _ h

theorem phiOne_convex (ψ : ℝ → ℝ)
    (hc : ConvexOn ℝ (Icc 0 threshold) ψ)
    (ha : StrictAntiOn ψ (Icc 0 threshold)) (hz : ψ 0 = 1)
    (hi : ∀ r ∈ Icc (0:ℝ) 1, phiOne r / 2 ∈ Icc 0 threshold ∧ ψ (phiOne r / 2) = r) :
    ConvexOn ℝ (Ici 0) phiOne := by
  refine inverse_convex phiOne ψ phiOne_antitone ?_ hc ha hz hi
  intro r hr
  rw [phiOne_eq hr]
  exact phiN_nonneg _ _

/-- Theorem 1(b), independent coordinate triples with potentially different
laws P i. Convexity is supplied by the inverse characterization in Theorem 2. -/
theorem independent_bound (hc : ConvexOn ℝ (Ici 0) phiOne)
    {n : ℕ} (hn : 0 < n) (P : Fin n → ProbDist Triple)
    (hf : ∀ i, (P i).fst.pmf true = 1/2) {r : ℝ}
    (hr : mutualInfo ((piProdDist P).map
      (fun x => ((fun i => (x i).2.1),(fun i => (x i).2.2)))) ≤ (n:ℝ)*r) :
    phiOne r ≤ (∑ i, cost (P i))/n := by
  refine average_jensen hn (fun i => (P i).snd) (fun i => cost (P i)) phiOne
    hc phiOne_antitone ?_ ?_
  · intro i
    have h := mutualInfo_nonneg (P i).snd
    rw [phiOne_eq h]
    refine csInf_le ⟨0,fun _ hd => feasible_nonneg hd⟩ ?_
    rw [single_feasible h]
    exact ⟨P i,hf i,le_rfl,rfl⟩
  · have he := independent_map P Prod.snd
    simp only [Known.Operational.map_snd_eq_snd] at he
    rw [← he,map_comp_eq]
    exact hr

run_cmd do
  for result in [``single_feasible,``phiOne_eq,``phiOne_bound,``phiOne_antitone,
      ``phiOne_convex,``independent_bound] do
    let extra := (← Lean.collectAxioms result).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.MultipleDescriptionsTransportCovariance
