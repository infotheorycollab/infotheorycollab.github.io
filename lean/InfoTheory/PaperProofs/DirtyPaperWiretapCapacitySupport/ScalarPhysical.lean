import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ScalarRegressionKL
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.ScalarComparisonLaw
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Physical scalar information and conditional variances. The coordinates
of the product law in order are G, D and N. -/

noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal ProbabilityTheory
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw

def G (z : Space) := z 0
def T (k r : ℝ) (z : Space) := k * G z + Real.sqrt r * z 1
def U (k r ℓ : ℝ) (z : Space) := T k r z - ℓ * G z
def W (k r t : ℝ) (z : Space) := Real.sqrt t * T k r z + z 2

def info {E : Type*} [MeasurableSpace E] (X : Space → E) (Y : Space → ℝ) :=
  klDiv (law.map (fun z => (X z,Y z))) ((law.map X).prod (law.map Y))

private lemma expanded (x y n : ℝ) (z : Space) :
    form ![x,y,n] z = x*z 0 + y*z 1 + n*z 2 := by
  rw [form_apply, Fin.sum_univ_three]
  rfl

private lemma aux (k r ℓ : ℝ) :
    U k r ℓ = form ![k-ℓ, Real.sqrt r,0] := by
  funext z
  rw [expanded]
  unfold U T G
  ring

private lemma signal (k r : ℝ) : T k r = form ![k,Real.sqrt r,0] := by
  funext z
  rw [expanded]
  simp [T, G]

private lemma state : G = form ![1,0,0] := by
  funext z
  rw [expanded]
  simp [G]

private lemma receiver (k r t : ℝ) :
    W k r t = form ![Real.sqrt t*k,Real.sqrt t*Real.sqrt r,1] := by
  funext z
  rw [expanded]
  unfold W T G
  ring

variable {r t : ℝ}

set_option maxHeartbeats 600000

private lemma regression (hr : 0 < r) (k ℓ p q n : ℝ) {a : Space}
    (h : ∀ z, form a z = p*U k r ℓ z + q*G z + n*z 2) :
    let u := r+(k-ℓ)^2
    let d := q^2*r/u+n^2
    let m := fun x : ℝ => (p+q*(k-ℓ)/u)*x
    let R := fun z => form a z - m (U k r ℓ z)
    IndepFun (U k r ℓ) R law ∧ law.map R = gaussianReal 0 d.toNNReal ∧
      condVar (MeasurableSpace.comap (U k r ℓ) inferInstance) (form a) law =ᵐ[law] fun _ => d := by
  intro u d m R
  have hu : 0 < u := by unfold u; positivity
  let b : Space := ![q*r/u, -q*(k-ℓ)*Real.sqrt r/u, n]
  have he : R = form b := by
    funext z
    unfold R m b
    rw [h, expanded]
    unfold U T G
    field_simp
    unfold u
    ring
  have hv : (∑ i, b i*b i) = d := by
    simp [b, d, Fin.sum_univ_three]
    field_simp
    unfold u
    linear_combination (q^2*(k-ℓ)^2) * Real.sq_sqrt hr.le
  have hi : IndepFun (U k r ℓ) (form b) law := by
    rw [aux]
    apply orthogonal
    simp [b, Fin.sum_univ_three]
    field_simp
    linear_combination (-(k-ℓ)*q) * Real.sq_sqrt hr.le
  refine ⟨he.symm ▸ hi, by rw [he]; exact form_map hv, ?_⟩
  exact residual_variance (m := m) (by rw [aux]; fun_prop) (by unfold m; fun_prop) he hi hv

/-- The auxiliary is independent of the Gaussian state regression error. -/
theorem auxiliary_state_innovation (hr : 0 < r) (k ℓ : ℝ) :
    let err := fun z => G z - (k-ℓ)/(r+(k-ℓ)^2) * U k r ℓ z
    IndepFun (U k r ℓ) err law ∧
      law.map err = gaussianReal 0 (r/(r+(k-ℓ)^2)).toNNReal := by
  obtain ⟨hi, hm, _⟩ := regression hr k ℓ 0 1 0 (a := ![1,0,0]) (by
    intro z
    rw [← state]
    ring)
  simp [← state] at hi hm
  exact ⟨hi, hm⟩

/-- The strictly positive Gaussian auxiliary variance, in the same
coordinates as the exact physical comparison. -/
theorem auxiliary_gaussian (hr : 0 ≤ r) (k ℓ : ℝ) :
    law.map (U k r ℓ) = gaussianReal 0 (r+(k-ℓ)^2).toNNReal := by
  rw [aux]
  apply form_map
  simp [Fin.sum_univ_three, ← sq, Real.sq_sqrt hr, add_comm]

theorem state_information (hr : 0 < r) (k ℓ : ℝ) :
    info (U k r ℓ) G ≠ ⊤ ∧
    (info (U k r ℓ) G).toReal = Real.log ((r+(k-ℓ)^2)/r)/2 := by
  obtain ⟨hi, hm, _⟩ := regression hr k ℓ 0 1 0 (a := ![1,0,0]) (by
    intro z; rw [← state]; ring)
  simp [← state] at hi hm
  have hG : law.map G = gaussianReal 0 (1 : ℝ).toNNReal := by
    rw [Real.toNNReal_one]; exact (coordLaw 0).map_eq
  have e := scalar_regression_information (X := U k r ℓ) (Y := G)
    (m := fun x : ℝ => ((k-ℓ)/(r+(k-ℓ)^2))*x)
    (by rw [aux]; fun_prop) (by unfold G; fun_prop) (by fun_prop)
    (show 0 < r/(r+(k-ℓ)^2) by positivity) zero_lt_one hG hm hi
  rw [one_div, inv_div] at e
  exact e

theorem signal_variance (hr : 0 < r) (k ℓ : ℝ) :
    condVar (MeasurableSpace.comap (U k r ℓ) inferInstance) (T k r) law =ᵐ[law]
      fun _ => ℓ^2*r/(r+(k-ℓ)^2) := by
  have e := (regression hr k ℓ 1 ℓ 0 (a := ![k,Real.sqrt r,0]) (by
    intro z; rw [← signal]; unfold U; ring)).2.2
  simpa [← signal] using e

theorem receiver_information (hr : 0 < r) (ht : 0 ≤ t) (k ℓ : ℝ) :
    info (U k r ℓ) (W k r t) ≠ ⊤ ∧ (info (U k r ℓ) (W k r t)).toReal =
      Real.log (1+t*(r+k^2))/2 - Real.log (1+t*(ℓ^2*r/(r+(k-ℓ)^2)))/2 := by
  obtain ⟨hi, hm, _⟩ := regression hr k ℓ (Real.sqrt t) (Real.sqrt t*ℓ) 1
    (a := ![Real.sqrt t*k,Real.sqrt t*Real.sqrt r,1]) (by
      intro z; rw [← receiver]; unfold W U; ring)
  have hd : (Real.sqrt t*ℓ)^2*r/(r+(k-ℓ)^2)+1^2 = 1+t*(ℓ^2*r/(r+(k-ℓ)^2)) := by
    rw [mul_pow, Real.sq_sqrt ht]; ring
  rw [← receiver, hd] at hm
  rw [← receiver] at hi
  have hw : law.map (W k r t) = gaussianReal 0 (1+t*(r+k^2)).toNNReal := by
    rw [receiver]
    apply form_map
    simp [Fin.sum_univ_three, ← sq, mul_pow, Real.sq_sqrt ht, Real.sq_sqrt hr.le]
    ring
  have hd' : 0 < 1+t*(ℓ^2*r/(r+(k-ℓ)^2)) := by positivity
  have hw' : 0 < 1+t*(r+k^2) := by positivity
  have e := scalar_regression_information (X := U k r ℓ) (Y := W k r t)
    (m := fun x : ℝ => (Real.sqrt t+Real.sqrt t*ℓ*(k-ℓ)/(r+(k-ℓ)^2))*x)
    (by rw [aux]; fun_prop) (by rw [receiver]; fun_prop) (by fun_prop) hd' hw' hw hm hi
  rw [Real.log_div hw'.ne' hd'.ne', sub_div] at e
  exact e

/-- Conditional state and signal variances after both observations, and
the mutual information between the state and the observation pair. -/
theorem posterior (hr : 0 < r) (ht : 0 ≤ t) (k ℓ : ℝ) :
    let O := fun z => (U k r ℓ z, W k r t z)
    let F := MeasurableSpace.comap O inferInstance
    let e := r/(r+(k-ℓ)^2+t*ℓ^2*r)
    (condVar F G law =ᵐ[law] fun _ => e) ∧
    (condVar F (T k r) law =ᵐ[law] fun _ => ℓ^2*e) ∧
    info O G ≠ ⊤ ∧ (info O G).toReal = -Real.log e/2 := by
  intro O F e
  dsimp only [F]
  clear F
  let D := r+(k-ℓ)^2+t*ℓ^2*r
  have hD : 0 < D := by unfold D; positivity
  have he : 0 < e := div_pos hr hD
  let m := fun p : ℝ × ℝ => ((k-ℓ-t*ℓ*r)*p.1 + Real.sqrt t*ℓ*r*p.2)/D
  let b := fun c : ℝ => (![c*r/D,-c*(k-ℓ)*Real.sqrt r/D,-c*Real.sqrt t*ℓ*r/D] : Space)
  have hO : Measurable O := by unfold O; rw [aux, receiver]; fun_prop
  have hm : Measurable m := by unfold m; fun_prop
  have err (c : ℝ) (z : Space) : c*(G z - m (O z)) = form (b c) z := by
    unfold m O b
    rw [expanded]
    simp only [U,W,T,G]
    field_simp
    unfold D
    linear_combination (-c*ℓ*r*(k*z 0 + Real.sqrt r*z 1)) * Real.sq_sqrt ht
  have hv (c : ℝ) : (∑ i, b c i * b c i) = c^2*e := by
    simp [b, Fin.sum_univ_three]
    change _ = c^2*(r/D)
    field_simp
    unfold D
    linear_combination c^2*(k-ℓ)^2 * Real.sq_sqrt hr.le +
      c^2*ℓ^2*r^2 * Real.sq_sqrt ht
  have hind (c : ℝ) : IndepFun O (form (b c)) law := by
    unfold O
    rw [aux, receiver]
    apply orthogonal_pair
    · simp [b, Fin.sum_univ_three]
      field_simp
      linear_combination (-(k-ℓ)*c) * Real.sq_sqrt hr.le
    · simp [b, Fin.sum_univ_three]
      field_simp
      linear_combination (-Real.sqrt t*(k-ℓ)*c) * Real.sq_sqrt hr.le
  have he1 : (fun z => G z - m (O z)) = form (b 1) := by
    funext z
    simpa only [one_mul] using err 1 z
  have hv1 : (∑ i, b 1 i * b 1 i) = e := by simpa using hv 1
  refine ⟨?_, ?_, ?_⟩
  · rw [state] at he1 ⊢
    exact residual_variance hO hm he1 (hind 1) hv1
  · have he2 : (fun z => T k r z - ((O z).1 + ℓ*m (O z))) = form (b ℓ) := by
      funext z
      rw [← err]
      change T k r z - (U k r ℓ z + ℓ*m (O z)) = _
      unfold U
      ring
    rw [signal] at he2 ⊢
    exact residual_variance (m := fun p => p.1 + ℓ*m p) hO (by fun_prop) he2 (hind ℓ) (hv ℓ)
  · have hG : law.map G = gaussianReal 0 (1 : ℝ).toNNReal := by
      rw [Real.toNNReal_one]; exact (coordLaw 0).map_eq
    have h := scalar_regression_information (P := law) hO (Y := G) (by unfold G; fun_prop) hm he
      zero_lt_one hG (by rw [he1]; exact form_map hv1) (by rw [he1]; exact hind 1)
    rw [one_div, Real.log_inv] at h
    exact h

open Lean in
run_cmd do
  for decl in #[``auxiliary_state_innovation, ``auxiliary_gaussian, ``state_information,
      ``receiver_information, ``signal_variance, ``posterior] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity.ComparisonLaw
