import InfoTheory.PaperProofs.QuantumBroadcastFrameDualitySupport.LiftAlt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Lean.Util.CollectAxioms

noncomputable section
namespace InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
open Matrix Real Set Filter Measured
open scoped Classical Matrix MatrixOrder ComplexOrder Topology ComplexConjugate
variable {U D G : Type} [Fintype U] [Fintype D] [DecidableEq U] [DecidableEq D]

lemma scaled_trace {V : Matrix D (Fin 2) ℂ} (h : Binary (Vᴴ * V))
    {a : ℝ} (ha : 1 < a) {s : ℝ} (hs : 0 ≤ s) :
    trPower a (weighted V (fun _ => s)) = s^a * ((1+c)^a + (1-c)^a) := by
  let W := Matrix.diagonal (fun _ : Fin 2 => (s:ℂ))
  let M := (Vᴴ * V) * W
  have ht : M.trace = (↑(s*(1+c)):ℂ) + ↑(s*(1-c)) := by
    simp [M,Matrix.trace,Matrix.diag,W,Matrix.mul_diagonal,Fin.sum_univ_two,h.1]; ring
  have hd : M.det = (↑(s*(1+c)):ℂ) * ↑(s*(1-c)) := by
    rw [← Complex.ofReal_mul,show s*(1+c)*(s*(1-c)) = (1/2)*s^2 by
      rw [show s*(1+c)*(s*(1-c)) = (1-c^2)*s^2 by ring,c_sq]; ring]
    simp only [M,W,Matrix.det_mul,Matrix.det_fin_two,h.1,h.2,Matrix.diagonal_apply_eq,
      Matrix.diagonal_apply_ne _ (show (0:Fin 2) ≠ 1 by decide),
      Matrix.diagonal_apply_ne _ (show (1:Fin 2) ≠ 0 by decide)]
    push_cast
    ring
  have hz : (fun z : ℂ => z.re ^ a) 0 = 0 := by
    simp [Real.zero_rpow (show a ≠ 0 by linarith)]
  have he := cycle (fun z : ℂ => z.re ^ a) hz (V * W) Vᴴ
  rw [← Matrix.mul_assoc,binary_roots M ht hd] at he
  change trPower a (weighted V (fun _ => s)) = _ at he
  rw [he]
  have hp := c_pos
  simp [Real.mul_rpow hs (show 0 ≤ 1+c by positivity),Real.mul_rpow hs (sub_nonneg.mpr c_lt.le)] <;> ring

lemma attains {V : Matrix D (Fin 2) ℂ} (h : Binary (Vᴴ * V))
    {a : ℝ} (ha : 1 < a) :
    ∃ r ∈ Renyi.unit (U:=Fin 2) a, trPower a (weighted V r) = cap a := by
  let s := (1/2:ℝ)^a⁻¹
  have hs : 0 ≤ s := by unfold s; positivity
  have he : s^a = 1/2 := Real.rpow_inv_rpow (by norm_num) (by linarith)
  exact ⟨fun _ => s,⟨fun _ => hs,by norm_num [Fin.sum_univ_two,he]⟩,
    by rw [scaled_trace h ha hs,he,cap]; ring⟩

def binaryRenyi (a x y : ℝ) := log (x^a + y^a) / log 2 / (1-a)

lemma transform_cap {a : ℝ} (ha : 1 < a) :
    transform a (cap a) =
      1 - binaryRenyi a (Real.cos (π/8)^2) (Real.sin (π/8)^2) := by
  have h₁ : cos (π/8)^2 = (1+c)/2 := by
    rw [Real.cos_pi_div_eight,div_pow,Real.sq_sqrt (by positivity),c]; ring
  have h₂ : sin (π/8)^2 = (1-c)/2 := by
    rw [Real.sin_pi_div_eight,div_pow,Real.sq_sqrt (by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]),c]; ring
  have hp := c_pos
  have hm := sub_pos.mpr c_lt
  have ht : 0 < (1+c)^a + (1-c)^a := by positivity
  rw [transform,cap,h₁,h₂,binaryRenyi,
    Real.div_rpow (by positivity) (by norm_num),Real.div_rpow hm.le (by norm_num),← add_div,
    Real.log_div ht.ne' (by norm_num),Real.log_div ht.ne' (by positivity),
    Real.log_rpow (by norm_num : (0:ℝ)<2)]
  have hl := Real.log_pos one_lt_two
  have ha' : a-1 ≠ 0 := by linarith
  have hne : 1-a ≠ 0 := by linarith
  field_simp
  ring

theorem binary [Fintype G] [Nonempty G] (V : G → Matrix D (Fin 2) ℂ)
    (hv : ∀ g, Binary ((V g)ᴴ * V g)) (hc : ALT) {a : ℝ} (ha : 1 < a) :
    gamma V a = 1 - binaryRenyi a (Real.cos (π/8)^2) (Real.sin (π/8)^2) := by
  obtain ⟨g⟩ := ‹Nonempty G›
  have h : IsGreatest (traces V a) (cap a) :=
    ⟨⟨g,attains (hv g) ha⟩,by
      rintro _ ⟨f,r,hr,rfl⟩
      exact upper hc (hv f) ha hr⟩
  exact (gamma_eq (fun f => (hv f).1) ha h).trans (transform_cap ha)

open Lean in
run_cmd do
  for n in #[``scaled_trace, ``attains, ``binaryRenyi, ``transform_cap, ``binary] do
    for ax in ← collectAxioms n do
      unless #[``propext,``Classical.choice,``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"

end InfoTheory.PaperProofs.QuantumBroadcastFrameDuality.Spectral.Lift
end
