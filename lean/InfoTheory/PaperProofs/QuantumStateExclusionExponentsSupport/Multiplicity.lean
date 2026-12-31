module

public import InfoTheory.PaperProofs.QuantumStateExclusionExponentsSupport.DirectSum

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.QuantumStateExclusionExponents

open Matrix Finset Real Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {n : ℕ} {β : ℝ}

abbrev schurIndex (n : ℕ) := Fin (n/2+1)
def lowerChoose (n k : ℕ) := if k = 0 then 0 else n.choose (k-1)
def multiplicity (n k : ℕ) := n.choose k - lowerChoose n k
def width (n k : ℕ) := n-2*k
abbrev spinCopies (n : ℕ) := Σ k : schurIndex n, Fin (multiplicity n k)
abbrev spinSpace (n : ℕ) (i : spinCopies n) := spinIndex (width n i.1)

def spinXMatrix (n : ℕ) : Op (spinIndex n) := Matrix.of fun i j =>
  if i.val+1 = j.val ∨ j.val+1 = i.val then
    ((√((max i.val j.val:ℕ)*(n+1-max i.val j.val:ℕ):ℝ)/2:ℝ):ℂ) else 0

def spinEnergy (n : ℕ) (β : ℝ) := (β:ℂ) • spinXMatrix n
def spinWeight (n : ℕ) (β : ℝ) := NormedSpace.exp (spinEnergy n β + spinEnergy n β)
def trineFactor (n : ℕ) (β : ℝ) := (√(1-tanh β^2)/2)^n
def noisyTrine (β : ℝ) (a : Fin 3) := rotate (phaseGate a) (polar (tanh β) (π/2))
def trineBlock (n : ℕ) (β : ℝ) (i : spinCopies n) : Fin 3 → Op (spinSpace n i) :=
  spinOrbit (spinWeight (width n i.1) β)

/-- Standard qubit Schur decomposition in embedding form. Keyl and
Werner (2001), §3.2–3.3, equations (11)–(14) and the dimension formula
following (14), after rotating the quantization axis. No optimization
or assumption about optimal measurements is part of this input. -/
structure TrineSchur (n : ℕ) (β : ℝ) where
  V : ∀ i, Matrix (Fin n → Fin 2) (spinSpace n i) ℂ
  left : ∀ i, (V i)ᴴ * V i = 1
  complete : ∑ i, V i * (V i)ᴴ = 1
  intertwine : ∀ i x, tensor n (noisyTrine β x) * V i =
    (trineFactor n β:ℂ) • (V i * trineBlock n β i x)

theorem spin_energy_hermitian (n : ℕ) (β : ℝ) : (spinEnergy n β).IsHermitian := by
  change (spinEnergy n β)ᴴ = spinEnergy n β
  ext i j
  simp only [spinEnergy,spinXMatrix,conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,
    of_apply,or_comm (a := j.val+1 = i.val),max_comm j.val i.val]
  split <;> simp

theorem spin_parity (j : ℕ) (β : ℝ) :
    1/3 ≤ spinValue (spinWeight (2*j) β) := by
  obtain ⟨M,hM,he⟩ := (spin_minimum (spinWeight (2*j) β)).1
  rw [← he]
  refine spin_lower hM.1 (spin_energy_hermitian _ _) ?_ hM.2
  intro i k
  contrapose!
  intro h
  simp [spinEnergy,spinXMatrix,h.1,h.2]

theorem trine_reduction (D : TrineSchur n β) :
    errorProb (noisyTrine β) thirds n = trineFactor n β *
      ∑ k : schurIndex n, (multiplicity n k:ℝ) * spinValue (spinWeight (width n k) β) := by
  have h := direct_sum_minimum D.left D.complete D.intertwine
    (by unfold trineFactor; positivity) thirds
    (fun i => spinValue (spinWeight (width n i.1) β))
    (fun _ => (spin_minimum _).2.1) (fun _ => (spin_minimum _).2.2)
  rw [errorProb,h]
  simp only [spinCopies,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end InfoTheory.PaperProofs.QuantumStateExclusionExponents
end
