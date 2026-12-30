import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.VariableChannels
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.MatrixSwitch

/-! # The three data channels of the multi-sender switch -/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi

variable {F A B E G : Type} [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] [Fintype G] [DecidableEq G]

def flagged (V : F → A → Matrix B E ℂ) (x : F × A) : Matrix (F × B) (F × E) ℂ :=
  Matrix.single x.1 x.1 (1 : ℂ) ⊗ₖ V x.1 x.2

def tag (i : F) (ρ : Matrix B B ℂ) := Matrix.single i i (1 : ℂ) ⊗ₖ ρ

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq E] in
lemma flagged_image (V : F → A → Matrix B E ℂ) (x y : F × A) :
    imageUnits (flagged V) x y =
      if x.1 = y.1 then tag x.1 (imageUnits (V x.1) x.2 y.2) else 0 := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  simp only [flagged,imageUnits,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  by_cases hij : i = j
  · subst j
    simp [tag]
  · simp [Matrix.single_mul_single_of_ne,hij]

omit [Fintype A] [DecidableEq A] [DecidableEq B] [Fintype E] [DecidableEq E] in
lemma flagged_comp (V : F → A → Matrix B E ℂ) (x y : F × A) :
    compUnits (flagged V) x y =
      if x.1 = y.1 then tag x.1 (compUnits (V x.1) x.2 y.2) else 0 := by
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  simp only [flagged,compUnits,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  by_cases hij : i = j
  · subst j
    simp [tag]
    ext a b
    simp [Matrix.single_apply,and_comm,Matrix.mul_apply,mul_comm]
  · simp [hij,Ne.symm hij]

omit [Fintype A] [DecidableEq B] [DecidableEq E] in
lemma flagged_iso (V : F → A → Matrix B E ℂ) (hv : ∀ i, Isometry (V i)) :
    Isometry (flagged V) := by
  intro x y
  change (imageUnits (flagged V) x y).trace = _
  rw [flagged_image]
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  by_cases hij : i = j
  · subst j
    simp [tag, Matrix.trace_kronecker, imageUnits, hv i a b]
  · simp [hij]

omit [DecidableEq B] [Fintype E] [DecidableEq E] [DecidableEq G] in
lemma through_tag (L : F → B → Matrix E G ℂ) (i : F) (ρ : Matrix B B ℂ) :
    through (imageUnits (flagged L)) (tag i ρ) = tag i (through (imageUnits (L i)) ρ) := by
  ext a b
  simp only [through_apply,Fintype.sum_prod_type,flagged_image,tag,
    Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, ite_and, ite_mul, zero_mul, one_mul]
  by_cases ha : i = a.1
  · subst i
    by_cases hb : a.1 = b.1 <;> simp [hb]
  · by_cases hb : i = b.1
    · subst i
      simp [ha]
    · simp [ha,hb]

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq E] [DecidableEq G] in
lemma flagged_degrades (V : F → A → Matrix B E ℂ) (L : F → B → Matrix E G ℂ)
    (hd : ∀ i, Degrades (V i) (L i)) : Degrades (flagged V) (flagged L) := by
  intro x y
  rw [flagged_image,flagged_comp]
  split
  · rw [through_tag,hd]
  · exact map_zero _

abbrev Bit := Fin 2
abbrev Mode := Fin 3

/-- Mode zero measures in the Bell basis. Mode one transmits the second
qubit. Mode two copies the computational basis. -/
def branch (k : Mode) (x : Bit × Bit) : Matrix Flag Flag ℂ :=
  Matrix.of fun b e =>
    if k = 0 then
      if b = e ∧ b.1 = x.1 + x.2 then
        if b.2 = 1 ∧ x.1 = 1 then -((Real.sqrt 2 : ℝ) : ℂ)⁻¹ else ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
      else 0
    else if k = 1 then
      if b = x ∧ e = (x.1,0) then 1 else 0
    else if b = x ∧ e = x then 1 else 0

def qubitAmp := Matrix.diagonal (fun _ : Bit => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹)
def qubit := reduced qubitAmp

def flat {H : Type} [DecidableEq H] (M : Matrix H H ℂ) (n : ℕ) :=
  FlatRanks (fun _ : Unit => M) (fun _ => n)

lemma entropy_flat {H : Type} [Fintype H] [DecidableEq H]
    {M : Matrix H H ℂ} {n : ℕ} (h : flat M n) : entropy M = log2 n := by
  simpa [average,negPLogP,log2] using FlatRanks.entropy_average h (fun _ => 1) (by simp)

def firstState (k : Mode) :=
  through (imageUnits (fixSender (exchange (reversed (branch k))) qubitAmp)) qubit
def secondState (k : Mode) :=
  through (imageUnits (fixSender (exchange (branch k)) qubitAmp)) qubit
def environment (k : Mode) := through (compUnits (branch k)) (qubit ⊗ₖ qubit)
def receiver (k : Mode) := through (imageUnits (branch k)) (qubit ⊗ₖ qubit)

/-- Finite identities for the three qubit channels only. -/
structure Data where
  L : Mode → Flag → Matrix Flag Flag ℂ
  p : ProbDist (Fin 4)
  U : Fin 4 → Matrix Bit Bit ℂ
  W : Mode → Fin 4 → Matrix Flag Flag ℂ
  Z : Mode → Fin 4 → Matrix Flag Flag ℂ
  hv : ∀ k, Isometry (branch k)
  hl : ∀ k, Isometry (L k)
  hd : ∀ k, Degrades (branch k) (L k)
  left : Family.Twirl branch qubit p U W
  right : Family.Twirl (fun k => reversed (branch k)) qubit p U Z
  r1 : ∀ k, flat (firstState k) (if k = 0 then 8 else if k = 1 then 2 else 4)
  r2 : ∀ k, flat (secondState k) (if k = 0 then 8 else 4)
  rb : ∀ k, flat (receiver k) 4
  re : ∀ k, flat (environment k) (if k = 1 then 2 else 4)
  e1 : ∀ k, forgetR (firstState k) = environment k
  e2 : ∀ k, forgetR (secondState k) = environment k

def ideal (k : Mode) : RateTriple :=
  if k = 0 then (1,1,0) else if k = 1 then (0,1,1) else (0,0,0)

lemma branch_value (h : Data) (k : Mode) : matrixTriple (branch k) qubit qubit = ideal k := by
  have he : reduced qubitAmp = qubit := rfl
  rw [matrixTriple,individual_as_cond _ _ _ _ h.left.state.1 he,
    individual_as_cond _ _ _ _ h.left.state.1 he,sumCut_eq_ci _ _ _ h.left.state.1]
  change (cond (firstState k),cond (secondState k),entropy (receiver k) - entropy (environment k)) = _
  rw [cond,cond,h.e1,h.e2,entropy_flat (h.r1 k),entropy_flat (h.r2 k),
    entropy_flat (h.rb k),entropy_flat (h.re k)]
  have hlog (n : ℕ) : log2 ((2:ℝ) ^ n) = n := by
    unfold log2
    rw [Real.log_pow,mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have h2 : log2 2 = 1 := by simpa using hlog 1
  have h4 : log2 4 = 2 := by convert hlog 2 using 1; norm_num
  have h8 : log2 8 = 3 := by convert hlog 3 using 1; norm_num
  fin_cases k <;> norm_num [ideal,h2,h4,h8]

variable {I : Type} [Fintype I] [DecidableEq I]

lemma mode_optimal (conc : ConditionalConcavity) (h : Data) (k : I → Mode)
    (ρ σ : Matrix (I → Bit) (I → Bit) ℂ) (hp : ρ ∈ densities (I → Bit))
    (hq : σ ∈ densities (I → Bit)) :
    matrixTriple (Family.joint (fun i => branch (k i))) ρ σ ≤ ∑ i, ideal (k i) := by
  have hl : Family.Twirl (fun i => branch (k i)) qubit h.p h.U (fun i => h.W (k i)) :=
    ⟨h.left.state,h.left.unitary,fun i => h.left.env_unitary (k i),
      fun i => h.left.covariance (k i),h.left.design⟩
  have hr : Family.Twirl (fun i => reversed (branch (k i))) qubit h.p h.U (fun i => h.Z (k i)) :=
    ⟨h.right.state,h.right.unitary,fun i => h.right.env_unitary (k i),
      fun i => h.right.covariance (k i),h.right.design⟩
  simp_rw [← branch_value h]
  exact Family.optimal hl hr conc (fun i => h.L (k i)) (fun i => h.hv (k i))
    (fun i => h.hl (k i)) (fun i => h.hd (k i)) ρ σ hp hq

lemma mode_attained (h : Data) (k : I → Mode) :
    matrixTriple (Family.joint (fun i => branch (k i))) (tensor (fun _ => qubit))
      (tensor (fun _ => qubit)) = ∑ i, ideal (k i) := by
  rw [Family.matrixTriple_add _ (fun i => h.hv (k i)) _ _
    (fun _ => h.left.state) (fun _ => h.left.state)]
  simp_rw [branch_value h]

variable {m n : ℕ}

def mode (s : Fin m → Bit) : Mode :=
  if s = (fun _ => 0) then 0 else if s = (fun _ => 1) then 1 else 2

def channel (m : ℕ) := flagged (fun s : Fin m → Bit => branch (mode s))

theorem m_degrades (h : Data) (m : ℕ) :
    Isometry (channel m) ∧ ∃ L : ((Fin m → Bit) × Flag) →
      Matrix ((Fin m → Bit) × Flag) ((Fin m → Bit) × Flag) ℂ,
      Isometry L ∧ Degrades (channel m) L :=
  ⟨flagged_iso _ (fun _ => h.hv _),flagged (fun s => h.L (mode s)),
    flagged_iso _ (fun _ => h.hl _),flagged_degrades _ _ (fun _ => h.hd _)⟩

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Multi
