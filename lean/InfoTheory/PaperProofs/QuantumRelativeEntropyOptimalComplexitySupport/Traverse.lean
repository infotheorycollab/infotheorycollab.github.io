import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Price
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.BoostedSensors
/-! Compile the geometric rounds as a finite tree of physical trials. -/
noncomputable section
open Matrix Finset Real InfoTheory
open scoped Matrix MatrixOrder ComplexOrder Classical
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Geometric
open LinearizationAlg Batch
open InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff
variable {r : ℕ} {E : Type} [Fintype E] [DecidableEq E]
  {j : Fin r × E} {i k n m : ℕ} {η δ : ℝ}
local notation "M" => Mat r

lemma diagonalize (A : M) (h : A.IsHermitian) :
    ∃ W : M, Wᴴ*W=1 ∧ pinching (Wᴴ*A*W)=Wᴴ*A*W := by
  let W : M := h.eigenvectorUnitary
  have hw : Wᴴ*W=1 := hermitian_eigenvector_unitary_left h
  refine ⟨W,hw,?_⟩
  have he : A=W*Matrix.diagonal (Complex.ofReal ∘ h.eigenvalues)*Wᴴ := by
    simpa [W,Matrix.star_eq_conjTranspose] using h.spectral_theorem
  rw [he,← Matrix.mul_assoc,← Matrix.mul_assoc,hw,Matrix.one_mul,Matrix.mul_assoc,hw,
    Matrix.mul_one]
  simp [pinching]

def doneBefore (ρ : DensityMatrix r) (V H : ℕ → M) (i : ℕ) :=
  ∀ t < i, (V t)ᴴ*V t=1 ∧ (H t).IsHermitian ∧
    (r:ℝ)^2*(4*resolution r t)^2 ≤ scale t/10000 ∧
    Entry (weights ((V t)ᴴ*ρ.mat*V t)) ((V t)ᴴ*(H t-ρ.mat)*V t) (4*resolution r t) ∧
    pinching ((V (t+1))ᴴ*H t*V (t+1))=(V (t+1))ᴴ*H t*V (t+1)

lemma advance (hr : 1 ≤ (r:ℝ)) (V H : ℕ → M) (hv : (V i)ᴴ*V i=1) (h₀ : V 0=1)
    (f : index r → ℝ) :
    ∃ V' H' : ℕ → M, V' 0=1 ∧ (V' (i+1))ᴴ*V' (i+1)=1 ∧
      ∀ ρ : DensityMatrix r, doneBefore ρ V H i →
      (∀ l, RankTwo.good (InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.prob
        ρ (sensors hv l)) (resolution r i) (f l)) →
      doneBefore ρ V' H' (i+1) := by
  let A := estimate (V i) f
  have ha : A.IsHermitian := by
    unfold A estimate
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      (hermitian f).eq,Matrix.mul_assoc]
  obtain ⟨W,hw,hw'⟩ := diagonalize A ha
  let V' (t : ℕ) := if t=i+1 then W else V t
  let H' (t : ℕ) := if t=i then A else H t
  refine ⟨V',H',by simp [V',h₀],by simpa [V'] using hw,?_⟩
  intro ρ hprev htest t ht
  by_cases he : t=i
  · subst t
    simp only [V',H',show i ≠ i+1 by omega,↓reduceIte]
    exact ⟨hv,ha,(calibrated hr i).2,estimate_entry hv ρ f (calibrated hr i).1 htest,hw'⟩
  simpa [V',H',he,show t ≠ i+1 by omega] using hprev t (by omega)

def goal (ρ : DensityMatrix r) (η : ℝ) : Event r := fun σ => 1-rootFidelity σ ρ ≤ η

lemma report (hr : 1 ≤ (r:ℝ)) (V H : ℕ → M) (h₀ : V 0=1)
    (he : 0 < η) (ht : r*scale n ≤ min η (1/2)/16) :
    ∃ σ : DensityMatrix r, ∀ ρ : DensityMatrix r, doneBefore ρ V H (n+1) → goal ρ η σ := by
  by_cases h : ∃ ρ, doneBefore ρ V H (n+1)
  · obtain ⟨ρ,hρ⟩ := h
    have aux (τ : DensityMatrix r) (hτ : doneBefore τ V H (n+1)) :=
      finish τ hr V H (fun t => 4*resolution r t) h₀ (fun l hl => hτ l (by omega)) he ht
    obtain ⟨σ,hs,_⟩ := aux ρ hρ
    refine ⟨σ,?_⟩
    intro τ hτ
    obtain ⟨ω,hw,hω⟩ := aux τ hτ
    have heq : σ=ω := by cases σ;cases ω;congr 1;exact hs.trans hw.symm
    rw [heq];exact hω
  have hr' : 0 < r := by exact_mod_cast (show (1:ℝ) ≤ r from hr)
  let a := ((r:ℂ)⁻¹) • (1:M)
  have ha : a.PosSemidef := Matrix.PosSemidef.one.smul (by positivity)
  have ha' : a.trace=1 := by
    simp [a,trace_smul,trace_one,inv_mul_cancel₀,hr'.ne']
  exact ⟨⟨a,ha,ha'⟩,fun ρ hρ => False.elim (h ⟨ρ,hρ⟩)⟩

def loss (δ : ℝ) (n : ℕ) := δ*(1-1/2^n)

lemma loss_bound (hd : 0 < δ) (n : ℕ) : loss δ n ∈ Set.Icc (0:ℝ) δ := by
  have hh : 1/(2:ℝ)^n ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  unfold loss
  have hh₁ : (0:ℝ) < 1/2^n := by positivity
  exact ⟨mul_nonneg hd.le (by linarith),mul_le_of_le_one_right hd.le (by linarith)⟩

lemma extend_success {I : Type} [Fintype I] (hd : 0 < δ) (hd' : δ ≤ 1)
    (n : ℕ) (p f : I → ℝ) (good : I → Prop)
    (hp : ∀ y, 0 ≤ p y) (hf : ∀ y, 0 ≤ f y)
    (hgood : 1-δ/2^(n+1) ≤ ∑ y, if good y then p y else 0)
    (hnext : ∀ y, good y → 1-loss δ n ≤ f y) :
    1-loss δ (n+1) ≤ ∑ y, p y * f y := by
  have ht := loss_bound hd n
  have he : loss δ (n+1)=loss δ n+δ/2^(n+1) := by
    unfold loss
    rw [pow_succ]
    field_simp
    ring
  have h := mul_le_mul_of_nonneg_right hgood (sub_nonneg.mpr (ht.2.trans hd'))
  refine le_trans (b:=(1-δ/2^(n+1))*(1-loss δ n)) ?_ (h.trans ?_)
  · rw [he]
    linarith [mul_nonneg (show 0 ≤ δ/2^(n+1) by positivity) ht.1]
  rw [Finset.sum_mul]
  refine sum_le_sum fun y _ => ?_
  split
  · next hy => exact mul_le_mul_of_nonneg_left (hnext y hy) (hp y)
  rw [zero_mul];exact mul_nonneg (hp y) (hf y)

theorem traverse (hr : 1 ≤ (r:ℝ)) (he : 0 < η) (hd : 0 < δ) (hd' : δ ≤ 1)
    (T : ∀ i P, EffectTrial j P (resolution r i) (price r i))
    (n i : ℕ) (V H : ℕ → M) (h₀ : V 0=1) (hv : (V i)ᴴ*V i=1)
    (ht : r*scale (i+n) ≤ min η (1/2)/16) :
    ∃ F : Strategy j, Adaptive j (bill r (boostBase r δ) i n) F ∧
      ∀ u : Oracle r E j, doneBefore u.state V H i → 1-loss δ (n+1) ≤ F u (goal u.state η) := by
  let b := boostBase r δ
  have step (m i : ℕ) (V H : ℕ → M) (h₀ : V 0=1) (hv : (V i)ᴴ*V i=1)
      (tail : ℕ)
      (cont : ∀ V' H' : ℕ → M, V' 0=1 → (V' (i+1))ᴴ*V' (i+1)=1 →
        ∃ F : Strategy j, Adaptive j tail F ∧
          ∀ u : Oracle r E j, doneBefore u.state V' H' (i+1) → 1-loss δ m ≤ F u (goal u.state η)) :
      ∃ F : Strategy j, Adaptive j (times r b i m+tail) F ∧
        ∀ u : Oracle r E j, doneBefore u.state V H i → 1-loss δ (m+1) ≤ F u (goal u.state η) := by
    let a : experiments j := fun l => (T i (sensors hv l)).ticket
    let Y := Outcomes a (repetitions b m)
    have next (y : Y) : ∃ G : Strategy j, Adaptive j tail G ∧
        ∀ u : Oracle r E j, doneBefore u.state V H i → valid hv a (resolution r i) u y →
          1-loss δ m ≤ G u (goal u.state η) := by
      obtain ⟨V',H',h₁,h₂,ha⟩ := advance hr V H hv h₀ (data a y)
      obtain ⟨G,hG,hG'⟩ := cont V' H' h₁ h₂
      exact ⟨G,hG,fun u hprev hy => hG' u (ha u.state hprev hy)⟩
    choose G hG hG' using next
    refine ⟨_,Adaptive.node (b:=price r i) a G (fun l => (T i _).circuit)
      (fun l => (T i _).cost) (fun l => (T i _).pos) (fun l => (T i _).norm) hG,?_⟩
    intro u hprev
    have hg := boost hv (T i) u (repetitions_bound r δ m)
    exact extend_success hd hd' m _ _ (valid hv a (resolution r i) u)
      (fun y => prod_nonneg fun l _ => prod_nonneg fun z _ => (T i (sensors hv l)).pos _ _)
      (fun y => adaptive_nonneg (hG y) _ _)
      ((sub_le_sub_left (failure_round hr hd m) _).trans hg)
      (fun y => hG' y u hprev)
  induction n generalizing i V H with
  | zero =>
    rw [bill,← Nat.add_zero (times _ _ _ _)]
    apply step 0 i V H h₀ hv 0
    intro V' H' h₀' _
    obtain ⟨σ,hσ⟩ := report hr V' H' h₀' he ht
    refine ⟨_,Adaptive.done σ,?_⟩
    intro u hu
    simp [hσ u.state hu,loss]
  | succ n ih =>
    rw [bill]
    apply step (n+1) i V H h₀ hv
    intro V' H' h₀' hv'
    exact ih (i+1) V' H' h₀' hv' (by rwa [show i+1+n=i+n.succ by omega])

lemma stop (hr : 1 ≤ (r:ℝ)) (he : 0 < η) (hu : η ≤ 1) :
    ∃ n : ℕ, r*scale n ≤ min η (1/2)/16 ∧ (2:ℝ)^n ≤ 12*√(r/η) := by
  let t := min η (1/2)
  have ht : 0 < t := lt_min he (by norm_num)
  have hl : η ≤ 2*t := by
    unfold t
    rcases le_total η (1/2) with h|h <;>
      [rw [min_eq_left h];rw [min_eq_right h]] <;> linarith
  have hpos : 0 < (r:ℝ) := by linarith
  have hex : ∃ n : ℕ, 32*r/η < (4:ℝ)^n := pow_unbounded_of_one_lt _ (by norm_num)
  let n := Nat.find hex
  have hn : 32*r/η < (4:ℝ)^n := Nat.find_spec hex
  refine ⟨n,?_,?_⟩
  · unfold scale
    rw [div_pow,one_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    have hh := (div_lt_iff₀ he).mp hn
    have hv := mul_le_mul_of_nonneg_left hl (show 0 ≤ (4:ℝ)^n by positivity)
    unfold t at *
    linarith
  rw [← sq_le_sq₀ (by positivity) (by positivity),mul_pow,sq_sqrt (by positivity),
    ← pow_mul,mul_comm n,pow_mul,show (2:ℝ)^2=4 by norm_num]
  have hv : 1 ≤ (r:ℝ)/η := (le_div_iff₀ he).mpr (by linarith)
  cases hn' : n with
  | zero => rw [pow_zero];linarith
  | succ l =>
    have hh : ¬32*r/η < (4:ℝ)^l := Nat.find_min hex (by change l<n;omega)
    rw [pow_succ]
    rw [mul_div_assoc] at hh
    linarith

theorem four_projector (hr : 1 ≤ (r:ℝ)) (he : 0 < η) (hu : η ≤ 1) (hd : 0 < δ) (hd' : δ ≤ 1)
    (T : ∀ i P, EffectTrial j P (resolution r i) (price r i)) :
    ∃ (q : ℕ) (F : Strategy j), Adaptive j q F ∧
      (q:ℝ) ≤ 1920000*r^3*√(r/η)*(4*boostBase r δ+38) ∧
      ∀ u, 1-δ ≤ F u (goal u.state η) := by
  obtain ⟨n,hn,hn'⟩ := stop hr he hu
  obtain ⟨F,hF,hF'⟩ := traverse hr he hd hd' T n 0 (fun _ => 1) (fun _ => 0) rfl
    (by simp) (by simpa using hn)
  refine ⟨_,F,hF,?_,fun u => (sub_le_sub_left (loss_bound hd (n+1)).2 _).trans
    (hF' u (fun t ht => by omega))⟩
  have hb : bill r (boostBase r δ) 0 n ≤ 160000*r^3*2^n*(4*boostBase r δ+38) := by
    simpa using (Nat.le_add_right _ _).trans_eq (bill_bound r (boostBase r δ) 0 n)
  have hh : (bill r (boostBase r δ) 0 n:ℝ) ≤
      160000*r^3*(2:ℝ)^n*(4*boostBase r δ+38) := by exact_mod_cast hb
  refine hh.trans ?_
  calc
    _ ≤ 160000*r^3*(12*√(r/η))*(4*boostBase r δ+38) := by gcongr
    _ = _ := by ring
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Geometric
