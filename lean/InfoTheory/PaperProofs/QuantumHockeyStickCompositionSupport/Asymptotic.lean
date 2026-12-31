module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.Powers
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.RankLimit

@[expose] public section

/-! Sharp universal Petz, integral-overlap, Rényi and fidelity bounds. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Testing
open MeasureTheory Qubit Slope
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Experiment ι} {g δ s : ℝ}

def benchmark (g δ s : ℝ) := (1-δ)/(1+g)*(g^s+g^(1-s))

theorem benchmark_pos (hg : 1 ≤ g) (hu : δ < 1) (s : ℝ) : 0 < benchmark g δ s := by
  have hx := sub_pos.mpr hu
  have hy : 0 < g := by linarith
  unfold benchmark
  positivity

theorem commuting_overlap (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1) (hs : 0 < s) (ht : s < 1) :
    HT (commuting g δ).r (commuting g δ).s s = benchmark g δ s ∧
    Petz (commuting g δ).r (commuting g δ).s s = benchmark g δ s := by
  have hg' : 0 < g := by linarith
  have hx := sub_pos.mpr hu
  have hp (i : Fin 4) : 0 ≤ canon g δ i := by fin_cases i <;> simp [canon] <;> positivity
  have hq : ∀ i : Fin 4, 0 ≤ canon g δ i.rev := fun i => hp i.rev
  change HT (lawDiag _) (lawDiag _) s = _ ∧ Petz (lawDiag _) (lawDiag _) s = _
  rw [diagonal_HT hp hq hs ht,diagonal_Petz hp hq,and_self]
  have hc : 0 < (1-δ)/(1+g) := by positivity
  have he := Real.rpow_add hc s (1-s)
  rw [show s+(1-s)=1 by ring,Real.rpow_one] at he
  norm_num [canon,benchmark,Fin.sum_univ_four,Fin.rev,Real.zero_rpow hs.ne',
    Real.zero_rpow (sub_pos.mpr ht).ne',Real.mul_rpow hg'.le hc.le]
  linear_combination -(g^s+g^(1-s))*he

theorem minimum_lower (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1)
    {t : ℝ} (ht : 0 < t) :
    minimum (commuting g δ).r ((t : ℂ) • (commuting g δ).s) ≤ minimum X.r ((t : ℂ) • X.s) := by
  have hc := commuting_local hg hd hu
  have hj : (X.r-(t : ℂ) • X.s).IsHermitian :=
    h.1.1.1.isHermitian.sub (h.1.2.1.smul (show (0 : ℂ) ≤ t by exact_mod_cast ht.le)).isHermitian
  obtain ⟨T,hT,hv⟩ := (eig hj).optimal.2
  have hk := weighted_upper h hg hd hu.le zero_le_one ht.le hT
  rw [← curve_exact hg hd hu.le zero_le_one ht.le] at hk
  simp only [pairing,H,Complex.ofReal_one,one_smul,hv,classical,one_mul] at hk
  have hj' : ((commuting g δ).r-(t : ℂ) • (commuting g δ).s).IsHermitian :=
    hc.1.1.1.isHermitian.sub (hc.1.2.1.smul (show (0 : ℂ) ≤ t by exact_mod_cast ht.le)).isHermitian
  rw [minimum,minimum,hc.1.1.2,h.1.1.2,(eig hj').optimal.unique
    (diagonal_score (canon g δ) (fun i => canon g δ i.rev) t)]
  exact sub_le_sub_left hk _

theorem sharp_privacy (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1)
    (hs : 0 < s) (ht : s < 1) : benchmark g δ s ≤ HT X.r X.s s := by
  have hc := commuting_local hg hd hu
  rw [← (commuting_overlap hg hd hu hs ht).1]
  apply integral_mono_ae (ht_integrable hc.1.1.1 hc.1.2.1 hs ht) (ht_integrable h.1.1.1 h.1.2.1 hs ht)
  filter_upwards [ae_ray] with t he
  have h' := sub_pos.mpr ht
  exact mul_le_mul_of_nonneg_left (minimum_lower h hg hd hu he) (by unfold density;positivity)

theorem sharp_petz (alt : ALT ι) (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1)
    (hs : 0 < s) (ht : s < 1) : benchmark g δ s ≤ Petz X.r X.s s :=
  (sharp_privacy h hg hd hu hs ht).trans (ht_ceiling alt h.1.1.1 h.1.2.1 hs ht)

theorem renyi (alt : ALT ι) (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1)
    (hs : 0 < s) (ht : s < 1) :
    Real.log (Petz X.r X.s s)/(s-1) ≤ Real.log (Petz (commuting g δ).r (commuting g δ).s s)/(s-1) := by
  rw [(commuting_overlap hg hd hu hs ht).2]
  exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr ht.le)
    (Real.log_le_log (benchmark_pos hg hu _) (sharp_petz alt h hg hd hu hs ht))

theorem half_power {A : Op ι} (ha : A.PosSemidef) : power A (1/2) = CFC.sqrt A := by
  let V : Op ι := ha.isHermitian.eigenvectorUnitary
  let p := ha.isHermitian.eigenvalues
  have h : Eig A V p := eig ha.isHermitian
  let f := fun i => p i ^ (1/2 : ℝ)
  have hf : ∀ i, 0 ≤ f i := fun i => Real.rpow_nonneg (ha.eigenvalues_nonneg i) _
  have hh : lawDiag f*lawDiag f=lawDiag p := by
    rw [lawDiag,lawDiag,diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by unfold f; rw [← Real.rpow_add_of_nonneg (ha.eigenvalues_nonneg i)
      (by norm_num) (by norm_num),show (1/2 : ℝ)+1/2=1 by norm_num,Real.rpow_one])
  rw [h.power_eq ha]
  symm
  apply CFC.sqrt_unique _ ((law_psd hf).mul_mul_conjTranspose_same V).nonneg
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ V,h.vu,mul_one,
    Matrix.mul_assoc V (lawDiag _),hh,h.rep]

def fidelity (A B : Op ι) := (CFC.sqrt (CFC.sqrt B*A*CFC.sqrt B)).trace.re

theorem sharp_fidelity (alt : ALT ι) (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1) :
    2*(1-δ)*Real.sqrt g/(1+g) ≤ Petz X.r X.s (1/2) ∧ Petz X.r X.s (1/2) ≤ fidelity X.r X.s := by
  have hh : (1:ℝ)-1/2=1/2 := by norm_num
  constructor
  · apply le_trans _ (sharp_petz alt h hg hd hu (by norm_num : (0:ℝ)<1/2) (by norm_num))
    rw [benchmark,hh,Real.sqrt_eq_rpow]
    exact le_of_eq (by ring)
  have hs : (CFC.sqrt X.s)ᴴ=CFC.sqrt X.s := (CFC.sqrt_nonneg X.s).isSelfAdjoint
  have hp := h.1.1.1.mul_mul_conjTranspose_same (CFC.sqrt X.s)
  rw [hs] at hp
  rw [fidelity,← half_power hp,Petz,hh]
  exact alt h.1.1.1 h.1.2.1 (by norm_num) (by norm_num)

theorem diagonal_fidelity {p q : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    fidelity (lawDiag p) (lawDiag q) = Petz (lawDiag p) (lawDiag q) (1/2) := by
  let A := CFC.sqrt (lawDiag p)
  let B := CFC.sqrt (lawDiag q)
  have ha : A=lawDiag (fun i => p i ^ (1/2 : ℝ)) := by
    rw [show A = _ from (half_power (law_psd hp)).symm,(diag_eig p).power_eq (law_psd hp)]
    simp
  have hb : B=lawDiag (fun i => q i ^ (1/2 : ℝ)) := by
    rw [show B = _ from (half_power (law_psd hq)).symm,(diag_eig q).power_eq (law_psd hq)]
    simp
  have hc : A*B=B*A := by
    rw [ha,hb,lawDiag,lawDiag,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    rw [mul_comm]
  have hd : (A*B).PosSemidef := by
    rw [ha,hb,lawDiag,lawDiag,diagonal_mul_diagonal]
    apply PosSemidef.diagonal
    intro i
    exact mul_nonneg (Complex.le_def.mpr ⟨Real.rpow_nonneg (hp i) _, rfl⟩)
      (Complex.le_def.mpr ⟨Real.rpow_nonneg (hq i) _, rfl⟩)
  have he : A*A=lawDiag p := CFC.sqrt_mul_sqrt_self _ (law_psd hp).nonneg
  have hf : A*B*(A*B)=B*lawDiag p*B := by
    calc
      _ = B*A*(A*B) := congrArg (fun M => M*(A*B)) hc
      _ = _ := by rw [← Matrix.mul_assoc,Matrix.mul_assoc B A A,he]
  rw [fidelity,Petz,show (1:ℝ)-1/2=1/2 by norm_num,half_power (law_psd hp),half_power (law_psd hq)]
  exact congrArg (fun M : Op ι => M.trace.re) (CFC.sqrt_unique hf hd.nonneg)

theorem fidelity_witness (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1) :
    Admissible (commuting g δ) g δ ∧
    fidelity (commuting g δ).r (commuting g δ).s = 2*(1-δ)*Real.sqrt g/(1+g) := by
  have hg' : 0 < g := by linarith
  have hx := sub_pos.mpr hu
  have hp (i : Fin 4) : 0 ≤ canon g δ i := by fin_cases i <;> simp [canon] <;> positivity
  refine ⟨commuting_local hg hd hu,?_⟩
  apply (diagonal_fidelity hp (fun i => hp i.rev)).trans
  apply (commuting_overlap hg hd hu (by norm_num : (0:ℝ)<1/2) (by norm_num)).2.trans
  rw [benchmark,show (1:ℝ)-1/2=1/2 by norm_num,Real.sqrt_eq_rpow]
  ring

end Testing

open Lean in
run_cmd do
  for n in #[``Testing.sharp_privacy, ``Testing.sharp_petz, ``Testing.renyi, ``Testing.sharp_fidelity, ``Testing.fidelity_witness] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Fixed-pair comparison at every real threshold rate and the exact zero-rate value. -/
noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Testing
open Filter Topology Slope
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Experiment ι} {g δ : ℝ}

def rate (X : Experiment ι) (r : ℝ) (k : ℕ) :=
  -Real.log (minimum (tensor k X.r) ((Real.exp (k*r) : ℂ) • tensor k X.s))/(k : ℝ)

theorem complement (h : X.Valid) (k : ℕ) (r : ℝ) :
    ∃ y, Optimum (tensor k X.r - (Real.exp (k*r) : ℂ) • tensor k X.s) y ∧
      rate X r k = -Real.log (1-y)/(k : ℝ) := by
  have hh := (tensor_psd k h.1.1).isHermitian.sub
    ((tensor_psd k h.2.1).smul (show (0 : ℂ) ≤ Real.exp (k*r) by
      exact_mod_cast (Real.exp_pos _).le)).isHermitian
  exact ⟨_,(eig hh).optimal,by rw [rate,minimum,tensor_trace,h.1.2,one_pow,Complex.one_re]⟩

def dual (X : Experiment ι) (r : ℝ) :=
  {y : ℝ | ∃ s : ℝ, 0 < s ∧ s < 1 ∧ y = -Real.log (Petz X.r X.s s) - (1-s)*r}

/-- Published i.i.d. mixed-error formula of Hiai, Mosonyi and Ogawa,
Corollary 3.3, after multiplying the cost by exp(k r). -/
def ProductLimit (ι : Type) [Fintype ι] [DecidableEq ι] : Prop :=
  ∀ (X : Experiment ι), X.Valid → 0 < Petz X.r X.s (1/2) → ∀ r : ℝ,
    ∃ a, Tendsto (rate X r) atTop (𝓝 a) ∧ IsLUB (dual X r) a

theorem fixed_pair (alt : ALT ι) (law : ProductLimit ι) (classLaw : ProductLimit (Fin 4))
    (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1) (r : ℝ) :
    ∃ a b, Tendsto (rate X r) atTop (𝓝 a) ∧
      Tendsto (rate (commuting g δ) r) atTop (𝓝 b) ∧ a ≤ b := by
  have hc := commuting_local hg hd hu
  have hx := lt_of_lt_of_le (benchmark_pos hg hu _) (sharp_petz alt h hg hd hu
    (by norm_num : (0:ℝ)<1/2) (by norm_num))
  have hy : 0 < Petz (commuting g δ).r (commuting g δ).s (1/2) := by
    rw [(commuting_overlap hg hd hu (by norm_num : (0:ℝ)<1/2) (by norm_num)).2]
    exact benchmark_pos hg hu _
  obtain ⟨a,ha,ha'⟩ := law X h.1 hx r
  obtain ⟨b,hb,hb'⟩ := classLaw _ hc.1 hy r
  refine ⟨a,b,ha,hb,ha'.2 ?_⟩
  rintro y ⟨s,hs,ht,rfl⟩
  refine le_trans ?_ (hb'.1 ⟨s,hs,ht,rfl⟩)
  rw [(commuting_overlap hg hd hu hs ht).2]
  exact sub_le_sub (neg_le_neg (Real.log_le_log (benchmark_pos hg hu _) (sharp_petz alt h hg hd hu hs ht))) le_rfl

theorem zero_rate (classLaw : ProductLimit (Fin 4))
    (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1) :
    Tendsto (rate (commuting g δ) 0) atTop (𝓝 (-Real.log (2*(1-δ)*Real.sqrt g/(1+g)))) := by
  have hx : (0:ℝ) < 1/2 := by norm_num
  have hy : (1:ℝ)/2 < 1 := by norm_num
  have hc := commuting_local hg hd hu
  have hp := (commuting_overlap hg hd hu hx hy).2
  have he : benchmark g δ (1/2) = 2*(1-δ)*Real.sqrt g/(1+g) := by
    rw [benchmark,show (1:ℝ)-1/2=1/2 by norm_num,Real.sqrt_eq_rpow]
    ring
  have ht := (benchmark_pos hg hu (1/2)).trans_eq hp.symm
  obtain ⟨b,hb,hb'⟩ := classLaw _ hc.1 ht 0
  rw [← he]
  suffices b = -Real.log (benchmark g δ (1/2)) by rwa [← this]
  refine le_antisymm (hb'.2 ?_) (hb'.1 ⟨1/2,hx,hy,by rw [hp,mul_zero,sub_zero]⟩)
  rintro y ⟨s,hs,hs',rfl⟩
  rw [(commuting_overlap hg hd hu hs hs').2,mul_zero,sub_zero]
  apply neg_le_neg
  apply Real.log_le_log (benchmark_pos hg hu _)
  have hg' : 0 < g := by linarith
  have hh := sub_pos.mpr hu
  rw [benchmark,benchmark,show (1:ℝ)-1/2=1/2 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h1 := Real.rpow_add hg' s (1-s)
  rw [show s+(1-s)=1 by ring,Real.rpow_one] at h1
  rw [← Real.sqrt_eq_rpow]
  have h2 := Real.sq_sqrt hg'.le
  nlinarith [sq_nonneg (g^s-g^(1-s)),Real.rpow_pos_of_pos hg' s,Real.rpow_pos_of_pos hg' (1-s)]
end Testing

open Lean in
run_cmd do
  for n in #[``Testing.fixed_pair, ``Testing.zero_rate, ``Testing.complement] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
