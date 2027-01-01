import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.BasisAlignment
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Hellinger

/-! Deterministic analysis of the four-projector geometric schedule. -/
noncomputable section
open Matrix Finset Real InfoTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Geometric
variable {r : ℕ} {α γ : ℝ} {E : Mat r} {s : Fin r → ℝ}
local notation "M" => Mat r

def diag (d : Fin r → ℝ) : M := Matrix.diagonal (fun i => (d i:ℂ))

def Entry (s : Fin r → ℝ) (E : M) (γ : ℝ) :=
  ∀ i j, ‖E i j‖^2 ≤ 4*γ^2*(s i+s j)+4*γ^4

lemma weighted_entry (hs : ∀ i, 0 ≤ s i) (ha : 0 < α)
    (hg : (r:ℝ)^2*γ^2 ≤ α/10000) (hr : 1 ≤ (r:ℝ)) (he : Entry s E γ)
    (i j : Fin r) :
    (24*r*‖E i j‖)^2 ≤ (s i+α)*(s j+α) := by
  have h1 : γ^2 ≤ α/10000 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (r:ℝ)^2 by nlinarith) (sq_nonneg γ)]
  have hu := mul_le_mul_of_nonneg_left (he i j) (sq_nonneg (r:ℝ))
  have hv := mul_le_mul_of_nonneg_right hg (add_nonneg (hs i) (hs j))
  have hw := mul_le_mul hg h1 (sq_nonneg γ) (by positivity)
  nlinarith only [hu,hv,hw,mul_nonneg (hs i) (hs j),mul_nonneg (hs i) ha.le,
    mul_nonneg (hs j) ha.le,sq_nonneg α]

lemma small_form (d : Fin r → ℝ) (hd : ∀ i, 0 < d i) (hr : 1 ≤ (r:ℝ))
    (he : ∀ i j, (24*r*‖E i j‖)^2 ≤ d i*d j) (x : Fin r → ℂ) :
    24*(star x ⬝ᵥ E *ᵥ x).re ≤ (star x ⬝ᵥ diag d *ᵥ x).re := by
  let q (i : Fin r) := d i*‖x i‖^2
  have hp (i) : 0 ≤ q i := mul_nonneg (hd i).le (sq_nonneg _)
  have hu (i j) : 48*r*(star (x i)*(E i j*x j)).re ≤ q i+q j := by
    apply (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by positivity : 0 ≤ 48*(r:ℝ))).trans
    rw [norm_mul,norm_mul,norm_star]
    apply (sq_le_sq₀ (by positivity) (add_nonneg (hp i) (hp j))).mp
    have ht := mul_le_mul_of_nonneg_right (he i j) (sq_nonneg (‖x i‖*‖x j‖))
    have hm := sq_nonneg (q i-q j)
    unfold q at *
    linarith only [ht,hm]
  have hq : (star x ⬝ᵥ diag d *ᵥ x).re = ∑ i, q i := by
    simp only [diag, dotProduct,Matrix.mulVec_diagonal,Pi.star_apply,Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_left_comm,Complex.re_ofReal_mul,Complex.star_def,Complex.conj_mul',
      ← Complex.ofReal_pow,Complex.ofReal_re]
  rw [hq]
  have ht := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => hu i j
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at ht
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum,Complex.re_sum]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(r:ℝ) by positivity)
  simp only [← Finset.mul_sum]
  linarith only [ht]

lemma small_order (d : Fin r → ℝ) (hd : ∀ i, 0 < d i) (hr : 1 ≤ (r:ℝ))
    (hE : E.IsHermitian) (he : ∀ i j, (24*r*‖E i j‖)^2 ≤ d i*d j) :
    E ≤ (1/24:ℝ) • diag d := by
  have hh : ((1/24:ℝ) • diag d - E).IsHermitian := by
    have hD : (diag d).PosDef := Matrix.PosDef.diagonal fun i => Complex.zero_lt_real.mpr (hd i)
    exact (hD.isHermitian.smul (by simp : IsSelfAdjoint (1/24:ℝ))).sub hE
  rw [Matrix.le_iff,Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hh,fun x => ?_⟩
  rw [Complex.nonneg_iff]
  refine ⟨?_,(Complex.conj_eq_iff_im.mp (hh.star_dotProduct_mulVec_comm x x)).symm⟩
  rw [Matrix.sub_mulVec,dotProduct_sub,Complex.sub_re,Matrix.smul_mulVec,dotProduct_smul,
    Complex.smul_re]
  simp only [smul_eq_mul]
  linarith [small_form d hd hr he x]


lemma diagonal_energy (d : Fin r → ℝ) (hd : ∀ i, 0 < d i) (E : M) :
    hs E (lyapInv (diag d) E) = ∑ i, ∑ j, ‖E j i‖^2/(d j+d i) := by
  have hp : (diag d).PosDef := Matrix.PosDef.diagonal fun i => Complex.zero_lt_real.mpr (hd i)
  let X := lyapInv (diag d) E
  have hx : diag d*X+X*diag d=E := lyap_solve hp E
  simp only [hs,Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply,Complex.re_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have he := congrFun (congrFun hx j) i
  simp only [diag,Matrix.add_apply,Matrix.diagonal_mul,Matrix.mul_diagonal] at he
  have hn := add_pos (hd j) (hd i)
  apply (eq_div_iff hn.ne').mpr
  change (star (E j i)*X j i).re*(d j+d i) = _
  rw [mul_comm,← Complex.re_ofReal_mul, mul_left_comm,Complex.ofReal_add,
    add_mul,mul_comm (d i:ℂ),he, Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re,Complex.normSq_eq_norm_sq]

lemma entry_energy (hs' : ∀ i, 0 ≤ s i) (ha : 0 < α)
    (hg : (r:ℝ)^2*γ^2 ≤ α/10000) (hr : 1 ≤ (r:ℝ)) (he : Entry s E γ) :
    hs E (lyapInv (diag (fun i => (s i+α)/3)) E) ≤ 13/10000*α := by
  rw [diagonal_energy _ (fun i => by have := hs' i;positivity)]
  have h1 : γ^2 ≤ α/10000 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (r:ℝ)^2 by nlinarith) (sq_nonneg γ)]
  have hu (i j : Fin r) : ‖E j i‖^2/((s j+α)/3+(s i+α)/3) ≤ 13*γ^2 := by
    have hp := hs' i
    have hq := hs' j
    rw [div_le_iff₀ (by positivity)]
    linarith only [he j i,mul_le_mul_of_nonneg_left h1 (sq_nonneg γ),
      mul_nonneg (sq_nonneg γ) hp,mul_nonneg (sq_nonneg γ) hq,mul_nonneg (sq_nonneg γ) ha.le]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hu i j).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith

def aligned (S : M) (α : ℝ) :=
  let B := S+α • (1:M)
  pinching B ≤ (3:ℝ) • B

def relative (S E : M) (α : ℝ) :=
  (- (1/2:ℝ)) • (S+α • (1:M)) ≤ E ∧ E ≤ (1/2:ℝ) • (S+α • (1:M))

lemma shift_factor {S : M} (hs : S.PosSemidef) (α : ℝ) :
    S+α • (1:M) ≤ (4:ℝ) • (S+(α/4) • (1:M)) := by
  calc
    _ ≤ (S+α • (1:M)) + (3:ℝ) • S := le_add_of_nonneg_right
      (smul_nonneg (by norm_num) hs.nonneg)
    _ = _ := by module

lemma relative_order {S : M} (hs : S.PosSemidef) (halign : aligned S α)
    (h : E ≤ (1/24:ℝ) • pinching (S+α • (1:M))) :
    E ≤ (1/2:ℝ) • (S+(α/4) • (1:M)) := by
  have hu := smul_le_smul_of_nonneg_left halign (by norm_num : 0 ≤ (1/24:ℝ))
  have hv := smul_le_smul_of_nonneg_left (shift_factor hs α) (by norm_num : 0 ≤ (1/8:ℝ))
  refine (h.trans hu).trans ?_
  convert hv using 1 <;> module

def weights (S : M) := fun i => (S i i).re

lemma pinched {S : M} (h : S.PosSemidef) (α : ℝ) :
    pinching (S+α • (1:M)) = diag (fun i => weights S i+α) := by
  apply congrArg Matrix.diagonal
  funext i
  have hi : (S i i).im=0 := (Complex.nonneg_iff.mp (h.diag_nonneg (i:=i))).2.symm
  simp [Matrix.diag_apply,weights,Complex.real_smul,Complex.ext_iff,hi]

lemma matrix_round {S : M} (hS : S.PosSemidef) (halign : aligned S α) (ha : 0 < α)
    (hr : 1 ≤ (r:ℝ)) (hg : (r:ℝ)^2*γ^2 ≤ α/10000)
    (hE : E.IsHermitian) (he : Entry (weights S) E γ) :
    relative S E (α/4) ∧
    hs E (lyapInv (S+α • (1:M)) E) ≤ 13/10000*α := by
  have hx (i) : 0 ≤ weights S i := (Complex.nonneg_iff.mp (hS.diag_nonneg (i:=i))).1
  have hd (i) := add_pos_of_nonneg_of_pos (hx i) ha
  have hu := weighted_entry hx ha hg hr he
  have hp := small_order _ hd hr hE hu
  have hn := small_order _ hd hr hE.neg (by simpa using hu)
  rw [← pinched hS] at hp hn
  refine ⟨⟨?_,relative_order hS halign hp⟩,?_⟩
  · rw [neg_smul,neg_le]
    exact relative_order hS halign hn
  let D := diag fun i => (weights S i+α)/3
  have hD : D.PosDef := Matrix.PosDef.diagonal fun i =>
    Complex.zero_lt_real.mpr (div_pos (hd i) (by norm_num))
  have hdiag : D = (1/3:ℝ) • pinching (S+α • (1:M)) := by
    rw [pinched hS]
    ext i j
    by_cases e : i=j
    · subst j;simp [D,diag,Complex.real_smul];ring
    simp [D,diag,diagonal_apply,e]
  have hle : D ≤ S+α • (1:M) := by
    rw [hdiag]
    refine (smul_le_smul_of_nonneg_left halign (by norm_num : 0 ≤ (1/3:ℝ))).trans_eq ?_
    module
  exact (lyapunov_mono hD hle E).trans (entry_energy hx ha hg hr he)

lemma rotate_syl {V : M} (hv : V*Vᴴ=1) (A X : M) :
    syl (Vᴴ*A*V) (Vᴴ*A*V) (Vᴴ*X*V)=Vᴴ*syl A A X*V := by
  change Vᴴ*A*V*(Vᴴ*X*V)+(Vᴴ*X*V)*(Vᴴ*A*V)=Vᴴ*(A*X+X*A)*V
  simp only [← Matrix.mul_assoc,Matrix.add_mul,Matrix.mul_add]
  rw [Matrix.mul_assoc _ V Vᴴ,Matrix.mul_assoc (Vᴴ*X) V Vᴴ,hv]
  simp [Matrix.mul_assoc]

lemma rotate_energy {V A : M} (hv : V*Vᴴ=1) (ha : A.PosDef) (E : M) :
    hs E (lyapInv A E) = hs (Vᴴ*E*V) (lyapInv (Vᴴ*A*V) (Vᴴ*E*V)) := by
  have hp : (Vᴴ*A*V).PosDef :=
    ha.conjTranspose_mul_mul_same (by
      intro x y h
      have hh := congrArg (fun z => Vᴴ *ᵥ z) h
      simpa [Matrix.mulVec_mulVec,mul_eq_one_comm.mp hv] using hh)
  have hu := rotate_syl hv A (lyapInv A E)
  rw [lyap_solve ha] at hu
  have he := syl_symm hp.isHermitian hp.isHermitian (Vᴴ*lyapInv A E*V)
    (lyapInv (Vᴴ*A*V) (Vᴴ*E*V))
  rw [lyap_solve hp,hu,hs_comm] at he
  refine Eq.trans ?_ he
  unfold hs
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ Eᴴ V,Matrix.mul_assoc _ V Vᴴ,hv,Matrix.mul_one]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Vᴴ]
  simp only [Matrix.mul_assoc,hv,Matrix.mul_one]

lemma restore_order {V S : M} (hv : V*Vᴴ=1)
    (h : relative (Vᴴ*S*V) (Vᴴ*E*V) α) : relative S E α := by
  have h₁ := rotate_mono Vᴴ h.1
  have h₂ := rotate_mono Vᴴ h.2
  simp only [conjTranspose_conjTranspose,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_add,Matrix.add_mul,← Matrix.mul_assoc,hv,Matrix.one_mul,Matrix.mul_one] at h₁ h₂
  simp only [Matrix.mul_assoc,hv,Matrix.mul_one] at h₁ h₂
  exact ⟨h₁,h₂⟩

open InfoTheory.PaperProofs.QuantumChannelDiscriminationChernoff

lemma initial (ρ : DensityMatrix r) : aligned ρ.mat 1 := by
  have hI : (0:M) ≤ 1 := zero_le_one
  have hpin : pinching (ρ.mat+(1:ℝ) • (1:M)) ≤ (1:M)+1 := by
    rw [pinched ρ.posSemidef]
    have hd : (1:M)+1 = diag (fun _ => 2) := by
      ext i j; by_cases e : i=j <;> simp [e,diag,Matrix.one_apply,diagonal_apply] <;> norm_num
    rw [hd,Matrix.le_iff,diag,diag,diagonal_sub,posSemidef_diagonal_iff]
    intro i
    have hu : ∑ j, weights ρ.mat j = 1 := by
      simpa [weights,Matrix.trace,Complex.re_sum] using congrArg Complex.re ρ.trace_one
    have hi : weights ρ.mat i ≤ 1 := by
      rw [← hu]
      exact single_le_sum (f:=weights ρ.mat) (fun j _ =>
        (Complex.nonneg_iff.mp (ρ.posSemidef.diag_nonneg (i:=j))).1) (mem_univ i)
    change 0 ≤ ((2:ℝ):ℂ) - ((weights ρ.mat i+1:ℝ):ℂ)
    rw [← Complex.ofReal_sub,Complex.zero_le_real]
    linarith
  refine hpin.trans ?_
  calc
    _ ≤ ((1:M)+1)+(1+((3:ℝ) • ρ.mat)) := le_add_of_nonneg_right
      (add_nonneg hI (smul_nonneg (by norm_num) ρ.posSemidef.nonneg))
    _ = _ := by module

lemma unrotate {V S : M} (hv : Vᴴ*V=1) (hS : S.PosSemidef) (ha : 0 < α)
    (h : hs (Vᴴ*E*V) (lyapInv (Vᴴ*S*V+α • (1:M)) (Vᴴ*E*V)) ≤ 13/10000*α) :
    hs E (lyapInv (S+(α:ℂ) • (1:M)) E) ≤ 13/10000*α := by
  have hp := Matrix.PosDef.posSemidef_add hS (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr ha))
  rw [rotate_energy (mul_eq_one_comm.mp hv) hp,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_one,hv]
  have he : (α:ℂ) • (1:M) = α • (1:M) := by ext;simp [Complex.real_smul]
  rw [he]
  exact h

def scale (n : ℕ) := (1/4:ℝ)^n

def ready (ρ : DensityMatrix r) (V H : ℕ → M) (γ : ℕ → ℝ) (n : ℕ) :=
  ∀ i ≤ n, (V i)ᴴ*V i=1 ∧ (H i).IsHermitian ∧
    (r:ℝ)^2*(γ i)^2 ≤ scale i/10000 ∧
    Entry (weights ((V i)ᴴ*ρ.mat*V i)) ((V i)ᴴ*(H i-ρ.mat)*V i) (γ i) ∧
    pinching ((V (i+1))ᴴ*H i*V (i+1))=(V (i+1))ᴴ*H i*V (i+1)

lemma rounds (ρ : DensityMatrix r) (hr : 1 ≤ (r:ℝ)) (V H : ℕ → M) (γ : ℕ → ℝ)
    (hv : V 0=1) {n : ℕ} (h : ready ρ V H γ n) :
    relative ρ.mat (H n-ρ.mat) (scale n/4) ∧
      hs (H n-ρ.mat) (lyapInv (ρ.mat+(scale n:ℂ) • (1:M)) (H n-ρ.mat)) ≤ 13/10000*scale n := by
  have hu (i) (hi : i ≤ n) : aligned ((V i)ᴴ*ρ.mat*V i) (scale i) →
      relative ρ.mat (H i-ρ.mat) (scale i/4) ∧
      hs (H i-ρ.mat) (lyapInv (ρ.mat+(scale i:ℂ) • (1:M)) (H i-ρ.mat)) ≤ 13/10000*scale i := by
    intro hal
    obtain ⟨hw,hh,hg,he,_⟩ := h i hi
    have hp : 0 < scale i := by unfold scale;positivity
    have ht := matrix_round (ρ.posSemidef.conjTranspose_mul_mul_same _) hal hp hr hg
      (isHermitian_conjTranspose_mul_mul _ (hh.sub ρ.posSemidef.isHermitian)) he
    exact ⟨restore_order (mul_eq_one_comm.mp hw) ht.1,unrotate hw ρ.posSemidef hp ht.2⟩
  have hall (i) (hi : i ≤ n) : aligned ((V i)ᴴ*ρ.mat*V i) (scale i) := by
    induction i with
    | zero => simpa [hv,scale] using initial ρ
    | succ i ih =>
      have h₀ : i ≤ n := by omega
      have ht := (hu i h₀ (ih h₀)).1
      have h₁ := basis_alignment ρ.mat (H i) (V (i+1)) (scale i/4)
        (h _ hi).1 (h _ h₀).2.2.2.2 ht.1 ht.2
      rw [show scale (i+1)=scale i/4 by unfold scale;rw [pow_succ];ring]
      exact h₁.1
  exact hu n le_rfl (hall n le_rfl)

theorem finish (ρ : DensityMatrix r) (hr : 1 ≤ (r:ℝ)) (V H : ℕ → M) (γ : ℕ → ℝ)
    (hv : V 0=1) {n : ℕ} (h : ready ρ V H γ n)
    {η : ℝ} (he : 0 < η) (ht : r*scale n ≤ min η (1/2)/16) :
    ∃ σ : DensityMatrix r, σ.mat = ((H n)⁺).trace⁻¹ • (H n)⁺ ∧ 1-rootFidelity σ ρ ≤ η := by
  obtain ⟨hl,hu⟩ := rounds ρ hr V H γ hv h
  let t := min η (1/2)
  have hp : 0 < t := lt_min he (by norm_num)
  have ha : 0 < scale n := by unfold scale;positivity
  have hα : scale n ≤ t/16 := by nlinarith [show (r:ℝ)*scale n ≤ t/16 from ht]
  let E := H n-ρ.mat
  have hE : ρ.mat+E=H n := by unfold E;abel
  have hle : ρ.mat+(scale n:ℂ) • (1:M) ≤
      (ρ.mat+E+(scale n:ℂ) • (1:M)) + (ρ.mat+E+(scale n:ℂ) • (1:M)) := by
    have hi : (0:M) ≤ (3*scale n/4) • (1:M) := smul_nonneg (by positivity) zero_le_one
    have h₀ : (scale n:ℂ) • (1:M) = scale n • (1:M) := by ext;simp [Complex.real_smul]
    rw [h₀,← sub_nonneg]
    have he' := add_nonneg (add_nonneg (sub_nonneg.mpr hl.1) (sub_nonneg.mpr hl.1)) hi
    exact he'.trans_eq (by unfold E;module)
  have hx : xi ρ E (scale n) ≤ 3/5*√t := by
    have h₁ : √((r:ℝ)*scale n) ≤ √t/4 := by
      rw [sqrt_le_iff]
      exact ⟨by positivity,by rw [div_pow,sq_sqrt hp.le];linarith [show (r:ℝ)*scale n ≤ t/16 from ht]⟩
    have h₂ : √(2*hs E (lyapInv (ρ.mat+(scale n:ℂ) • (1:M)) E)) ≤ √t/10 := by
      rw [sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      rw [div_pow,sq_sqrt hp.le]
      unfold E
      linarith
    unfold xi; linarith
  have hb : 3/5*√t ≤ 1/2 := by
    have hh : √t ≤ 5/6 := by rw [sqrt_le_iff];exact ⟨by norm_num,by linarith [show t ≤ 1/2 from min_le_right _ _]⟩
    linarith
  obtain ⟨σ,hσ,hf⟩ := radial_projection ρ (Matrix.nonneg_iff_posSemidef.mp (CFC.posPart_nonneg _))
    ((hellinger ρ ha hle).trans hx) hb
  rw [hE] at hσ
  refine ⟨σ,hσ,hf.trans ?_⟩
  rw [mul_pow,sq_sqrt hp.le]
  linarith [show t ≤ η from min_le_left _ _]
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Geometric
