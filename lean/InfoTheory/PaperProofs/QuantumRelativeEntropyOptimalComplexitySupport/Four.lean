import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Geometric
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.QueryCorrection

/-! A four-effect readout. A factor 1/2 thinning of the usual off-diagonal
projectors lets the same formula apply when i=j. -/
noncomputable section
open Matrix Finset Real InfoTheory
open scoped Matrix MatrixOrder ComplexOrder
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Geometric
variable {r : ℕ} {V : Mat r} {γ : ℝ}
local notation "M" => Mat r

def amp (i j k : Fin r) (c : ℂ) := (if k=i then (1:ℂ) else 0)+(if k=j then c else 0)

def probe (i j : Fin r) (c : ℂ) : M :=
  let x := fun k => amp i j k c
  (1/4:ℂ) • vecMulVec x (star x)

lemma probe_pos (i j : Fin r) (c : ℂ) : (probe i j c).PosSemidef :=
  (posSemidef_vecMulVec_self_star _).smul (by norm_num [Complex.nonneg_iff,Complex.div_re,Complex.div_im,Complex.normSq_apply])

lemma probe_le (i j : Fin r) {c : ℂ} (hc : c*star c=1) : probe i j c ≤ 1 := by
  have he : probe i j c + probe i j (-c) =
      diagonal (fun k => (if k=i then (1/2:ℂ) else 0)+(if k=j then 1/2 else 0)) := by
    ext k l
    simp only [probe,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
      Pi.star_apply,amp,Matrix.diagonal_apply,star_add,apply_ite star,star_zero,star_one,star_neg]
    split_ifs <;> first | solve | grind | ring | linear_combination hc/2
  have hu : probe i j c+probe i j (-c) ≤ 1 := by
    rw [he,Matrix.le_iff,← diagonal_one,diagonal_sub,posSemidef_diagonal_iff]
    intro k
    change 0 ≤ (1:ℂ)-((if k=i then 1/2 else 0)+(if k=j then 1/2 else 0))
    split_ifs <;> norm_num [Complex.nonneg_iff,Complex.div_re,Complex.div_im,Complex.normSq_apply]
  exact (le_add_of_nonneg_right (probe_pos i j (-c)).nonneg).trans hu

def measure (hv : Vᴴ*V=1) (i j : Fin r) {c : ℂ} (hc : c*star c=1) : Effect r :=
  ⟨V*probe i j c*Vᴴ,(probe_pos i j c).mul_mul_conjTranspose_same V,by
    have hh := rotate_mono Vᴴ (probe_le i j hc)
    rw [conjTranspose_conjTranspose,Matrix.mul_one,mul_eq_one_comm.mp hv] at hh
    exact Matrix.le_iff.mp hh⟩

def mass (S : M) (i j : Fin r) (c : ℂ) :=
  ((S i i).re + (S j j).re+2*(c*S i j).re)/4

lemma prob_mass (hv : Vᴴ*V=1) (i j : Fin r) {c : ℂ} (hc : c*star c=1)
    (ρ : DensityMatrix r) :
    prob ρ (measure hv i j hc)=mass (Vᴴ*ρ.mat*V) i j c := by
  let S := Vᴴ*ρ.mat*V
  have hS := (ρ.posSemidef.conjTranspose_mul_mul_same V).isHermitian
  have hj : S j i = star (S i j) := by
    simpa only [S,conjTranspose_apply] using (congrFun (congrFun hS.eq j) i).symm
  have he : (probe i j c*S).trace =
      (1/4:ℂ)*(S i i+S j j+c*S i j+star c*S j i) := by
    unfold probe
    rw [Matrix.smul_mul,trace_smul,vecMulVec_mul,trace_vecMulVec,smul_eq_mul]
    congr 1
    simp only [dotProduct,vecMul,Pi.star_apply,amp,star_add,apply_ite star,star_zero,
      star_one,add_mul,mul_add,ite_mul,mul_ite,zero_mul,mul_zero,one_mul,mul_one,
      sum_add_distrib,sum_ite_eq',mem_univ,↓reduceIte]
    linear_combination S j j * hc
  unfold prob measure
  dsimp only
  rw [Matrix.mul_assoc V,Matrix.mul_assoc V,trace_mul_comm V]
  simp only [Matrix.mul_assoc]
  change (probe i j c * (Vᴴ*(ρ.mat*V))).trace.re = _
  rw [← Matrix.mul_assoc Vᴴ,he,hj]
  unfold mass S
  simp [Complex.star_def]
  ring


abbrev index (r : ℕ) := Fin r × Fin r × Bool × Bool
def phase (z : Bool × Bool) : ℂ :=
  (if z.2 then -1 else 1) * (if z.1 then -Complex.I else 1)

lemma unit (z : Bool × Bool) : phase z * star (phase z)=1 := by
  obtain ⟨u,v⟩ := z
  cases u <;> cases v <;> simp [phase,Complex.star_def]

def sensors (hv : Vᴴ*V=1) (j : index r) : Effect r :=
  measure hv j.1 j.2.1 (unit j.2.2)

def raw (f : index r → ℝ) : M :=
  Matrix.of fun i j =>
    ⟨f (i,j,false,false)-f (i,j,false,true), f (i,j,true,false)-f (i,j,true,true)⟩

def herm (f : index r → ℝ) : M :=
  Matrix.of fun i j => if i<j then raw f i j else
    if i=j then ((raw f i j).re:ℂ) else star (raw f j i)

lemma hermitian (f : index r → ℝ) : (herm f).IsHermitian := by
  ext i j
  rcases lt_trichotomy i j with e|e|e
  · simp [herm,e,e.ne,e.not_gt,e.ne']
  · subst i;simp [herm,Complex.star_def]
  · simp [herm,e,e.ne,e.not_gt,e.ne']

lemma sensor_total (hv : Vᴴ*V=1) (ρ : DensityMatrix r) (i j : Fin r) (z : Bool) :
    let s := weights (Vᴴ*ρ.mat*V)
    prob ρ (sensors hv (i,j,z,false)) + prob ρ (sensors hv (i,j,z,true)) =
      (s i+s j)/2 := by
  cases z <;> simp [sensors,prob_mass,phase,mass,weights] <;> ring

lemma sensor_read (hv : Vᴴ*V=1) (ρ : DensityMatrix r) :
    raw (fun j => prob ρ (sensors hv j))=Vᴴ*ρ.mat*V := by
  ext i j <;> simp [raw,sensors,prob_mass,phase,mass] <;> ring

lemma read_sq (hv : Vᴴ*V=1) (ρ : DensityMatrix r) (f : index r → ℝ)
    (hg : 0 ≤ γ) (he : ∀ j, RankTwo.good (prob ρ (sensors hv j)) γ (f j)) :
    Entry (weights (Vᴴ*ρ.mat*V)) (raw f-(Vᴴ*ρ.mat*V)) (4*γ) := by
  intro i j
  let p := fun z => prob ρ (sensors hv z)
  let s := weights (Vᴴ*ρ.mat*V)
  have hu (z) : (f z-p z)^2 ≤ 2*γ^2*p z+2*γ^4 := by
    have hp : 0 ≤ p z := (prob_range _ _).1
    have hh := sq_le_sq.mpr ((he z).trans (le_abs_self _))
    change (f z-p z)^2 ≤ (γ*√(p z)+γ^2)^2 at hh
    nlinarith only [hh,sq_nonneg (γ*√(p z)-γ^2),congrArg (fun x => γ^2*x) (sq_sqrt hp)]
  have ht (z : Bool) :
      (f (i,j,z,false)-f (i,j,z,true) - (p (i,j,z,false)-p (i,j,z,true)))^2 ≤
        2*γ^2*(s i+s j)+8*γ^4 := by
    have hh : p (i,j,z,false)+p (i,j,z,true)=(s i+s j)/2 := sensor_total hv ρ i j z
    linarith only [hu (i,j,z,false),hu (i,j,z,true),congrArg (fun u => γ^2*u) hh,
      sq_nonneg ((f (i,j,z,false)-p (i,j,z,false))+(f (i,j,z,true)-p (i,j,z,true)))]
  have hn : 0 ≤ s i+s j := by
    have hh : p (i,j,false,false)+p (i,j,false,true)=(s i+s j)/2 := sensor_total hv ρ i j false
    have h0 (z) : 0 ≤ p z := (prob_range _ _).1
    linarith [h0 (i,j,false,false),h0 (i,j,false,true)]
  change ‖(raw f - (Vᴴ*ρ.mat*V)) i j‖^2 ≤ 4*(4*γ)^2*(s i+s j)+4*(4*γ)^4
  rw [← sensor_read hv ρ]
  change ‖(raw f-raw p) i j‖^2 ≤ _
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Matrix.sub_apply,raw,of_apply,
    Complex.sub_re,Complex.sub_im]
  linarith only [ht false,ht true,mul_nonneg (sq_nonneg γ) hn,show 0 ≤ γ^4 by positivity]


lemma read_herm (hv : Vᴴ*V=1) (ρ : DensityMatrix r) (f : index r → ℝ)
    (hg : 0 ≤ γ) (he : ∀ j, RankTwo.good (prob ρ (sensors hv j)) γ (f j)) :
    Entry (weights (Vᴴ*ρ.mat*V)) (herm f-(Vᴴ*ρ.mat*V)) (4*γ) := by
  intro i j
  have hu := read_sq hv ρ f hg he
  let S := Vᴴ*ρ.mat*V
  have hs : S.IsHermitian := (ρ.posSemidef.conjTranspose_mul_mul_same V).isHermitian
  have hh : S i j = star (S j i) := by simpa using (congrFun (congrFun hs.eq i) j).symm
  rcases lt_trichotomy i j with e|e|e
  · simpa only [Matrix.sub_apply,herm,of_apply,e,↓reduceIte] using hu i j
  · subst j
    refine le_trans ?_ (hu i i)
    simp only [Matrix.sub_apply,herm,of_apply,lt_self_iff_false,↓reduceIte,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im]
    have hi : ((Vᴴ*ρ.mat*V) i i).im=0 :=
      (Complex.nonneg_iff.mp ((ρ.posSemidef.conjTranspose_mul_mul_same V).diag_nonneg (i:=i))).2.symm
    rw [hi];nlinarith
  · rw [add_comm (weights _ i)]
    refine le_trans ?_ (hu j i)
    change ‖(herm f - S) i j‖^2 ≤ ‖(raw f-S) j i‖^2
    simp only [Matrix.sub_apply,herm,of_apply,e.not_gt,e.ne',↓reduceIte,hh,← star_sub,norm_star,le_refl]

def estimate (V : M) (f : index r → ℝ) := V * herm f * Vᴴ

lemma estimate_entry (hv : Vᴴ*V=1) (ρ : DensityMatrix r) (f : index r → ℝ)
    (hg : 0 ≤ γ) (he : ∀ j, RankTwo.good (prob ρ (sensors hv j)) γ (f j)) :
    Entry (weights (Vᴴ*ρ.mat*V)) (Vᴴ*(estimate V f-ρ.mat)*V) (4*γ) := by
  rw [estimate,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hv,
    Matrix.one_mul,Matrix.mul_assoc (herm f),hv,Matrix.mul_one]
  exact read_herm hv ρ f hg he
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Geometric
