import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.WAsymptotics
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.SwitchModes
import InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegionSupport.SwitchProfiles

/-! # Adding a fixed pure system to a complementary channel -/
noncomputable section
open Matrix Finset
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Extension

variable {I A D B E C X Y F P Q R : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype C] [DecidableEq C] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype F] [DecidableEq F] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  [Fintype R] [DecidableEq R]

def attach (e : P ≃ A × X) (ρ : Matrix A A ℂ) (τ : Matrix X X ℂ) :=
  (ρ ⊗ₖ τ).submatrix e e

def ket (x : X) := Matrix.single x x (1:ℂ)

def attachAmp (e : P ≃ A × X) (φ : Matrix R A ℂ) (x : X) :=
  Matrix.of fun r p => if (e p).2 = x then φ r (e p).1 else 0

omit [Fintype A] [DecidableEq A] [Fintype X] [Fintype P] [DecidableEq P] [Fintype R] [DecidableEq R] in
lemma attach_cross (e : P ≃ A × X) (φ : Matrix R A ℂ) (x : X) (r s : R) :
    crossRow (attachAmp e φ x) r s = attach e (crossRow φ r s) (ket x) := by
  ext u v
  by_cases hu : (e u).2 = x <;> by_cases hv : (e v).2 = x <;>
    simp [attachAmp,crossRow,attach,ket,hu,hv,Ne.symm]

omit [Fintype A] [DecidableEq A] [Fintype X] [Fintype P] [DecidableEq P] [DecidableEq R] in
lemma attach_reduced (e : P ≃ A × X) (φ : Matrix R A ℂ) (x : X) :
    reduced (attachAmp e φ x) = attach e (reduced φ) (ket x) := by
  ext u v
  simp only [reduced,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply,
    attach,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => congrArg (fun T => T u v) (attach_cross e φ x r r)

lemma attach_entropy (e : P ≃ A × X) (ρ : Matrix A A ℂ) (x : X) (hp : ρ.PosSemidef) :
    entropy (attach e ρ (ket x)) = entropy ρ := by
  obtain ⟨φ,rfl⟩ := hasPurification ρ hp
  rw [← attach_reduced, reduced,reduced,← pureEntropy _ _ (attachAmp e φ x),
    ← pureEntropy _ _ φ]
  congr 1
  ext i j
  rw [Matrix.mul_apply,← Equiv.sum_comp e.symm]
  simp [Fintype.sum_prod_type,attachAmp,ite_mul,Matrix.mul_apply]

lemma attach_cond (e : F ≃ E × X) (x : X)
    (T : Matrix (R × E) (R × E) ℂ) (S : Matrix (R × F) (R × F) ℂ)
    (hp : T.PosSemidef) (he : ∀ r s, slice S r s = attach e (slice T r s) (ket x)) :
    cond S = cond T := by
  let k : R × F ≃ (R × E) × X :=
    (Equiv.prodCongr (Equiv.refl R) e).trans (Equiv.prodAssoc R E X).symm
  have hs : S = attach k T (ket x) := by
    ext ⟨r,i⟩ ⟨s,j⟩
    exact congrArg (fun M => M i j) (he r s)
  have hf : forgetR S = attach e (forgetR T) (ket x) := by
    ext i j
    simp only [forgetR,Matrix.of_apply,attach,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i' _ => congrArg (fun M => M i j) (he i' i')
  have hd : (forgetR T).PosSemidef := by
    have hh : forgetR T = ∑ i, slice T i i := by
      ext a b
      simp [Matrix.sum_apply,forgetR,slice]
    rw [hh]
    exact posSemidef_sum _ fun i _ => hp.submatrix (fun j => (i,j))
  rw [cond,cond,hf,hs,attach_entropy _ _ _ hp,attach_entropy _ _ _ hd]

def Compatible (V : A × D → Matrix B E ℂ) (U : P × Q → Matrix C F ℂ)
    (a : P ≃ A × X) (d : Q ≃ D × Y) (e : F ≃ E × X)
    (x : X) (τ : Matrix Y Y ℂ) : Prop :=
  ∀ ρ σ, env U (attach a ρ (ket x)) (attach d σ τ) = attach e (env V ρ σ) (ket x)

omit [Fintype Y] [DecidableEq Y] in
lemma Compatible.first (V : A × D → Matrix B E ℂ) (U : P × Q → Matrix C F ℂ)
    (a : P ≃ A × X) (d : Q ≃ D × Y) (e : F ≃ E × X)
    (x : X) (τ : Matrix Y Y ℂ) (h : Compatible V U a d e x τ) (ht : τ.PosSemidef)
    (ρ : Matrix A A ℂ) (σ : Matrix D D ℂ) (hp : ρ.PosSemidef) (hq : σ.PosSemidef) :
    (matrixTriple U (attach a ρ (ket x)) (attach d σ τ)).1 = (matrixTriple V ρ σ).1 := by
  obtain ⟨φ,rfl⟩ := hasPurification ρ hp
  simp only [matrixTriple]
  rw [individual_as_cond _ (attachAmp a φ x) (attach d σ τ) _ ((hq.kronecker ht).submatrix d)
      (attach_reduced _ _ _),individual_as_cond _ φ _ _ hq rfl]
  refine attach_cond e x _ _ (through_psd _ σ hq) ?_
  intro r s
  rw [reference_slice,reference_slice,env_swap,env_swap,attach_cross,h]

omit [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] in
lemma pair_tensor (ρ : I → Matrix A A ℂ) (τ : I → Matrix X X ℂ) :
    pairState (tensor ρ) (tensor τ) = tensor (fun i => ρ i ⊗ₖ τ i) := by
  ext i j
  simp only [tensor_apply,pairState,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
    Finset.prod_mul_distrib]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] in
lemma pair_sum {J : Type} [Fintype J] (ρ : J → Matrix (I → A) (I → A) ℂ)
    (τ : Matrix (I → X) (I → X) ℂ) :
    pairState (∑ i, ρ i) τ = ∑ i, pairState (ρ i) τ := by
  ext x y
  simp [pairState,Matrix.sum_apply,Finset.sum_mul]

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X] in
lemma pair_smul (c : ℂ) (ρ : Matrix (I → A) (I → A) ℂ) (τ : Matrix (I → X) (I → X) ℂ) :
    pairState (c • ρ) τ = c • pairState ρ τ := by
  ext x y
  simp [pairState,mul_assoc]

omit [DecidableEq B] [DecidableEq C] in
omit [Fintype E] [DecidableEq E] [DecidableEq Y] in
lemma Compatible.lift (V : A × D → Matrix B E ℂ) (U : (A × X) × (D × Y) → Matrix C (E × X) ℂ)
    (x : X) (τ : Matrix Y Y ℂ)
    (h : Compatible V U (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) x τ) :
    Compatible (jointPowers I V) (jointPowers I U) (pairAxes I A X)
      (pairAxes I D Y) (pairAxes I E X) (fun _ => x) (tensor (fun _ => τ)) := by
  have hs (a b : I → A) (u v : I → D) :
      env (jointPowers I U)
        (pairState (Matrix.single a b 1) (ket (fun _ : I => x)))
        (pairState (Matrix.single u v 1) (tensor (fun _ => τ))) =
      pairState (env (jointPowers I V) (Matrix.single a b 1) (Matrix.single u v 1))
        (ket (fun _ : I => x)) := by
    unfold ket
    rw [single_tensor a b,single_tensor u v,single_tensor (fun _ : I => x),
      pair_tensor,pair_tensor,env_tensor,env_tensor,pair_tensor]
    exact congrArg tensor (funext fun i => h _ _)
  intro ρ σ
  change env _ (pairState ρ _) (pairState σ _) = pairState (env _ ρ σ) _
  rw [expand ρ,expand σ]
  unfold env at hs ⊢
  simp only [pair_sum,pair_smul,sum_kron,kron_sum,Matrix.smul_kronecker,Matrix.kronecker_smul,
    map_sum,map_smul,hs]

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Extension

end

/-! # The noiseless helper and the product sum capacity -/
noncomputable section
open Matrix Finset Set
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Extension
open Spectral

lemma pentagon_closed (t : RateTriple) : IsClosed (pentagon t) := by
  exact (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
    ((isClosed_le continuous_fst continuous_const).inter
    ((isClosed_le continuous_snd continuous_const).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))))

lemma helper_region (conc : ConditionalConcavity) (h : Multi.Data) :
    (system (Multi.branch 1) (h.hv 1)).CQ =
      {q : ℝ × ℝ | q.1 = 0 ∧ q.2 ∈ Icc (0:ℝ) 1} := by
  let N := system (Multi.branch 1) (h.hv 1)
  have hp : pentagon (0,1,1) = {q : ℝ × ℝ | q.1 = 0 ∧ q.2 ∈ Icc (0:ℝ) 1} := by
    ext q
    constructor
    · rintro ⟨a,b,c,d,_⟩
      exact ⟨le_antisymm c a,b,d⟩
    · rintro ⟨a,b,c⟩
      exact ⟨a.ge,b,a.le,c,by rw [a,zero_add]; exact c⟩
  rw [← hp]
  apply Set.Subset.antisymm
  · refine closure_minimal (Set.iUnion₂_subset fun n hn => ?_) (pentagon_closed _)
    let t : RateTriple := (0,n,n)
    have hsub : Q1Region (N.Tblock n) ⊆ pentagon t := by
      refine closure_minimal (convexHull_min (Set.iUnion₂_subset fun τ ht => ?_)
        (convex_pentagon t)) (pentagon_closed t)
      obtain ⟨ρ,σ,rfl⟩ := ht
      change Block Bit n at ρ σ
      have hu := Multi.mode_optimal conc h (fun _ : Fin n => 1) ρ.val σ.val ρ.property σ.property
      have he : (∑ _ : Fin n, Multi.ideal 1) = t := by
        ext <;> simp [t,Multi.ideal]
      rw [he] at hu
      exact pentagon_mono ⟨hu.1,hu.2.1,hu.2.2⟩
    rintro _ ⟨q,hq,rfl⟩
    have hh : (q.1 / (n:ℝ),q.2 / n) ∈ scaleRegion n (pentagon t) := ⟨q,hsub hq,rfl⟩
    rw [scaleRegion_pentagon hn] at hh
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simpa [t,hn'] using hh
  · let ρ : Block Bit 1 := ⟨tensor (fun _ => Multi.qubit),
      tensor_density _ (fun _ => h.left.state)⟩
    have he : N.triple 1 ρ ρ = (0,1,1) := by
      have hh := Multi.mode_attained h (fun _ : Fin 1 => 1)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,one_smul] at hh
      exact hh
    rw [← he]
    exact weak_pentagon_subset_CQ N ρ ρ

/-- Receiver ordering puts the forwarded qubit first. -/
abbrev AuxE := Tri × Bit
abbrev AuxB := Bit × AuxE
abbrev Input := Bit × Bit

def channel (p : Input × Input) : Matrix AuxB AuxE ℂ :=
  Matrix.of fun b e =>
    if b.1 = p.2.2 ∧ b.2.2 = p.1.2 ∧ e.2 = p.1.2 then
      letter (p.1.1,p.2.1) b.2.1 e.1
    else 0

def discard (b : AuxB) : Matrix AuxE Bit ℂ := Matrix.single b.2 b.1 1

def leftAmp : Matrix Unit Input ℂ := Matrix.single () (1,0) 1

def rightAmp : Matrix Bit Input ℂ := Matrix.of fun r i =>
  if i.1 = 0 then Multi.qubitAmp r i.2 else 0

def left := reduced leftAmp
def right := reduced rightAmp
def leftOut := through (imageUnits (fixSender (exchange (reversed channel)) leftAmp)) right
def rightOut := through (imageUnits (fixSender (exchange channel) rightAmp)) left
def receiver := through (imageUnits channel) (left ⊗ₖ right)
def environment := through (compUnits channel) (left ⊗ₖ right)

/-- All conditions involve only fixed, finite matrices. -/
structure Data : Prop where
  hv : Isometry channel
  hl : Isometry discard
  hd : Degrades channel discard
  leftTrace : left.trace = 1
  rightTrace : right.trace = 1
  r1 : Multi.flat leftOut 1
  r2 : Multi.flat rightOut 2
  rb : Multi.flat receiver 2
  re : Multi.flat environment 1
  e1 : forgetR leftOut = environment
  e2 : forgetR rightOut = environment
  padded : ∀ a b d f : Bit,
    env channel (Matrix.single a b 1 ⊗ₖ ket (0:Bit)) (Matrix.single d f 1 ⊗ₖ Multi.qubit) =
      env letter (Matrix.single a b 1) (Matrix.single d f 1) ⊗ₖ ket (0:Bit)

lemma left_density (h : Data) : left ∈ densities Input :=
  ⟨posSemidef_self_mul_conjTranspose _,h.leftTrace⟩
lemma right_density (h : Data) : right ∈ densities Input :=
  ⟨posSemidef_self_mul_conjTranspose _,h.rightTrace⟩

lemma attaining (h : Data) : matrixTriple channel left right = (0,1,1) := by
  rw [matrixTriple,individual_as_cond _ leftAmp right left (right_density h).1 rfl,
    individual_as_cond _ rightAmp left right (left_density h).1 rfl,sumCut_eq_ci _ _ _ (left_density h).1]
  change (cond leftOut,cond rightOut,entropy receiver - entropy environment) = _
  rw [cond,cond,h.e1,h.e2,Multi.entropy_flat h.r1,Multi.entropy_flat h.r2,
    Multi.entropy_flat h.rb,Multi.entropy_flat h.re]
  norm_num [log2,(Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

lemma ceiling (conc : ConditionalConcavity) (extra : Multi.Data) (h : Data)
    (ρ σ : Matrix Input Input ℂ) (hp : ρ ∈ densities Input) (hq : σ ∈ densities Input) :
    sumCut channel ρ σ ≤ 1 := by
  rw [sumCut_eq_ci _ _ _ hp.1,ci_cond channel discard h.hl h.hd _ (hp.1.kronecker hq.1)]
  have hb := Multi.qubit_ceiling conc extra _ (output_density (embed discard) (embed_iso discard h.hl) _
    (output_density channel h.hv _ (product_density ρ σ hp hq)))
  exact hb

theorem sum_capacity (ssa : StrongSubadditivity) (conc : ConditionalConcavity) (extra : Multi.Data) (h : Data) :
    IsGreatest ((fun q : ℝ × ℝ => q.1 + q.2) '' (system channel h.hv).CQ) 1 := by
  let N := system channel h.hv
  have hc : N.CQ ⊆ {q : ℝ × ℝ | q.1 + q.2 ≤ 1} := by
    refine closure_minimal (Set.iUnion₂_subset fun n hn => ?_)
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
    have hcv : Convex ℝ {q : ℝ × ℝ | q.1 + q.2 ≤ n} := by
      intro x hx y hy a b ha hb hab
      change a * x.1 + b * y.1 + (a * x.2 + b * y.2) ≤ (n:ℝ)
      rw [show a*x.1+b*y.1+(a*x.2+b*y.2) = a*(x.1+x.2)+b*(y.1+y.2) by ring]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)).trans (by rw [← add_mul,hab,one_mul])
    have hsub : Q1Region (N.Tblock n) ⊆ {q : ℝ × ℝ | q.1 + q.2 ≤ n} := by
      refine closure_minimal (convexHull_min (Set.iUnion₂_subset fun τ ht => ?_) hcv)
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const)
      obtain ⟨ρ,σ,rfl⟩ := ht
      change Block Input n at ρ σ
      rintro q ⟨_,_,_,_,hq⟩
      refine hq.trans ((sumCut_subadditive ssa channel discard h.hv h.hl h.hd
        _ _ ρ.property σ.property).trans ?_)
      exact (Finset.sum_le_sum (fun i _ => ceiling conc extra h _ _
        (slot_density i _ ρ.property) (slot_density i _ σ.property))).trans (by simp)
    rintro _ ⟨q,hq,rfl⟩
    change q.1 / (n:ℝ) + q.2 / n ≤ 1
    rw [← add_div,div_le_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n),one_mul]
    exact hsub hq
  refine ⟨⟨(0,1),?_,zero_add _⟩,?_⟩
  · let ρ : Block Input 1 := ⟨tensor (fun _ => left),tensor_density _ (fun _ => left_density h)⟩
    let σ : Block Input 1 := ⟨tensor (fun _ => right),tensor_density _ (fun _ => right_density h)⟩
    have he : N.triple 1 ρ σ = (0,1,1) := by
      change matrixTriple (jointPowers (Fin 1) channel) (tensor (fun _ => left))
        (tensor (fun _ => right)) = _
      rw [matrixTriple_add _ h.hv _ _ (fun _ => left_density h) (fun _ => right_density h)]
      simp [attaining h]
    apply weak_pentagon_subset_CQ N ρ σ
    rw [he]
    norm_num [pentagon]
  · rintro _ ⟨q,hq,rfl⟩
    exact hc hq

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Extension

end

/-! # Exact preservation of the W-state ratio -/
noncomputable section
open Matrix Finset Filter Topology
open scoped Matrix ComplexOrder MatrixOrder Kronecker
namespace InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Extension
open Spectral

lemma compatible (h : Data) :
    Compatible letter channel (Equiv.refl _) (Equiv.refl _) (Equiv.refl _) 0 Multi.qubit := by
  intro ρ σ
  change env channel (ρ ⊗ₖ ket (0:Bit)) (σ ⊗ₖ Multi.qubit) =
    env letter ρ σ ⊗ₖ ket (0:Bit)
  rw [expand ρ,expand σ]
  have he := h.padded
  unfold env at he ⊢
  simp only [sum_kron,kron_sum,Matrix.smul_kronecker,Matrix.kronecker_smul,map_sum,map_smul,he]

variable {n : ℕ}

def input (n : ℕ) (ε : ℝ) := reduced (wState n (Real.sqrt ε))
def first (n : ℕ) (ε : ℝ) := pairState (input n ε) (ket (zeroString n))
def second (n : ℕ) (ε : ℝ) := pairState (input n ε) (tensor (fun _ => Multi.qubit))

lemma input_psd (n : ℕ) (ε : ℝ) : (input n ε).PosSemidef :=
  posSemidef_self_mul_conjTranspose _

lemma pair_density {A D : Type} [Fintype A] [Fintype D] [DecidableEq A] [DecidableEq D]
    (ρ : Matrix (Fin n → A) (Fin n → A) ℂ) (σ : Matrix (Fin n → D) (Fin n → D) ℂ)
    (hp : ρ ∈ densities (Fin n → A)) (hq : σ ∈ densities (Fin n → D)) :
    pairState ρ σ ∈ densities (Fin n → A × D) := by
  have hh := product_density _ _ hp hq
  refine ⟨hh.1.submatrix _,?_⟩
  rw [← hh.2]
  exact (pairAxes (Fin n) A D).sum_comp (fun x => (ρ ⊗ₖ σ) x x)

lemma normalized (h : Multi.Data) (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    first n ε ∈ densities (Fin n → Input) ∧ second n ε ∈ densities (Fin n → Input) := by
  have hp : input n ε ∈ densities (Bits n) :=
    ⟨input_psd _ _,(reduced_trace _).trans
      (wState_norm hn _ (Real.sqrt_pos.mpr hε) (sqrt_lt_one hε'))⟩
  refine ⟨pair_density _ _ hp ?_,pair_density _ _ hp (tensor_density _ (fun _ => h.left.state))⟩
  have he : ket (zeroString n) = reduced (Matrix.single () (zeroString n) (1:ℂ)) := by
    ext i j
    by_cases h : i = zeroString n <;> by_cases h' : j = zeroString n <;> simp [ket,reduced,Matrix.mul_apply,h,h',Ne.symm]
  exact ⟨he.symm ▸ (posSemidef_self_mul_conjTranspose _),by simp [ket]⟩

def block (n : ℕ) (ε : ℝ) :=
  (matrixTriple (jointPowers (Fin n) channel) (first n ε) (second n ε)).1

def slots (n : ℕ) (ε : ℝ) :=
  ∑ t : Fin n, (matrixTriple channel (slot t (first n ε)) (slot t (second n ε))).1

theorem block_eq (h : Data) (h' : Multi.Data) (n : ℕ) (ε : ℝ) :
    block n ε = f n ε := by
  have hh := Compatible.lift (I:=Fin n) _ _ _ _ (compatible h)
  exact Compatible.first _ _ _ _ _ _ _ hh (tensor_psd _ (fun _ => h'.left.state.1))
    _ _ (input_psd n ε) (input_psd n ε)

theorem slots_eq (h : Data) (h' : Multi.Data) (n : ℕ) (ε : ℝ) :
    slots n ε = marginalSum n ε := by
  apply Finset.sum_congr rfl
  intro t _
  unfold first second ket
  rw [slot_pairState,slot_pairState,slot_single,slot_tensor_density _ _ (fun _ => h'.left.state)]
  have hp := slot_psd t _ (input_psd n ε)
  exact Compatible.first _ _ _ _ _ _ _ (compatible h) h'.left.state.1 _ _ hp hp

theorem violation (h : Data) (h' : Multi.Data) (hn : 2 ≤ n) :
    (∀ᶠ ε : ℝ in 𝓝[>] 0, slots n ε < block n ε) ∧
    Tendsto (fun ε => block n ε / slots n ε) (𝓝[>] 0) (𝓝 (((n:ℝ)+1)/2)) := by
  simp_rw [block_eq h h',slots_eq h h']
  exact (Spectral.violation hn).2.2

end InfoTheory.PaperProofs.QuantumMacQuantumCapacityRegion.Parallel.Extension

end
