import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Product
import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Swap

/-! Concrete program registers for the padded simulator. The j-th
partial swap consumes the j-th program, leaving all other copies fresh. -/
noncomputable section
open Matrix Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Fresh
open Swap Product
open Recovery (Hist)
variable {D H : Type} [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] {m : ℕ}

abbrev Pool (m : ℕ) (D H : Type) := (D × H) × Hist m H
abbrev Rest (i : Fin m) (H : Type) := {j // j ≠ i} → H
def order (i : Fin m) (D H : Type) : Pool m D H ≃ (D × H × H) × Rest i H :=
  ((Equiv.refl (D × H)).prodCongr (Equiv.funSplitAt i H)).trans
    ((Equiv.prodAssoc _ _ _).symm.trans ((Equiv.prodAssoc _ _ _).prodCongr (Equiv.refl _)))

def wire (i : Fin m) (M : Op (D × H × H)) (R : Op (Rest i H)) : Op (Pool m D H) :=
  (M ⊗ₖ R).submatrix (order i D H) (order i D H)

def attach (i : Fin m) (M : Op (D × H × H)) := wire i M 1
def live (m : ℕ) (G : Op (D × H)) := G ⊗ₖ (1:Op (Hist m H))
def bank (D : Type) [DecidableEq D] (v : Fin m → Op H) :=
  (1:Op (D × H)) ⊗ₖ tensor (H:=fun _ => H) v
def sector (D : Type) [DecidableEq D] (i : Fin m) (P : Op H) :=
  bank D (fun j => if j=i then P else 1)

lemma wire_mul (i : Fin m) (M N : Op (D × H × H)) (R S : Op (Rest i H)) :
    wire i M R * wire i N S = wire i (M*N) (R*S) := by
  rw [wire,wire,wire,Matrix.submatrix_mul_equiv,← Matrix.mul_kronecker_mul]

lemma attach_mul (i : Fin m) (M N : Op (D × H × H)) :
    attach i M * attach i N = attach i (M*N) := by
  simp only [attach,wire_mul,one_mul]

lemma attach_star (i : Fin m) (M : Op (D × H × H)) :
    star (attach i M) = attach i (star M) := by
  simp only [attach,wire,star_eq_conjTranspose,conjTranspose_submatrix,
    conjTranspose_kronecker,conjTranspose_one]

lemma attach_proj (i : Fin m) {M : Op (D × H × H)} (h : IsStarProjection M) :
    IsStarProjection (attach i M) := by
  constructor
  · rw [IsIdempotentElem,attach_mul,h.isIdempotentElem.eq]
  rw [IsSelfAdjoint,attach_star,h.isSelfAdjoint.star_eq]

lemma attach_gen (i : Fin m) {M N : Op (D × H × H)} (h : Generator M N) :
    Generator (attach i M) (attach i N) := by
  refine ⟨attach_proj i h.proj,?_,?_,?_,?_⟩ <;>
    simp only [attach_star,h.adjoint,attach_mul,h.square,h.left,h.right]

lemma wire_tensor (i : Fin m) (T : Op D) (A : Op H) (v : Fin m → Op H) :
    wire i (T ⊗ₖ (A ⊗ₖ v i)) (tensor (H:=fun _ : {j // j ≠ i} => H) (fun j => v j.1)) =
      (T ⊗ₖ A) ⊗ₖ tensor (H:=fun _ => H) v := by
  ext x y
  have h := Fintype.prod_eq_mul_prod_subtype_ne (fun j => v j (x.2 j) (y.2 j)) i
  change T x.1.1 y.1.1 * (A x.1.2 y.1.2 * v i (x.2 i) (y.2 i)) *
    (∏ j : {j // j ≠ i}, v j.1 (x.2 j.1) (y.2 j.1)) =
    T x.1.1 y.1.1 * A x.1.2 y.1.2 * (∏ j, v j (x.2 j) (y.2 j))
  rw [h]
  ring

lemma wire_live (i : Fin m) (T : Op D) (A : Op H) :
    live m (T ⊗ₖ A) = attach i (T ⊗ₖ (A ⊗ₖ (1:Op H))) := by
  have h := wire_tensor i T A (fun _ => 1)
  simpa only [tensor_one] using! h.symm

lemma wire_sector (i : Fin m) (D : Type) [DecidableEq D] [Fintype D] (P : Op H) :
    sector D i P = attach i ((1:Op D) ⊗ₖ ((1:Op H) ⊗ₖ P)) := by
  have h := wire_tensor i (1:Op D) (1:Op H) (fun j => if j=i then P else 1)
  have he : (fun j : {j // j ≠ i} => if j.1=i then P else 1) = (fun _ => 1) := by
    funext j;exact if_neg j.property
  simpa only [he,tensor_one,ite_true,one_kronecker_one] using! h.symm

lemma wire_other (i j : Fin m) (hij : i ≠ j) (P : Op H) (M : Op (D × H × H)) :
    sector D j P * attach i M = attach i M * sector D j P := by
  have h := wire_tensor i (1:Op D) (1:Op H) (fun l => if l=j then P else 1)
  simp only [if_neg hij,one_kronecker_one] at h
  rw [sector,bank,← h,attach,wire_mul,wire_mul,mul_one,one_mul,mul_one,one_mul]

lemma bank_live (G : Op (D × H)) (v : Fin m → Op H) :
    bank D v * live m G = live m G * bank D v := by
  simp only [bank,live,← Matrix.mul_kronecker_mul,mul_one,one_mul]

lemma sector_bank (i : Fin m) (D : Type) [DecidableEq D] [Fintype D] {P : Op H}
    (hp : IsStarProjection P) :
    sector D i P * bank D (fun _ : Fin m => P) = bank D (fun _ : Fin m => P) := by
  rw [sector,bank,bank,← Matrix.mul_kronecker_mul,tensor_mul,one_mul]
  congr 2
  funext j
  split <;> simp [hp.isIdempotentElem.eq]

lemma bank_proj (D : Type) [DecidableEq D] [Fintype D] {P : Op H}
    (hp : IsStarProjection P) : IsStarProjection (bank D (fun _ : Fin m => P)) := by
  apply project_tensor (.one _)
  constructor
  · simp only [IsIdempotentElem,tensor_mul,hp.isIdempotentElem.eq]
  rw [IsSelfAdjoint,star_eq_conjTranspose,tensor_adjoint]
  simp only [← star_eq_conjTranspose,hp.isSelfAdjoint.star_eq]

def control (H : Type) [DecidableEq H] (T : Op D) := T ⊗ₖ (1:Op (H × H))
def active (T : Op D) (P : Op H) := T ⊗ₖ (P ⊗ₖ (1:Op H))
def physical (H : Type) [DecidableEq H] (T : Op D) := T ⊗ₖ flipOp H

def sectors (m : ℕ) (D : Type) [DecidableEq D] (P : Op H) := Set.range (fun i : Fin m => sector D i P)
def ready (P : Op H) (n : ℕ) (W : Op (Pool m D H)) :=
  ∀ j : Fin m, n ≤ j.val → sector D j P * W = W * sector D j P

lemma ready_gate (P : Op H) {W : Op (Pool m D H)} {n : ℕ} (h : ready P n W) (G : Op (D × H)) :
    ready P n (live m G*W) := by
  intro i hi
  rw [← Matrix.mul_assoc,show sector D i P * live m G = live m G * sector D i P from bank_live G _,
    Matrix.mul_assoc,h i hi,← Matrix.mul_assoc]

lemma ready_step (P : Op H) {W : Op (Pool m D H)} {n : ℕ} (h : ready P n W)
    (i : Fin m) (hi : i.val=n) (T : Op D) (θ : ℝ) :
    ready P (n+1) (kick θ (attach i (control H T)) (attach i (physical H T))*W) := by
  intro j hj
  have hij : i ≠ j := by intro e; rw [e] at hi; omega
  have hx : sector D j P * kick θ (attach i (control H T)) (attach i (physical H T)) =
      kick θ (attach i (control H T)) (attach i (physical H T)) * sector D j P := by
    simp only [kick,mul_add,mul_sub,add_mul,sub_mul,mul_smul_comm,smul_mul_assoc,
      mul_one,one_mul,wire_other i j hij]
  rw [← Matrix.mul_assoc,hx,Matrix.mul_assoc,h j (by omega),← Matrix.mul_assoc]

lemma sectors_proj (m : ℕ) (D : Type) [Fintype D] [DecidableEq D] {P : Op H}
    (hp : IsStarProjection P) : ∀ M ∈ sectors m D P, IsStarProjection M := by
  rintro _ ⟨i,rfl⟩
  change IsStarProjection (sector D i P)
  rw [wire_sector]
  exact attach_proj _ (project_tensor (.one _) (project_tensor (.one _) hp))

lemma avoids_live (m : ℕ) (P : Op H) (G : Op (D × H)) : avoids (sectors m D P) (live m G) := by
  rintro _ ⟨i,rfl⟩
  exact bank_live _ _

lemma step {W Y : Op (Pool m D H)} {n : ℕ} {θ : ℝ} {v : H → ℂ} (hv : star v ⬝ᵥ v=1)
    (i : Fin m) (hi : i.val=n) {T : Op D} (ht : IsStarProjection T)
    (h : Coupled (bank D (fun _ => vecMulVec v (star v))) (sectors m D (vecMulVec v (star v))) θ n W Y)
    (hw : ready (vecMulVec v (star v)) n W) :
    let P := vecMulVec v (star v)
    Coupled (bank D (fun _ => P)) (sectors m D P) θ (n+1)
      (kick θ (attach i (control H T)) (attach i (physical H T))*W)
      (kick θ (live m (T ⊗ₖ P)) (live m (T ⊗ₖ P))*Y) := by
  intro P
  have hp := pure_projector v hv
  obtain ⟨_,hg,hb,_,hs⟩ := controlled T ht v hv
  refine h.swap (attach_gen i hg) (project_tensor (project_tensor ht hp) (.one _))
    (P:=sector D i P) ⟨i,rfl⟩ ?_ ?_ (avoids_live _ _ _)
  · rw [← Matrix.mul_assoc,hw i hi.ge,Matrix.mul_assoc,sector_bank _ _ hp]
  rw [wire_sector,wire_live i]
  simp only [attach_mul,physical,P,hs]

lemma live_mul (m : ℕ) (M N : Op (D × H)) :
    live m M*live m N = live m (M*N) := by
  simp only [live,← Matrix.mul_kronecker_mul,one_mul]

lemma live_kick (m : ℕ) (M : Op (D × H)) (θ : ℝ) :
    live m (kick θ M M) = kick θ (live m M) (live m M) := by
  unfold live kick
  rw [← Matrix.one_kronecker_one (α:=ℂ) (m:=D × H) (n:=Hist m H)]
  ext x y
  simp only [kroneckerMap_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

lemma live_unitary (m : ℕ) {G : Op (D × H)} (h : G ∈ unitary _) :
    live m G ∈ unitary _ := by
  have hs : star (live m G) = live m (star G) := by
    simp only [live,star_eq_conjTranspose,conjTranspose_kronecker,conjTranspose_one]
  constructor <;> rw [hs,live_mul] <;> simp only [h.1,h.2,live,one_kronecker_one]

def Matched (θ : ℝ) (n : ℕ) (W : Op (Pool m D H)) (Y : Op H → Op (D × H)) :=
  ∀ v : H → ℂ, star v ⬝ᵥ v = 1 →
    let P := vecMulVec v (star v)
    Coupled (bank D (fun _ => P)) (sectors m D P) θ n W (live m (Y P)) ∧ ready P n W

lemma amplify {W : Op (Pool m D H)} {Y : Op H → Op (D × H)} {n : ℕ} {θ : ℝ}
    (h : Matched θ n W Y) {T : Op D} (ht : IsStarProjection T)
    (b : ℕ) (hroom : n+b ≤ m) :
    ∃ V : Op (Pool m D H), Matched θ (n+b) V (fun P =>
      kick θ (T ⊗ₖ P) (T ⊗ₖ P)^b * Y P) := by
  induction b with
  | zero =>
    simp only [pow_zero,one_mul,Nat.add_zero]
    exact ⟨_,h⟩
  | succ b ih =>
    obtain ⟨V,hV⟩ := ih (by omega)
    let i : Fin m := ⟨n+b,by omega⟩
    refine ⟨kick θ (attach i (control H T)) (attach i (physical H T))*V,?_⟩
    intro v hv P
    obtain ⟨h₀,h₁⟩ := hV v hv
    refine ⟨?_,ready_step P h₁ i rfl T θ⟩
    dsimp only
    rw [pow_succ',Matrix.mul_assoc,← live_mul,live_kick]
    exact step hv i rfl ht h₀ h₁
/-- A circuit on D × H. The projector on D controls each call. The
unknown reflection is self-adjoint, so inverse calls have the same form.
D includes all coherent history and workspace registers. -/
inductive Uses (D H : Type) [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] :
    ℕ → (Op H → Op (D × H)) → Prop
  | start : Uses D H 0 (fun _ => 1)
  | gate {n Y} (G : Op (D × H)) (hg : G ∈ unitary _) :
      Uses D H n Y → Uses D H n (fun P => G*Y P)
  | query {n Y} (T : Op D) (ht : IsStarProjection T) :
      Uses D H n Y → Uses D H (n+1) (fun P => (1-2*(T ⊗ₖ P))*Y P)

lemma realize {Q b : ℕ} (hb : 0 < b)
    {Y : Op H → Op (D × H)} (hy : Uses D H Q Y) (hroom : Q*b ≤ m) :
    ∃ W : Op (Pool m D H), Matched (Real.pi/b) (Q*b) W Y := by
  induction hy with
  | start =>
    refine ⟨1,?_⟩
    intro v hv P
    rw [Nat.zero_mul,show live m (1:Op (D × H)) = 1 by rw [live,one_kronecker_one]]
    exact ⟨.start,fun i _ => by rw [mul_one,one_mul]⟩
  | gate G hg _ ih =>
    obtain ⟨W,hw⟩ := ih hroom
    refine ⟨live m G * W,?_⟩
    intro v hv P
    obtain ⟨hc,hr⟩ := hw v hv
    dsimp only
    rw [← live_mul]
    exact ⟨hc.gate (live_unitary m hg) (avoids_live m P G),ready_gate P hr G⟩
  | query T ht _ ih =>
    rw [Nat.succ_mul] at hroom ⊢
    obtain ⟨W,hw⟩ := ih (by omega)
    obtain ⟨V,hV⟩ := amplify hw ht b hroom
    refine ⟨V,?_⟩
    intro v hv P
    have hp : IsStarProjection (T ⊗ₖ P) := project_tensor ht (pure_projector v hv)
    dsimp only
    rw [← exact_reflection hp hb]
    exact hV v hv

lemma live_effect (m : ℕ) {E : Op (D × H)} (he : 0 ≤ E) (he' : E ≤ 1) :
    ‖live m E‖ ≤ 1 := by
  have hp : 0 ≤ live m E :=
    (he.posSemidef.kronecker Matrix.PosSemidef.one).nonneg
  rw [CStarAlgebra.norm_le_one_iff_of_nonneg _ hp,← sub_nonneg]
  have h : 1-live m E=live m (1-E) := by
    unfold live
    rw [← Matrix.one_kronecker_one (α:=ℂ) (m:=D × H) (n:=Hist m H)]
    ext
    simp only [kroneckerMap_apply,Matrix.sub_apply,sub_mul]
  rw [h]
  exact ((sub_nonneg.mpr he').posSemidef.kronecker Matrix.PosSemidef.one).nonneg

lemma live_star (m : ℕ) (G : Op (D × H)) : star (live m G) = live m (star G) := by
  simp only [live,star_eq_conjTranspose,conjTranspose_submatrix,
    conjTranspose_kronecker,conjTranspose_one]

theorem fixed_program [Nonempty D] [Nonempty H] {Q b : ℕ} (hb : 0 < b)
    {Y : Op H → Op (D × H)} (hy : Uses D H Q Y) :
    ∃ W : Op (Pool (Q*b) D H), W ∈ unitary _ ∧
      ∀ v : H → ℂ, star v ⬝ᵥ v=1 →
      ∀ E : Op (D × H), 0 ≤ E → E ≤ 1 →
      let P := vecMulVec v (star v)
      let J := bank D (fun _ : Fin (Q*b) => P)
      ‖J*(star W*live (Q*b) E*W-live (Q*b) (star (Y P)*E*Y P))*J‖ ≤
        4*Real.pi^2*Q/b := by
  obtain ⟨W,hw⟩ := realize hb hy (m:=Q*b) le_rfl
  refine ⟨W,?_,?_⟩
  · let i := Classical.arbitrary H
    exact (hw (Pi.single i 1) (by simp [dotProduct,Pi.single_apply])).1.unit
  intro v hv E hE hE' P J
  have hp := pure_projector v hv
  have h := simulation_bound hb (sectors_proj _ D hp) (bank_proj D hp)
    (hw v hv).1 (avoids_live _ _ E) (live_effect _ hE hE')
  simp only [live_star,live_mul] at h
  exact h

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Fresh
