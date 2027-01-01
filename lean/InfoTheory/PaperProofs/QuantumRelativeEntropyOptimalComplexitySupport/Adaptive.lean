import InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexitySupport.Dilate

/-! Deferred measurement for arbitrary finite trace-preserving instruments.
Classical feedback registers belong to D alongside quantum memory. -/
noncomputable section
open Matrix Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator
namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Adaptive
open Fresh Dilate
open Recovery (Op)
variable {I D B H : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype H] [DecidableEq H] [Fintype B] [DecidableEq B]

def pull (K : I → Op D) (X : Op D) := ∑ i, (K i)ᴴ*X*K i

inductive Run (D H : Type) [Fintype D] [DecidableEq D] [Fintype H] [DecidableEq H] :
    ℕ → (Op H → Op (D × H) → Op (D × H)) → Prop
  | start : Run D H 0 (fun _ X => X)
  | step {n F} {I : Type} [Fintype I] (K : I → Op (D × H))
      (hk : pull K 1=1) : Run D H n F → Run D H n (fun P X => F P (pull K X))
  | query {n F} (T : Op D) (ht : IsStarProjection T) :
      Run D H n F → Run D H (n+1) (fun P X =>
        let U := 1-2*(T ⊗ₖ P)
        F P (Uᴴ*X*U))

/-- Observables on discarded registers are identities, up to wire order. -/
inductive Discard : {A B : Type} → [Fintype A] → [DecidableEq A] →
    [Fintype B] → [DecidableEq B] → (Op (A × H) → Op (B × H)) → Prop
  | same (A : Type) [Fintype A] [DecidableEq A] : Discard (A:=A) id
  | extra (A I : Type) [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
      [Nonempty I] : Discard (A:=A) (up I)
  | join {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      [Fintype C] [DecidableEq C] {F : Op (A × H) → Op (B × H)}
      {G : Op (B × H) → Op (C × H)} :
      Discard G → Discard F → Discard (G ∘ F)

structure Lift (L : Op (D × H) → Op (B × H)) : Prop where
  wires : Discard L
  one : L 1=1
  mono : Monotone L
  zero : L 0=0
  mul (X Y) : L (X*Y)=L X*L Y
  adj (X) : L Xᴴ=(L X)ᴴ
  sum {I : Type} [Fintype I] (K : I → Op (D × H)) : L (∑ i, K i)=∑ i, L (K i)
  ctrl (T : Op D) : IsStarProjection T → ∃ S : Op B, IsStarProjection S ∧
    ∀ P : Op H, L (1-2*(T ⊗ₖ P))=1-2*(S ⊗ₖ P)

lemma lifting [Nonempty I] : Lift (D:=D) (H:=H) (up I) := by
  refine ⟨.extra _ _,up_one,?_,?_,up_mul,up_star,fun K => up_sum K,?_⟩
  · intro X Y h
    rw [← sub_nonneg] at h ⊢
    have hp := (Matrix.PosSemidef.one (n:=I)).kronecker h.posSemidef
    have ht := hp.submatrix (Equiv.prodAssoc I D H)
    have he : up I Y-up I X=up I (Y-X) := by ext; simp [up,mul_sub]
    rw [he]
    exact ht.nonneg
  · ext
    simp [up]
  intro T ht
  exact ⟨(1:Op I) ⊗ₖ T,Swap.project_tensor (by constructor <;> simp [IsIdempotentElem,
    IsSelfAdjoint]) ht,up_control T⟩

lemma Lift.compose {A : Type} [Fintype A] [DecidableEq A]
    {L : Op (D × H) → Op (B × H)} {G : Op (B × H) → Op (A × H)}
    (h : Lift G) (g : Lift L) : Lift (G ∘ L) where
  wires := .join h.wires g.wires
  one := by simp [g.one,h.one]
  zero := by simp [g.zero,h.zero]
  mono := h.mono.comp g.mono
  mul := by simp [g.mul,h.mul]
  adj := by simp [g.adj,h.adj]
  sum := by intro I _ K; simp only [Function.comp_apply,g.sum,h.sum]
  ctrl T ht := by
    obtain ⟨S,hs,h₁⟩ := g.ctrl T ht
    obtain ⟨R,hr,h₂⟩ := h.ctrl S hs
    exact ⟨R,hr,by simp [h₁,h₂]⟩

lemma defer [Nonempty D] {n : ℕ} {F : Op H → Op (D × H) → Op (D × H)}
    (hrun : Run D H n F) :
    ∃ (B : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Nonempty B)
      (L : Op (D × H) → Op (B × H)) (J : Matrix (B × H) (D × H) ℂ)
      (Y : Op H → Op (B × H)), Lift L ∧ Jᴴ*J=1 ∧ Uses B H n Y ∧
      ∀ P X, F P X=Jᴴ*((Y P)ᴴ*L X*Y P)*J := by
  induction hrun with
  | start =>
    refine ⟨D,inferInstance,inferInstance,inferInstance,id,1,fun _ => 1,?_,by simp,.start,
      by simp⟩
    exact ⟨.same _,rfl,monotone_id,rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,
      fun T h => ⟨T,h,fun _ => rfl⟩⟩
  | query T ht _ ih =>
    obtain ⟨B,fb,db,nb,L,J,Y,hl,hj,hy,h⟩ := ih
    obtain ⟨S,hs,he⟩ := hl.ctrl T ht
    refine ⟨B,fb,db,nb,L,J,_,hl,hj,Uses.query S hs hy,?_⟩
    intro P X
    simp only [h,hl.mul,hl.adj,he,conjTranspose_mul,Matrix.mul_assoc]
  | @step n F I fi K hk _ ih =>
    classical
    obtain ⟨B,fb,db,nb,L,J,Y,hl,hj,hy,h⟩ := ih
    have he (X) : L (pull K X)=pull (L ∘ K) (L X) := by
      simp only [pull,hl.sum,hl.mul,hl.adj,Function.comp_apply]
    have ht := he 1
    rw [hk,hl.one] at ht
    obtain ⟨G,hg,hG⟩ := enlarge (L ∘ K) (by simpa [pull] using ht.symm)
    let V : Matrix (Space (Option I) B H) (B × H) ℂ := put none
    have hv : Vᴴ*V=1 := by simp [V,put_pair]
    refine ⟨Option I × B,inferInstance,inferInstance,inferInstance,up (Option I) ∘ L,V*J,_,
      lifting.compose hl,?_,Uses.gate G hg (up_uses hy),?_⟩
    · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Vᴴ,hv,Matrix.one_mul,hj]
    intro P X
    have hu : up (Option I) (Y P)*V=V*Y P := up_put _ _
    have hv' := congrArg Matrix.conjTranspose hu
    rw [conjTranspose_mul,conjTranspose_mul] at hv'
    have hg' : Vᴴ*(Gᴴ*up (Option I) (L X)*G)*V = pull (L ∘ K) (L X) := hG _
    simp only [h,he,← hg',Function.comp_apply,conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (up (Option I) (Y P)) V J,hu]
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ Vᴴ (up _ _)ᴴ,hv']
    simp only [Matrix.mul_assoc]
open Simulate Observation Program MeasureTheory
open Recovery (GroupE uniform)
attribute [local instance] Recovery.compact_unitaries Recovery.group_measurable Recovery.group_borel
variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]
  [Nonempty A] [Nonempty D] [Nonempty E] {Q : ℕ}

def mean (m : ℕ) (d : D) (e : E) (z : ℂ) (X : Matrix D E ℂ)
    (F : Op (Aux D E) → Work A D E → Work A D E) (M T : Work A D E) (g : GroupE E) :=
  avg m (fun k => (F (Observation.pure (vector d e (rotate X g) (z^k))) M*T).trace.re)

theorem simulator (d : D) (e : E) {δ : ℝ} (hd : 0 < δ) (h1 : δ ≤ 1)
    {F : Op (Aux D E) → Work A D E → Work A D E}
    (hr : Run A (Aux D E) Q F) :
    ∃ (m : ℕ) (B : Type) (_ : Fintype B) (_ : DecidableEq B) (_ : Nonempty B)
      (L : Work A D E → Work B D E) (J : Matrix (B × Aux D E) (A × Aux D E) ℂ)
      (K : ∀ j, Operators m j D E) (W : Op (Pool m B (Aux D E))) (z : ℂ),
      (m:ℝ) ≤ (4*Real.pi^2+1)*Q^2/δ ∧ Lift L ∧ Jᴴ*J=1 ∧
      W ∈ unitary _ ∧ IsPrimitiveRoot z (m+1) ∧
      (∀ j, (∑ i, (K j i)ᴴ*K j i)=(Program.prob m j:ℂ) • 1) ∧
      ∀ ρ : Op D, ρ.PosSemidef → ρ.rank ≤ Fintype.card E → ρ.trace=1 →
      ∃ X : Matrix D E ℂ, X*Xᴴ=ρ ∧
        (∀ (g : GroupE E) (k : ℕ), validReflection d e ρ
          (Observation.pure (vector d e (rotate X g) (z^k)))) ∧
        ∀ M T : Work A D E, 0 ≤ M → M ≤ 1 → T.PosSemidef → T.trace=1 →
          Integrable (mean m d e z X F M T) (uniform E) ∧
          |observe W (L M) (J*T*Jᴴ) (output K ρ) -
            ∫ g, mean m d e z X F M T g ∂uniform E| ≤ δ := by
  obtain ⟨b,hb,hδ,hm⟩ := charge Q hd h1
  obtain ⟨B,fb,db,nb,L,J,Y,hl,hj,hy,h⟩ := defer hr
  obtain ⟨K,W,z,hw,hz,hk,hs⟩ := coherent d e hb hy
  refine ⟨Q*b,B,fb,db,nb,L,J,K,W,z,hm,hl,hj,hw,hz,hk,?_⟩
  intro ρ hp hrank htr
  obtain ⟨X,hX,hv,he⟩ := hs ρ hp hrank htr
  refine ⟨X,hX,hv,?_⟩
  intro M T h0 hm' ht ht'
  have hid (P) : (F P M*T).trace.re = direct (Y P) (L M) (J*T*Jᴴ) := by
    rw [h,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.trace_mul_comm Jᴴ]
    simp only [direct,star_eq_conjTranspose,Matrix.mul_assoc]
  have eq : mean (Q*b) d e z X F M T=ideal (Q*b) d e z X Y (L M) (J*T*Jᴴ) := by
    funext g
    simp only [mean,ideal,hid]
  rw [eq]
  refine ⟨ideal_int _ _ _ _ X hy _ _,(he _ _ ?_ ?_ (ht.mul_mul_conjTranspose_same J) ?_).trans hδ⟩
  · simpa only [hl.zero] using hl.mono h0
  · simpa only [hl.one] using hl.mono hm'
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,hj,Matrix.one_mul,ht']
end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Adaptive
