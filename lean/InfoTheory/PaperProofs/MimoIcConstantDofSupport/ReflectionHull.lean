import InfoTheory.PaperProofs.MimoIcConstantDofSupport.AttainableReciprocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A triangular description of the lower hull. The two inequalities bound
every attainable point, and the intermediate point is attained. -/
noncomputable section
namespace InfoTheory.PaperProofs.MimoIcConstantDof.Reflection

variable {K M N a b c d L H : ℕ}

/-- Lower hull with vertices (0,0), (aL,bL), (aL+cH,bL+aH).
One of the last two steps may be vertical, or have length zero. -/
structure Hull (K M N a b c L H : ℕ) : Prop where
  tx : M = a*L + c*H
  rx : N = b*L + a*H
  mid : ∃ p : DimensionPair M N, Attainable K M N p ∧ p.1.val = a*L ∧ p.2.val = b*L
  bounds : ∀ p : DimensionPair M N, Attainable K M N p →
    b*p.1.val ≤ a*p.2.val ∧ c*N+a*p.1.val ≤ a*M+c*p.2.val

theorem Hull.reciprocal (h : Hull K M N a b c L H) : Hull K N M a c b H L := by
  refine ⟨by rw [h.rx,add_comm],by rw [h.tx,add_comm],?_,?_⟩
  · obtain ⟨⟨x,y⟩,hp,hx,hy⟩ := h.mid
    dsimp only at hx hy
    let u : Fin (N+1) := ⟨a*H,by have := h.rx; omega⟩
    let v : Fin (M+1) := ⟨c*H,by have := h.tx; omega⟩
    exact ⟨(u,v),Reflection.reciprocal
      (show a*H+y.val=N by rw [hy,h.rx,add_comm])
      (show c*H+x.val=M by rw [hx,h.tx,add_comm]) hp,rfl,rfl⟩
  · rintro ⟨x,y⟩ hp
    let u : Fin (M+1) := ⟨M-y.val,by omega⟩
    let v : Fin (N+1) := ⟨N-x.val,by omega⟩
    have hu : u.val+y.val=M := by dsimp [u]; omega
    have hv : v.val+x.val=N := by dsimp [v]; omega
    obtain ⟨h₁,h₂⟩ := h.bounds (u,v) (Reflection.reciprocal hu hv hp)
    dsimp only at h₁ h₂ ⊢
    constructor
    · linarith only [h₂,congrArg (a * ·) hu,congrArg (c * ·) hv]
    · linarith only [h₁,congrArg (b * ·) hu,congrArg (a * ·) hv]

def Family (K a b c : ℕ) : Prop :=
  ∀ L H : ℕ, Hull K (a*L+c*H) (b*L+a*H) a b c L H

theorem base_family (hK : 0 < K) : Family K 1 (K-1) 0 := by
  intro L H
  refine ⟨rfl,rfl,?_,?_⟩
  · refine ⟨(⟨L,by simp⟩,⟨(K-1)*L,by omega⟩),automatic le_rfl,by simp,rfl⟩
  · rintro ⟨x,y⟩ hp
    have h := necessary_count (D:=0) hK (by omega) (by simp) hp
    simp only [zero_add] at h
    simp only [one_mul,zero_mul,zero_add,add_zero] at *
    exact ⟨h,by omega⟩

theorem step_family (hK : 0 < K) (h : Family K c a d)
    (hc : d+a = (K-1)*c) (ha : c+b = (K-1)*a) : Family K a b c := by
  intro L H
  let M := a*L+c*H
  let N := b*L+a*H
  let D := c*L+d*H
  have hD : D+N = (K-1)*M := by
    unfold M N D
    rw [mul_add,← mul_assoc,← mul_assoc,← ha,← hc]
    ring
  have ht := h L H
  refine ⟨rfl,rfl,?_,?_⟩
  · obtain ⟨⟨u,x⟩,hp,hu,hx⟩ := ht.mid
    dsimp only at hu hx
    let y : Fin (N+1) := ⟨b*L,by unfold N; omega⟩
    have he : u.val+y.val = (K-1)*x.val := by
      rw [hx,hu,← mul_assoc,← ha,add_mul]
    exact ⟨(x,y),attainable_of_reverse hD.le hp he.ge,hx,rfl⟩
  · rintro ⟨x,y⟩ hp
    have h₀ := necessary_count (D:=D) hK (by omega) hD.ge hp
    let u : Fin (D+1) := ⟨(K-1)*x.val-y.val,by omega⟩
    have hp' : Attainable K D M (u,x) := by
      by_cases hxy : y.val ≤ (K-1)*x.val
      · exact reverse_of_attainable (by omega) hD.ge hp (by dsimp [u]; omega)
      · apply automatic
        rw [show u.val = 0 by dsimp [u]; omega,mul_zero]
        exact Nat.zero_le _
    obtain ⟨h₁,h₂⟩ := ht.bounds (u,x) hp'
    change a*u.val ≤ c*x.val at h₁
    change d*M+c*u.val ≤ c*D+d*x.val at h₂
    have hh : (K-1)*x.val ≤ u.val+y.val := by dsimp [u]; omega
    change b*x.val ≤ a*y.val ∧ c*N+a*x.val ≤ a*M+c*y.val
    constructor
    · linarith only [h₁,Nat.mul_le_mul_left a hh,congrArg (· * x.val) ha]
    · linarith only [h₂,Nat.mul_le_mul_left c hh,congrArg (· * M) hc,
        congrArg (· * x.val) hc,congrArg (· * c) hD]

open Lean in
run_cmd do
  for decl in #[``Hull.reciprocal,``base_family,``step_family] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext,``Classical.choice,``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.MimoIcConstantDof.Reflection
