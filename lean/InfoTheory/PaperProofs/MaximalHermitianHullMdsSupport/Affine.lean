module
public import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.BandTwo

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MaximalHermitianHullMds
open Finset Polynomial Module
variable {F : Type*} [Field F] [Fintype F] {q t m b c : ℕ}

namespace Data
variable (D : Data F q t)

/-- Vanishing of the conjugated generator tests for a fixed message,
viewed as linear constraints on the weight function. -/
def admissible (q t : ℕ) (f : F[X]) : Submodule F (F → F) where
  carrier := {w | ∀ j ≤ t, (∑ x : F, (w x * (f.eval x)^q)*x^j) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro w v hw hv j hj
    simp only [Pi.add_apply,add_mul,sum_add_distrib,hw j hj,hv j hj,add_zero]
  smul_mem' := by
    intro a w hw j hj
    simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    have he := hw j hj
    simp only [mul_assoc] at he
    rw [he,mul_zero]

theorem of_admissible {f : F[X]} (hf : f.natDegree ≤ t) (ha : D.a = 0)
    (hw : D.w ∈ admissible q t f) : D.InHull f := by
  refine ⟨hf,fun j hj => D.frob.injective ?_⟩
  rw [D.test_frob, map_zero]
  simp only [phi_eval, hw j hj, ha, zero_mul, ite_self, add_zero]

include D in
theorem higher_pair {f A B : F[X]} (hm : m < q)
    (ha : A.natDegree + t ≤ peak q m) (hb : (B*f).natDegree ≤ peak q m)
    (hz : ∀ i ∈ active q m, (B*f).coeff i = 0)
    (htop : A.natDegree+t < peak q m ∨ (B*f).coeff (peak q m) = 0) :
    (fun x => A.eval x * B.eval x ^ q) ∈ admissible q t f := by
  obtain ⟨hd,hc⟩ := active_drop hm hb hz
  let G := A * twisted q (B*f)
  have hpeak := peak_lt hm
  have hdeg : G.natDegree ≤ q*q-1-t := natDegree_mul_le.trans (by omega)
  have htop' : G.coeff (q*q-1-t) = 0 := by
    unfold G
    rw [show q*q-1-t = (peak q m-t) + (q*q-1-peak q m) by omega,
      coeff_mul_add_eq_of_natDegree_le
        (by omega : A.natDegree ≤ peak q m-t) hd,hc]
    rcases htop with h|h
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < peak q m-t),zero_mul]
    · rw [h,zero_pow D.pos.ne',mul_zero]
  intro j hj
  have he := (moments_iff D.card' D.bound (hdeg.trans (Nat.sub_le _ _)) 0).mpr ⟨hdeg,htop'⟩ j hj
  simp only [ite_self,add_zero] at he
  rw [← he]
  apply sum_congr rfl
  intro x _
  unfold G
  rw [eval_mul,twisted_eval D.card D.frob D.power (hb.trans_lt hpeak),eval_mul,mul_pow,mul_assoc]
  ring

theorem affine_lower (hm : m < q) (P L : F[X])
    (hdeg : ∀ i < c, (P*L^i).natDegree+t ≤ peak q m)
    (hw : ∀ f, (∀ i < c, ∀ j < c, i+j < c → (fun x => (P*L^i).eval x * ((P*L^j).eval x)^q) ∈ admissible q t f) →
      D.w ∈ admissible q t f)
    (htop : ∀ f : F[X], f.natDegree ≤ t → ∀ i < c, ∀ j < c, i+j < c →
      (P*L^i).natDegree+t < peak q m ∨ ((P*L^j)*f).coeff (peak q m) = 0)
    (ha : D.a = 0) :
    t+1 ≤ finrank F D.hull + c*(m*m) := by
  let T : F[X] →ₗ[F] (Fin c × ↥(active q m) → F) :=
    LinearMap.pi fun i => (lcoeff F i.2.val).comp (LinearMap.mulLeft F (P*L^i.1.val))
  have he : t+1 ≤ finrank F D.hull + Fintype.card (Fin c × ↥(active q m)) := by
    apply D.lower_of_tests T
    intro f hf hz
    apply D.of_admissible hf ha
    apply hw
    intro i hi j hj hij
    apply D.higher_pair hm (hdeg i hi)
      (natDegree_mul_le.trans ((Nat.add_le_add_left hf _).trans (hdeg j hj)))
      _ (htop f hf i hi j hj hij)
    exact fun r hr => congrFun hz (⟨j,hj⟩,⟨r,hr⟩)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at he
  exact he.trans (Nat.add_le_add_left (Nat.mul_le_mul_left c active_size) _)

end Data
end InfoTheory.PaperProofs.MaximalHermitianHullMds
