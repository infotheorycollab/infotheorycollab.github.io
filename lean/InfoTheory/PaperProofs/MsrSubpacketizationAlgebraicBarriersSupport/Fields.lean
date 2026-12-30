module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Code
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Clifford
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.Algebra.Order.Archimedean.Basic

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Transfer
open Module
variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {s b m n r p d : ℕ}

def binary (C : Family F V I 2 b) : Power F V I 2 b where
  toFamily := C
  X i := (C.A i 1).toLinearMap
  unit i := (Module.End.isUnit_iff _).mpr (C.A i 1).bijective
  power i t := by
    have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with rfl|rfl
    · rw [C.identity i 0 rfl];rfl
    exact (pow_one _).symm

def Seed (F : Type) [Field F] (s b m : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : FiniteDimensional F V)
    (I : Type) (_ : Fintype I), Fintype.card I = m ∧ Nonempty (Power F V I s b)

def LinearSize (p d s b m n r : ℕ) : Prop :=
  ∃ e : ℕ, 0 < e ∧ ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : CharP F p),
    Fintype.card F = (p^d)^e ∧ Fintype.card F ≤ (p^d * threshold m s (b*s) 1) * n ∧
    Achieves F n r s ((b*s)^groups n m)

theorem affine (hn : 1 ≤ n) (m s L : ℕ) :
    threshold m s L n ≤ threshold m s L 1 * n := by
  let a := (m+1)*2^m*(m*s*(L*L))
  let c := expense m (L*L)*2
  change a+n*c+1 ≤ (a+1*c+1)*n
  rw [one_mul,add_mul,add_mul,one_mul,mul_comm n c]
  have h := Nat.mul_le_mul_left a hn
  omega

theorem linear_size [Fact p.Prime] (hd : 0 < d) (hp : 3 ≤ p^d)
    (hm : 0 < m) (hn : 1 ≤ n) (r : ℕ)
    (seed : ∀ (F : Type) [Field F] [Fintype F] [CharP F p], 3 ≤ Fintype.card F → Seed F s b m) :
    LinearSize p d s b m n r := by
  obtain ⟨u,hu,hq⟩ := exists_nat_pow_near (show 1 ≤ threshold m s (b*s) n by
    unfold threshold;omega) (show 1 < p^d by omega)
  let K := GaloisField p (d*(u+1))
  let : Fintype K := Fintype.ofFinite _
  have hc : Fintype.card K = (p^d)^(u+1) := by
    unfold K
    rw [← Nat.card_eq_fintype_card,GaloisField.card p _ (Nat.mul_ne_zero hd.ne' (Nat.succ_ne_zero u)),pow_mul]
  have h3 : 3 ≤ Fintype.card K := hc.symm ▸ hp.trans
    (by simpa only [pow_one] using Nat.pow_le_pow_right (n := p^d) (by omega) (show 1 ≤ u+1 by omega))
  refine ⟨u+1,by omega,K,inferInstance,inferInstance,inferInstance,hc,?_,?_⟩
  · rw [hc,pow_succ',mul_assoc]
    exact Nat.mul_le_mul_left _ (hu.trans (affine hn _ _ _))
  obtain ⟨W,_,_,_,J,_,hJ,⟨C⟩⟩ := seed K h3
  rw [← hJ]
  exact transfer C n r (by omega) (by rw [hJ,hc];exact hq)

theorem clifford (h : ℕ) (hn : 1 ≤ n) (r : ℕ) :
    LinearSize 2 2 2 (2^h) (2*(h+1)+1) n r := by
  apply linear_size (by decide) (by decide) (by omega) hn
  intro K _ _ _ hq
  obtain ⟨W,_,_,_,J,_,C,hm,_⟩ := even_field_realizes hq h
  exact ⟨W,_,_,_,J,_,hm,⟨binary C⟩⟩

theorem six_binary (seed : ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
    3 ≤ Fintype.card K → Seed K 2 3 5) (hn : 1 ≤ n) (r : ℕ) :
    LinearSize 2 2 2 3 5 n r :=
  linear_size (by decide) (by decide) (by decide) hn r seed

theorem six_ternary (seed : ∀ (K : Type) [Field K] [Fintype K] [CharP K 5],
    3 ≤ Fintype.card K → Seed K 3 2 5) (hn : 1 ≤ n) (r : ℕ) :
    LinearSize 5 1 3 2 5 n r := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact linear_size (by decide) (by decide) (by decide) hn r seed

