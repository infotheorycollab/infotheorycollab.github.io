module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Clifford
public import Mathlib.Data.Nat.Factorization.Basic

/-! Five graph spaces via an invertible commutator. Two- and three-dimensional
weighted shifts suffice, since direct sums preserve all required identities.
This also treats the binary-characteristic case without roots of unity. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
open Module
variable {F V W : Type} [Field F] [AddCommGroup V] [Module F V]
variable [AddCommGroup W] [Module F W]

def Regular (X Y : V ≃ₗ[F] V) := ∀ x, X (Y x) = Y (X x) → x = 0

namespace Regular
variable {X Y : V ≃ₗ[F] V}

theorem swap (h : Regular X Y) : Regular Y X := fun x e => h x e.symm

theorem inv (h : Regular X Y) : Regular X.symm Y := by
  intro x e
  have he : X (Y (X.symm x)) = Y (X (X.symm x)) := by
    rw [← e, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  simpa using congrArg X (h _ he)

theorem invert (h : Regular X Y) : Regular X.symm Y.symm := h.inv.swap.inv.swap

end Regular

structure Pair (F V : Type) [Field F] [AddCommGroup V] [Module F V] where
  X : V ≃ₗ[F] V
  Y : V ≃ₗ[F] V
  xf : ∀ x, X x = x → x = 0
  yf : ∀ x, Y x = x → x = 0
  diff : ∀ x, X x = Y x → x = 0
  reg : Regular X Y

namespace Pair
variable (B : Pair F V)

def inverse : Pair F V where
  X := B.X.symm
  Y := B.Y.symm
  xf x h := B.xf x ((congrArg B.X h.symm).trans (B.X.apply_symm_apply x))
  yf x h := B.yf x ((congrArg B.Y h.symm).trans (B.Y.apply_symm_apply x))
  diff x h := by
    have he : B.X (B.X.symm x) = B.Y (B.X.symm x) := by rw [B.X.apply_symm_apply, h]; simp
    simpa using congrArg B.X (B.diff _ he)
  reg := B.reg.invert

def prod (C : Pair F W) : Pair F (V × W) where
  X := B.X.prodCongr C.X
  Y := B.Y.prodCongr C.Y
  xf _ h := Prod.ext (B.xf _ (congrArg Prod.fst h)) (C.xf _ (congrArg Prod.snd h))
  yf _ h := Prod.ext (B.yf _ (congrArg Prod.fst h)) (C.yf _ (congrArg Prod.snd h))
  diff _ h := Prod.ext (B.diff _ (congrArg Prod.fst h)) (C.diff _ (congrArg Prod.snd h))
  reg _ h := Prod.ext (B.reg _ (congrArg Prod.fst h)) (C.reg _ (congrArg Prod.snd h))

variable [FiniteDimensional F V]

def subId (X : V ≃ₗ[F] V) (h : ∀ x, X x = x → x = 0) : V ≃ₗ[F] V :=
  LinearEquiv.ofInjectiveEndo (X.toLinearMap - LinearMap.id)
    ((injective_iff_map_eq_zero _).mpr fun x hx => h x (sub_eq_zero.mp hx))

theorem shifted : Regular (subId B.X B.xf) (subId B.Y B.yf) := by
  intro x e
  apply B.reg
  change B.X (B.Y x - x) - (B.Y x - x) = B.Y (B.X x - x) - (B.X x - x) at e
  rw [map_sub, map_sub] at e
  calc
    _ = B.X (B.Y x) - B.X x - (B.Y x - x) + (B.Y x - x) + B.X x := by abel
    _ = _ := by rw [e]; abel

def L (X Y : V ≃ₗ[F] V) := Y.trans X.symm
def R (X Y : V ≃ₗ[F] V) := X.symm.trans Y

omit [FiniteDimensional F V] in
theorem different {X Y : V ≃ₗ[F] V} (h : Regular X Y) (x : V)
    (he : L X Y x = R X Y x) : x = 0 := h.inv x he

def lowerP := L (subId B.X B.xf) (subId B.Y B.yf)
def lowerQ := R (subId B.X B.xf) (subId B.Y B.yf)

def slope : Option (Option Unit) → V ≃ₗ[F] V
  | none => LinearEquiv.refl F V
  | some none => B.X
  | some (some _) => B.Y

theorem lower (j : Option (Option Unit)) (x : V) :
    B.lowerP x - B.lowerQ x + B.lowerQ (B.slope j x) = B.slope j (B.lowerP x) := by
  suffices he : B.lowerQ (B.slope j x - x) = B.slope j (B.lowerP x) - B.lowerP x by
    rw [map_sub] at he
    calc
      _ = B.lowerP x + (B.lowerQ (B.slope j x) - B.lowerQ x) := by abel
      _ = _ := by rw [he]; abel
  rcases j with _|(_|j)
  · simp [slope]
  · let X := subId B.X B.xf
    let Y := subId B.Y B.yf
    change Y (X.symm (X x)) = X (X.symm (Y x))
    simp
  · let X := subId B.X B.xf
    let Y := subId B.Y B.yf
    change Y (X.symm (Y x)) = Y (X.symm (Y x))
    rfl

theorem upper (j : Option (Option Unit)) (x : V) :
    B.inverse.lowerP (B.slope j x) =
      B.slope j (B.inverse.lowerQ x +
        (B.inverse.lowerP (B.slope j x) - B.inverse.lowerQ (B.slope j x))) := by
  have e := B.inverse.lower j (B.slope j x)
  have he : B.inverse.slope j = (B.slope j).symm := by rcases j with _|(_|j) <;> rfl
  rw [he, LinearEquiv.symm_apply_apply, add_comm] at e
  rw [e, LinearEquiv.apply_symm_apply]

def diagP : Option (Option Unit) → V ≃ₗ[F] V
  | none => L B.X B.Y
  | some none => B.Y
  | some (some _) => B.X

def diagQ : Option (Option Unit) → V ≃ₗ[F] V
  | none => R B.X B.Y
  | some none => B.Y
  | some (some _) => B.X

omit [FiniteDimensional F V] in
theorem diagonal_other (i j : Option (Option Unit)) (h : i ≠ j) (x : V) :
    B.diagQ i (B.slope j x) = B.slope j (B.diagP i x) := by
  rcases i with _|(_|⟨⟩) <;> rcases j with _|(_|⟨⟩) <;>
    first | contradiction | simp [diagQ,diagP,slope,R,L]

omit [FiniteDimensional F V] in
theorem diagonal_self (i : Option (Option Unit)) (x : V)
    (he : B.diagQ i (B.slope i x) = B.slope i (B.diagP i x)) : x = 0 := by
  rcases i with _|(_|i)
  · exact B.reg.inv x he.symm
  · exact B.reg x he.symm
  · exact B.reg x he

def graphP : Option (Option (Option (Option Unit))) → V ≃ₗ[F] V
  | none => B.lowerP
  | some none => B.inverse.lowerQ
  | some (some i) => B.diagP i

def graphQ : Option (Option (Option (Option Unit))) → V ≃ₗ[F] V
  | none => B.lowerQ
  | some none => B.inverse.lowerP
  | some (some i) => B.diagQ i

def graphs : GraphSystem F V (Option (Option Unit)) where
  G i := (B.slope i).toLinearMap
  inj i x h := (B.slope i).injective (h.trans (map_zero _).symm)
  distinct := by
    rintro (_|(_|⟨⟩)) (_|(_|⟨⟩)) h x e
    · contradiction
    · exact B.xf x e.symm
    · exact B.yf x e.symm
    · exact B.xf x e
    · contradiction
    · exact B.diff x e
    · exact B.yf x e
    · exact B.diff x e.symm
    · contradiction
  P i := (B.graphP i).toLinearMap
  Q i := (B.graphQ i).toLinearMap
  R := B.lowerP.toLinearMap - B.lowerQ.toLinearMap
  S := B.inverse.lowerP.toLinearMap - B.inverse.lowerQ.toLinearMap
  pinj i x h := (B.graphP i).injective (h.trans (map_zero _).symm)
  qinj i x h := (B.graphQ i).injective (h.trans (map_zero _).symm)
  rinj x h := different B.shifted x (sub_eq_zero.mp h)
  sinj x h := different B.inverse.shifted x (sub_eq_zero.mp h)
  lower := B.lower
  upper := B.upper
  other := B.diagonal_other
  self := B.diagonal_self

section Small
lemma cancel {u v x : F} (h : u ≠ v) (e : u*x = v*x) : x = 0 :=
  by_contra fun hx => h (mul_right_cancel₀ hx e)

lemma nofix {u x : F} (h : u ≠ 1) (e : u*x = x) : x = 0 :=
  cancel h (e.trans (one_mul _).symm)

def two (a b k : F) (ha : a ≠ 0) (hb : b ≠ 0) (hk : k ≠ 0)
    (ha' : a ≠ 1) (hb' : b ≠ 1) (hk' : k ≠ 1) (hab : a ≠ b)
    (hd : k ≠ b*a) : Pair F (F × F) where
  X := LinearEquiv.ofInjectiveEndo
    (LinearMap.prod (a • LinearMap.fst F F F) (b • LinearMap.snd F F F))
    (by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y⟩ h
      simpa [ha,hb] using h)
  Y := LinearEquiv.ofInjectiveEndo
    (LinearMap.prod (LinearMap.snd F F F) (k • LinearMap.fst F F F))
    (by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y⟩ h
      simpa [hk,and_comm] using h)
  xf := by
    rintro ⟨x,y⟩ h
    exact Prod.ext (nofix ha' (congrArg Prod.fst h)) (nofix hb' (congrArg Prod.snd h))
  yf := by
    rintro ⟨x,y⟩ h
    have he : y = x := congrArg Prod.fst h
    have hz := nofix hk' ((show k*x = y from congrArg Prod.snd h).trans he)
    exact Prod.ext hz (he.trans hz)
  diff := by
    rintro ⟨x,y⟩ h
    have he : a*x = y := congrArg Prod.fst h
    have hf : b*y = k*x := congrArg Prod.snd h
    rw [← he,← mul_assoc] at hf
    have hz := cancel hd hf.symm
    exact Prod.ext hz (by change y = 0; rw [← he,hz,mul_zero])
  reg := by
    rintro ⟨x,y⟩ h
    have he : a*y = b*y := congrArg Prod.fst h
    have hf : b*(k*x) = k*(a*x) := congrArg Prod.snd h
    rw [mul_left_comm] at hf
    exact Prod.ext (cancel hab (mul_left_cancel₀ hk hf.symm)) (cancel hab he)

def three (a b c k : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hk : k ≠ 0)
    (ha' : a ≠ 1) (hb' : b ≠ 1) (hc' : c ≠ 1) (hk' : k ≠ 1) (hab : a ≠ b)
    (hbc : b ≠ c) (hac : a ≠ c) (hd : k ≠ c*(b*a)) : Pair F (F × F × F) where
  X := LinearEquiv.ofInjectiveEndo
    (LinearMap.prod (a • LinearMap.fst F F (F × F))
      ((LinearMap.prod (b • LinearMap.fst F F F) (c • LinearMap.snd F F F)).comp
        (LinearMap.snd F F (F × F))))
    (by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y,z⟩ h
      simpa [ha,hb,hc] using h)
  Y := LinearEquiv.ofInjectiveEndo
    (LinearMap.prod ((LinearMap.fst F F F).comp (LinearMap.snd F F (F × F)))
      (LinearMap.prod ((LinearMap.snd F F F).comp (LinearMap.snd F F (F × F)))
        (k • LinearMap.fst F F (F × F))))
    (by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨x,y,z⟩ h
      simpa [hk,and_comm,and_left_comm,and_assoc] using h)
  xf := by
    rintro ⟨x,y,z⟩ h
    exact Prod.ext (nofix ha' (congrArg Prod.fst h))
      (Prod.ext (nofix hb' (congrArg (fun t => t.2.1) h)) (nofix hc' (congrArg (fun t => t.2.2) h)))
  yf := by
    rintro ⟨x,y,z⟩ h
    have he : y = x := congrArg Prod.fst h
    have hf : z = y := congrArg (fun t => t.2.1) h
    have hg : k*x = z := congrArg (fun t => t.2.2) h
    have hz := nofix hk' (hg.trans (hf.trans he))
    exact Prod.ext hz (Prod.ext (he.trans hz) (hf.trans (he.trans hz)))
  diff := by
    rintro ⟨x,y,z⟩ h
    have he : a*x = y := congrArg Prod.fst h
    have hf : b*y = z := congrArg (fun t => t.2.1) h
    have hg : c*z = k*x := congrArg (fun t => t.2.2) h
    rw [← hf,← he,← mul_assoc b,← mul_assoc] at hg
    have hz := cancel hd hg.symm
    exact Prod.ext hz (Prod.ext (by change y = 0; rw [← he,hz,mul_zero])
      (by change z = 0; rw [← hf,← he,hz,mul_zero,mul_zero]))
  reg := by
    rintro ⟨x,y,z⟩ h
    have he : a*y = b*y := congrArg Prod.fst h
    have hf : b*z = c*z := congrArg (fun t => t.2.1) h
    have hg : c*(k*x) = k*(a*x) := congrArg (fun t => t.2.2) h
    rw [mul_left_comm] at hg
    exact Prod.ext (cancel hac (mul_left_cancel₀ hk hg.symm)) (Prod.ext (cancel hab he) (cancel hbc hf))

end Small

def Enough (F : Type) [Field F] : Prop :=
  ∀ S : Finset F, S.card ≤ 4 → ∃ x : F, x ∉ S

theorem exists_pair (F : Type) [Field F] (hF : Enough F) (b : ℕ) (hb : 2 ≤ b) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module F W) (_ : FiniteDimensional F W),
      finrank F W = b ∧ Nonempty (Pair F W) := by
  classical
  obtain ⟨a,ha⟩ := hF ({0,1} : Finset F) (by
    repeat' apply (Finset.card_insert_le ..).trans; apply Nat.succ_le_succ
    simp)
  obtain ⟨d,hd⟩ := hF ({0,1,a} : Finset F) (by
    repeat' apply (Finset.card_insert_le ..).trans; apply Nat.succ_le_succ
    simp)
  obtain ⟨c,hc⟩ := hF ({0,1,a,d} : Finset F) (by
    repeat' apply (Finset.card_insert_le ..).trans; apply Nat.succ_le_succ
    simp)
  obtain ⟨k,hk⟩ := hF ({0,1,d*a,c*(d*a)} : Finset F) (by
    repeat' apply (Finset.card_insert_le ..).trans; apply Nat.succ_le_succ
    simp)
  simp at ha hd hc hk
  let P := two a d k ha.1 hd.1 hk.1 ha.2 hd.2.1 hk.2.1 (Ne.symm hd.2.2) hk.2.2.1
  let Q := three a d c k ha.1 hd.1 hc.1 hk.1 ha.2 hd.2.1 hc.2.1 hk.2.1 (Ne.symm hd.2.2)
    (Ne.symm hc.2.2.2) (Ne.symm hc.2.2.1) hk.2.2.2
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    by_cases h : b = 2
    · exact ⟨F × F, inferInstance, inferInstance, inferInstance, by simp [h], ⟨P⟩⟩
    by_cases h' : b = 3
    · exact ⟨F × F × F, inferInstance, inferInstance, inferInstance, by simp [h'], ⟨Q⟩⟩
    obtain ⟨U,_,_,_,hu,⟨D⟩⟩ := ih (b-2) (by omega) (by omega)
    exact ⟨(F × F) × U, inferInstance, inferInstance, inferInstance,
      by rw [finrank_prod,finrank_prod,finrank_self,hu]; omega, ⟨P.prod D⟩⟩

end Pair

theorem five_realizes (F : Type) [Field F] (hF : Pair.Enough F) (b : ℕ) (hb : 2 ≤ b) :
    Realizes F b 5 := by
  obtain ⟨U,_,_,_,hu,⟨D⟩⟩ := Pair.exists_pair F hF b hb
  exact D.graphs.realizes (by omega) hu (by simp)

/-- Theorem 3(b), over the algebraic closure in every characteristic. -/
theorem valuation_aux (F : Type) [Field F] (hF : Pair.Enough F)
    (powers : ∀ r d : ℕ, 1 ≤ d → Realizes F (d*2^r) (2*(r+1)+1)) (b : ℕ) (hb : 2 ≤ b) :
    Realizes F b (max 5 (2 * (2*b).factorization 2 + 1)) := by
  have hn : b ≠ 0 := by omega
  rw [Nat.factorization_mul (by decide) hn, Finsupp.add_apply, Nat.prime_two.factorization_self,
    Nat.add_comm 1]
  rcases le_total (2*(b.factorization 2 + 1) + 1) 5 with h|h
  · rw [max_eq_left h]
    exact five_realizes F hF b hb
  · rw [max_eq_right h]
    obtain ⟨d,hd⟩ := (Nat.prime_two.pow_dvd_iff_le_factorization hn).mpr
      (le_refl (b.factorization 2))
    have hpos : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr (right_ne_zero_of_mul (hd ▸ hn))
    simpa only [Nat.mul_comm d, ← hd] using
      powers (b.factorization 2) d hpos

theorem valuation_lower (F : Type) [Field F] [IsAlgClosed F] (b : ℕ) (hb : 2 ≤ b) :
    Realizes F b (max 5 (2 * (2*b).factorization 2 + 1)) :=
  valuation_aux F (fun S _ => Infinite.exists_notMem_finset S)
    algebraically_closed_realizes b hb

theorem enough_of_card [Fintype F] (hF : 5 ≤ Fintype.card F) : Pair.Enough F := by
  intro S hs
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show S.card < (Finset.univ : Finset F).card by rw [Finset.card_univ]; omega)
  exact ⟨x,hx⟩

theorem valuation_even [Fintype F] [CharP F 2] (hF : 5 ≤ Fintype.card F)
    (b : ℕ) (hb : 2 ≤ b) :
    Realizes F b (max 5 (2 * (2*b).factorization 2 + 1)) := by
  classical
  have he := enough_of_card hF
  obtain ⟨w,hw⟩ := he ({0,1} : Finset F) (by rw [Finset.card_pair zero_ne_one]; decide)
  simp at hw
  exact valuation_aux F he (even_realizes w hw.1 hw.2) b hb

theorem valuation_odd [Fintype F] (hF : 5 ≤ Fintype.card F) (hq : Fintype.card F % 4 = 1)
    (b : ℕ) (hb : 2 ≤ b) :
    Realizes F b (max 5 (2 * (2*b).factorization 2 + 1)) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (fun e => by
    have := FiniteField.even_card_of_char_two e
    omega)
  obtain ⟨u,hu⟩ := (FiniteField.isSquare_neg_one_iff (F := F)).mpr (by omega)
  exact valuation_aux F (enough_of_card hF) (odd_realizes h2 u hu.symm) b hb

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
