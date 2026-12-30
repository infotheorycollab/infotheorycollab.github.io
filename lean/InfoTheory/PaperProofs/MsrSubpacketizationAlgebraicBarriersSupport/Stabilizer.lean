module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.DefsAndLattice
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Pi

@[expose] public section
noncomputable section

/-!The exact two-space stabilizer rank follows from a sum identity on endomorphisms. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
open Module
variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {s b : ℕ}

def sends (P Q : Submodule F V) : Submodule F (V →ₗ[F] V) where
  carrier := {M | ∀ x ∈ P, M x ∈ Q}
  zero_mem' := fun _ _ => Q.zero_mem
  add_mem' := fun ha hb x hx => Q.add_mem (ha x hx) (hb x hx)
  smul_mem' := fun a _ hm x hx => Q.smul_mem a (hm x hx)

variable (P Q : Submodule F V)

omit [FiniteDimensional F V] in
theorem sends_iff (M : V →ₗ[F] V) : M ∈ sends P Q ↔ P.map M ≤ Q := by
  rw [Submodule.map_le_iff_le_comap]
  exact ⟨fun h _ hx => h _ hx, fun h _ hx => h hx⟩

omit [FiniteDimensional F V] in
theorem sends_mono {P Q U W : Submodule F V} (h : U ≤ P) (h' : Q ≤ W) :
    sends P Q ≤ sends U W := fun _ hm x hx => h' (hm x (h hx))

theorem sends_rank :
    finrank F (sends P Q) + finrank F P * finrank F V =
      finrank F V * finrank F V + finrank F P * finrank F Q := by
  let f : (V →ₗ[F] V) →ₗ[F] (P →ₗ[F] V ⧸ Q) :=
    { toFun := fun M => Q.mkQ.comp (M.comp P.subtype)
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }
  have hk : LinearMap.ker f = sends P Q := by
    ext M
    rw [LinearMap.mem_ker]
    constructor
    · intro h x hx
      exact (Submodule.Quotient.mk_eq_zero Q).mp (LinearMap.congr_fun h ⟨x, hx⟩)
    · intro h
      apply LinearMap.ext
      intro x
      exact (Submodule.Quotient.mk_eq_zero Q).mpr (h x x.property)
  have hf : Function.Surjective f := by
    obtain ⟨u, hu⟩ := Q.mkQ.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr Q.mkQ_surjective)
    intro M
    obtain ⟨N, hn⟩ := (u.comp M).exists_extend
    refine ⟨N, ?_⟩
    change Q.mkQ.comp (N.comp P.subtype) = M
    rw [hn, ← LinearMap.comp_assoc, hu, LinearMap.id_comp]
  have hr := f.finrank_range_add_finrank_ker
  rw [hk, LinearMap.range_eq_top.mpr hf, finrank_top, finrank_linearMap,
    finrank_linearMap] at hr
  have hq := congrArg (fun n => finrank F P * n) Q.finrank_quotient_add_finrank
  rw [Nat.mul_add] at hq
  omega

omit [FiniteDimensional F V] in
theorem sends_inf_left (R : Submodule F V) :
    sends P R ⊓ sends Q R = sends (P ⊔ Q) R := by
  ext M
  simp only [Submodule.mem_inf, sends_iff, Submodule.map_sup, sup_le_iff]

omit [FiniteDimensional F V] in
theorem sends_inf_right (R : Submodule F V) :
    sends R P ⊓ sends R Q = sends R (P ⊓ Q) := by
  ext M
  simp only [Submodule.mem_inf, sends_iff, le_inf_iff]

theorem sends_sup_left (R : Submodule F V) :
    sends P R ⊔ sends Q R = sends (P ⊓ Q) R := by
  apply Submodule.eq_of_le_of_finrank_eq
    (sup_le (sends_mono inf_le_left le_rfl) (sends_mono inf_le_right le_rfl))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (sends P R) (sends Q R)
  rw [sends_inf_left] at h
  have h' := Submodule.finrank_sup_add_finrank_inf_eq P Q
  linarith only [h, sends_rank P R, sends_rank Q R, sends_rank (P ⊓ Q) R,
    sends_rank (P ⊔ Q) R, congrArg (· * finrank F V) h', congrArg (· * finrank F R) h']

theorem sends_sup_right (R : Submodule F V) :
    sends R P ⊔ sends R Q = sends R (P ⊔ Q) := by
  apply Submodule.eq_of_le_of_finrank_eq
    (sup_le (sends_mono le_rfl le_sup_left) (sends_mono le_rfl le_sup_right))
  have h := Submodule.finrank_sup_add_finrank_inf_eq (sends R P) (sends R Q)
  rw [sends_inf_right] at h
  have h' := Submodule.finrank_sup_add_finrank_inf_eq P Q
  linarith only [h, sends_rank R P, sends_rank R Q, sends_rank R (P ⊓ Q),
    sends_rank R (P ⊔ Q), congrArg (finrank F R * ·) h']

theorem sends_decomp :
    sends P ⊥ ⊔ sends ⊤ Q = sends P Q := by
  apply Submodule.eq_of_le_of_finrank_eq
    (sup_le (sends_mono le_rfl bot_le) (sends_mono le_top le_rfl))
  have hm := Submodule.finrank_sup_add_finrank_inf_eq (sends P ⊥) (sends ⊤ Q)
  have h1 := sends_rank P ⊥
  have h2 := sends_rank ⊤ Q
  have h3 := sends_rank P Q
  have h4 : finrank F ↥(sends P ⊥ ⊓ sends ⊤ Q) + finrank F P * finrank F Q =
      finrank F V * finrank F Q := by
    let f : (V →ₗ[F] ↥Q) →ₗ[F] (V →ₗ[F] V) :=
      { toFun := fun M => Q.subtype.comp M
        map_add' := by intros; ext; rfl
        map_smul' := by intros; ext; rfl }
    let g : (V →ₗ[F] ↥Q) →ₗ[F] (P →ₗ[F] ↥Q) :=
      { toFun := fun M => M.comp P.subtype
        map_add' := by intros; ext; rfl
        map_smul' := by intros; ext; rfl }
    have hg : Function.Surjective g := fun M => M.exists_extend
    have hf : Function.Injective f := by
      intro M N h
      exact LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun h x)
    have hr : (LinearMap.ker g).map f = sends P ⊥ ⊓ sends ⊤ Q := by
      ext M
      constructor
      · rintro ⟨N, hn, rfl⟩
        refine ⟨fun x hx => ?_, fun x _ => (N x).property⟩
        exact congrArg Subtype.val (LinearMap.congr_fun (LinearMap.mem_ker.mp hn) ⟨x,hx⟩)
      · rintro ⟨hM,hQ⟩
        refine ⟨M.codRestrict Q (fun x => hQ x trivial), ?_, rfl⟩
        exact LinearMap.mem_ker.mpr (LinearMap.ext fun x => Subtype.ext (hM x x.property))
    have h := g.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hg, finrank_top, finrank_linearMap, finrank_linearMap] at h
    have hh := rank_image f (LinearMap.ker g)
    rw [hr, LinearMap.ker_eq_bot.mpr hf, inf_bot_eq, finrank_bot] at hh
    omega
  simp only [finrank_top, finrank_bot, Nat.mul_zero, Nat.add_zero] at h1 h2
  omega

theorem stabilizer_sum :
    sends P P ⊔ sends Q Q = sends (P ⊓ Q) (P ⊔ Q) := by
  rw [← sends_decomp P P, ← sends_decomp Q Q, sup_sup_sup_comm,
    sends_sup_left, sends_sup_right, sends_decomp]

theorem pair_rank (hp : finrank F P = b) (hq : finrank F Q = b) :
    finrank F ↥(sends P P ⊓ sends Q Q) + 2*b*finrank F V + 2*b*finrank F ↥(P ⊓ Q) =
      (finrank F V)^2 + 2*b^2 + finrank F ↥(P ⊓ Q) * (finrank F V + finrank F ↥(P ⊓ Q)) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (sends P P) (sends Q Q)
  rw [stabilizer_sum] at h
  have hs := Submodule.finrank_sup_add_finrank_inf_eq P Q
  have h1 := sends_rank P P
  have h2 := sends_rank Q Q
  rw [hp, hq] at hs
  rw [hp] at h1
  rw [hq] at h2
  linarith only [h, h1, h2, sends_rank (P ⊓ Q) (P ⊔ Q),
    congrArg (finrank F ↥(P ⊓ Q) * ·) hs]

theorem pair_bound_aux (s b c D : ℕ) (hs : 2 ≤ s) (hb : 1 ≤ b) (hc : s*c ≤ b)
    (h : D + 2*b*(b*s) + 2*b*c = (b*s)^2 + 2*b^2 + c*(b*s+c)) :
    s^2*D ≤ b^2*(s^2-s+1)^2 ∧ (s^2*D = b^2*(s^2-s+1)^2 ↔ s*c = b) := by
  have hsq : s ≤ s^2 := by nlinarith
  let t := s^2-s
  have ht : s^2 = t+s := (Nat.sub_add_cancel hsq).symm
  have hgap : s^2*D + (b-s*c)*(b+s*c+(s-2)*b*s) = b^2*(t+1)^2 := by
    have hh : (b-s*c)+s*c = b := Nat.sub_add_cancel hc
    have hh' : (s-2)+2 = s := Nat.sub_add_cancel hs
    calc
      _ = b^2*(s^2+1)^2 + 2*b^2*s^2 - (2*b^2*s*(s^2+1)+b^2*s^2) := by
        apply Nat.eq_sub_of_add_eq
        linarith only [congrArg (s^2 * ·) h,
          congrArg (· * (b+s*c+(s-2)*b*s)) hh,
          congrArg (· * (b*b*s)) hh', congrArg (· * (s*c*b*s)) hh']
      _ = _ := by
        rw [ht]
        apply Nat.sub_eq_of_eq_add
        linarith only [congrArg (b^2 * ·) ht]
  change s^2*D ≤ b^2*(t+1)^2 ∧ (s^2*D = b^2*(t+1)^2 ↔ s*c = b)
  refine ⟨by omega, ?_⟩
  rw [← hgap, left_eq_add, Nat.mul_eq_zero]
  omega

namespace Family
variable (C : Family F V ι s b)

/-- Proposition 1(d). The closed formula uses L = b*s and clears all subtractions.
The comparison is multiplied through by s² after substituting L = b*s. -/
theorem stabilizer_pair {i j : ι} (hij : i ≠ j) :
    let D := finrank F ↥(sends (C.H i) (C.H i) ⊓ sends (C.H j) (C.H j))
    let c := finrank F ↥(C.H i ⊓ C.H j)
    D + 2*b*(b*s) + 2*b*c = (b*s)^2 + 2*b^2 + c*(b*s+c) ∧
    s^2*D ≤ b^2*(s^2-s+1)^2 ∧ (s^2*D = b^2*(s^2-s+1)^2 ↔ s*c = b) := by
  have hr := pair_rank _ _ (C.dimH i) (C.dimH j)
  rw [C.ambient] at hr
  have hc := C.contraction (i := i) (W := C.H j) (fun t => (C.fix i j hij t).le)
  rw [C.dimH] at hc
  exact ⟨hr, pair_bound_aux _ _ _ _ C.hs C.hb hc hr⟩

end Family
end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers

/-!Exact extremal family sizes in the line case. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
open Module Finset Submodule
variable {F V ι : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {s : ℕ}

namespace Family
variable (C : Family F V ι s 1)

theorem stable_sum {i : ι} {S : Finset ι} (hi : i ∉ S) :
    C.Stable i (S.sup C.H) := by
  intro t
  rw [Submodule.map_le_iff_le_comap]
  apply Finset.sup_le
  intro j hj
  rw [← Submodule.map_le_iff_le_comap, C.fix _ _ (show i ≠ j from fun h => hi (h.symm ▸ hj))]
  exact Finset.le_sup hj

theorem lines_rank (S : Finset ι) (hS : S.card ≤ s) :
    finrank F ↥(S.sup C.H) = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [card_insert_of_notMem hi] at hS ⊢
    have hr := Submodule.finrank_sup_add_finrank_inf_eq (C.H i) (S.sup C.H)
    have hc := C.contraction (C.stable_sum hi)
    specialize ih (by omega)
    rw [ih] at hc
    have he : finrank F ↥(C.H i ⊓ S.sup C.H) = 0 := by
      by_contra! hn
      have hm := Nat.mul_le_mul_left s (Nat.one_le_iff_ne_zero.mpr hn)
      omega
    rw [he, C.dimH, ih] at hr
    rw [Finset.sup_insert]
    omega

theorem lines_top (S : Finset ι) (hS : S.card = s) : S.sup C.H = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by rw [C.lines_rank S hS.le, hS, C.ambient, one_mul])

theorem line_scalar {i j : ι} (hij : i ≠ j) (t : Fin s) :
    ∃ a : F, a ≠ 0 ∧ ∀ x ∈ C.H j, C.A i t x = a • x := by
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := C.H j)
    (by rw [ne_eq, ← Submodule.finrank_eq_zero (R := F), C.dimH]; decide)
  have hv : C.A i t x ∈ C.H j := (C.fix i j hij t).le ⟨x,hx,rfl⟩
  have he := eq_span_singleton_of_mem_of_finrank_eq_one (C.dimH j) hx hn
  rw [he] at hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
  refine ⟨a, ?_, ?_⟩
  · intro h
    apply hn
    apply (C.A i t).injective
    rw [← ha, h, zero_smul, map_zero]
  · intro y hy
    rw [he] at hy
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_smul, ← ha, smul_comm]

theorem no_scalar_repair (i : ι)
    (h : ∀ t, ∃ a : F, ∀ x, C.A i t x = a • x) : False := by
  have hle : (⊤ : Submodule F V) ≤ C.H i := by
    rw [← C.full i]
    refine iSup_le fun t => ?_
    obtain ⟨a, ha⟩ := h t
    rintro _ ⟨x,hx,rfl⟩
    change C.A i t x ∈ C.H i
    rw [ha]
    exact (C.H i).smul_mem _ hx
  have hr := Submodule.finrank_mono hle
  rw [finrank_top, C.dimH, C.ambient, one_mul] at hr
  have hs := C.hs
  omega

theorem scalar_on_frame {i j : ι} {S : Finset ι} (hS : S.card = s)
    (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) (t : Fin s) :
    ∃ a : F, ∀ x, C.A i t x = a • x := by
  classical
  obtain ⟨a, _, ha⟩ := C.line_scalar hij t
  let N := (C.A i t).toLinearMap - a • (LinearMap.id : V →ₗ[F] V)
  have hn (k : ι) (hk : k ∈ S) : (C.H k).map N ≤ C.H k := by
    rintro _ ⟨x,hx,rfl⟩
    exact (C.H k).sub_mem ((C.fix i k (fun e => hi (e.symm ▸ hk)) t).le ⟨x,hx,rfl⟩)
      ((C.H k).smul_mem a hx)
  have hz : (⊤ : Submodule F V) ≤ LinearMap.ker N := by
    rw [← C.lines_top S hS]
    apply Finset.sup_le
    intro k hk
    let W := (S.erase k).sup C.H
    have htop : C.H j ⊔ W = ⊤ := by
      have hj' : j ∉ S.erase k := fun h => hj (mem_of_mem_erase h)
      unfold W
      rw [← Finset.sup_insert]
      apply C.lines_top
      rw [card_insert_of_notMem hj', card_erase_of_mem hk]
      have hs := C.hs
      omega
    have him : (⊤ : Submodule F V) ≤ W.comap N := by
      rw [← htop]
      apply sup_le
      · intro x hx
        change C.A i t x - a • x ∈ W
        rw [ha _ hx, sub_self]
        exact W.zero_mem
      · apply Finset.sup_le
        intro l hl
        exact Submodule.map_le_iff_le_comap.mp
          ((hn l (mem_of_mem_erase hl)).trans (Finset.le_sup hl))
    have hw : C.H k ⊓ W = ⊥ := by
      have hr := C.contraction (C.stable_sum (Finset.notMem_erase k S))
      have he := card_erase_of_mem hk
      rw [C.lines_rank _ (by omega)] at hr
      rw [← Submodule.finrank_eq_zero (R := F)]
      unfold W
      by_contra! h
      have hm := Nat.mul_le_mul_left s (Nat.one_le_iff_ne_zero.mpr h)
      have hs := C.hs
      omega
    intro x hx
    have hn' : N x ∈ C.H k ⊓ W := ⟨hn k hk ⟨x,hx,rfl⟩, him (mem_top : x ∈ (⊤ : Submodule F V))⟩
    rw [hw] at hn'
    exact hn'
  exact ⟨a, fun x => sub_eq_zero.mp (show N x = 0 from hz (mem_top : x ∈ (⊤ : Submodule F V)))⟩

include C in
theorem line_upper [Fintype ι] : Fintype.card ι ≤ s + 1 := by
  classical
  by_contra! h
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := s)
    (by rw [card_univ]; omega)
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
    (s := S) (t := univ) (by rw [card_univ]; omega)
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card
    (s := insert i S) (t := univ) (by rw [card_univ, card_insert_of_notMem hi]; omega)
  rw [mem_insert, not_or] at hj
  exact C.no_scalar_repair i (C.scalar_on_frame hs hi hj.2 (Ne.symm hj.1))

include C in
theorem binary_upper [Fintype ι] (hF : ∀ a : F, a ≠ 0 → a = 1) :
    Fintype.card ι ≤ s := by
  classical
  by_contra! h
  obtain ⟨S, _, hs⟩ := exists_subset_card_eq (s := (univ : Finset ι)) (n := s)
    (by rw [card_univ]; omega)
  obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
    (s := S) (t := univ) (by rw [card_univ]; omega)
  apply C.no_scalar_repair i
  intro t
  let N := (C.A i t).toLinearMap - (LinearMap.id : V →ₗ[F] V)
  have hN : (⊤ : Submodule F V) ≤ LinearMap.ker N := by
    rw [← C.lines_top S hs]
    apply Finset.sup_le
    intro j hj x hx
    obtain ⟨a, ha, he⟩ := C.line_scalar (show i ≠ j from fun e => hi (e.symm ▸ hj)) t
    change C.A i t x - x = 0
    rw [he _ hx, hF a ha, one_smul, sub_self]
  refine ⟨1, fun x => ?_⟩
  rw [one_smul]
  exact sub_eq_zero.mp (show N x = 0 from hN (mem_top : x ∈ (⊤ : Submodule F V)))

end Family
end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers

/-!The projective frame construction and the binary basis construction. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.LineExamples
open Module Finset Submodule
variable {F : Type} [Field F] {s : ℕ}

abbrev axis (F : Type) [Field F] (i : Fin s) : Fin s → F := Pi.single i 1

theorem axis_ne (i : Fin s) : axis F i ≠ 0 :=
  fun h => one_ne_zero (by simpa [axis] using congrFun h i : (1 : F) = 0)

theorem spans (W : Submodule F (Fin s → F)) (h : ∀ i, axis F i ∈ W) : W = ⊤ := by
  apply top_unique
  intro x _
  rw [pi_eq_sum_univ' x]
  exact W.sum_mem fun i _ => W.smul_mem _ (h i)

theorem line_fixed (e : (Fin s → F) ≃ₗ[F] (Fin s → F)) (v : Fin s → F)
    (h : ∃ a : F, e v = a • v) : (F ∙ v).map e.toLinearMap = F ∙ v := by
  apply Submodule.eq_of_le_of_finrank_eq _ (e.finrank_map_eq _)
  rw [Submodule.map_span, Set.image_singleton, Submodule.span_singleton_le_iff_mem]
  exact Submodule.mem_span_singleton.mpr (by obtain ⟨a, ha⟩ := h; exact ⟨a, ha.symm⟩)

def shear (i j : Fin s) : (Fin s → F) ≃ₗ[F] (Fin s → F) :=
  if h : j = i then LinearEquiv.refl _ _ else
    { toFun := fun x => x + x i • axis F j
      invFun := fun x => x - x i • axis F j
      left_inv := by intro x; simp [axis, Pi.single_eq_of_ne (Ne.symm h)]
      right_inv := by intro x; simp [axis, Pi.single_eq_of_ne (Ne.symm h)]
      map_add' := by intros; simp [add_smul, add_add_add_comm]
      map_smul' := by intros; simp [smul_add, mul_smul] }

def basisFamily (F : Type) [Field F] (hs : 2 ≤ s) :
    Family F (Fin s → F) (Fin s) s 1 := by
  let z : Fin s := ⟨0, by omega⟩
  let A := fun (i t : Fin s) => shear (F := F) i (Equiv.swap z i t)
  refine Family.ofFull hs le_rfl (by simp) (fun i => F ∙ axis F i)
    (fun i => finrank_span_singleton (axis_ne i)) A
    (fun i t ht => ?_) (fun i => ?_) (fun i j hij t => ?_)
  · have : t = z := Fin.ext ht
    simp [this, A, shear]
  · let W := ⨆ t, (F ∙ axis F i).map (A i t).toLinearMap
    have hv (j : Fin s) : shear i j (axis F i) ∈ W := by
      obtain ⟨t,rfl⟩ := (Equiv.swap z i).surjective j
      exact (le_iSup (fun u => (F ∙ axis F i).map (A i u).toLinearMap) t)
        ⟨_, mem_span_singleton_self _, rfl⟩
    have hi : axis F i ∈ W := by simpa [shear] using hv i
    apply spans W
    intro j
    by_cases h : j = i
    · exact h.symm ▸ hi
    · have hj : axis F i + axis F j ∈ W := by simpa [shear, h, axis] using hv j
      simpa using W.sub_mem hj hi
  · apply line_fixed
    refine ⟨1, ?_⟩
    unfold A shear
    split <;> simp [axis, Pi.single_eq_of_ne hij]

def reflectAt (i : Fin s) : (Fin s → F) ≃ₗ[F] (Fin s → F) where
  toFun x j := if j = i then x i else x i - x j
  invFun x j := if j = i then x i else x i - x j
  left_inv := by intro x; ext j; by_cases h : j = i <;> simp [h]
  right_inv := by intro x; ext j; by_cases h : j = i <;> simp [h]
  map_add' := by intros; ext j; by_cases h : j = i <;> simp [h,add_sub_add_comm]
  map_smul' := by intros; ext j; by_cases h : j = i <;> simp [h,mul_sub]

def vector : Option (Fin s) → Fin s → F
  | none => 1
  | some i => axis F i

def chart : Option (Fin s) → ((Fin s → F) ≃ₗ[F] (Fin s → F))
  | none => LinearEquiv.refl _ _
  | some i => reflectAt i

theorem chart_self (i : Option (Fin s)) : chart i (vector i : Fin s → F) = 1 := by
  cases i with
  | none => rfl
  | some i =>
    ext j
    by_cases h : j = i <;> simp [vector, chart, reflectAt, axis, h]

theorem chart_other (i j : Option (Fin s)) (hij : i ≠ j) :
    ∃ k : Fin s, ∃ a : F, chart i (vector j) = a • axis F k := by
  cases i with
  | none =>
    cases j with
    | none => contradiction
    | some j => exact ⟨j,1,by simp [vector, chart]⟩
  | some i =>
    cases j with
    | none =>
      refine ⟨i,1,?_⟩
      ext k
      by_cases h : k = i <;> simp [vector, chart, reflectAt, axis, h]
    | some j =>
      have h : i ≠ j := fun e => hij (congrArg some e)
      refine ⟨j,-1,?_⟩
      ext k
      by_cases e : k = i <;> simp [vector, chart, reflectAt, axis, e, h]

def diagonal (a : F) (ha : a ≠ 0) (t : Fin s) :
    (Fin s → F) ≃ₗ[F] (Fin s → F) :=
  LinearEquiv.piCongrRight fun i =>
    if i = t ∧ t.val ≠ 0 then LinearEquiv.smulOfNeZero F F a ha else LinearEquiv.refl F F

theorem diagonal_apply (a : F) (ha : a ≠ 0) (t : Fin s) (x : Fin s → F) (i : Fin s) :
    diagonal a ha t x i = (if i = t ∧ t.val ≠ 0 then a else 1) * x i := by
  rw [diagonal, LinearEquiv.piCongrRight_apply]
  split <;> simp

theorem diagonal_spans (a : F) (ha : a ≠ 0) (h1 : a ≠ 1) (hs : 2 ≤ s)
    (W : Submodule F (Fin s → F)) (hw : ∀ t, diagonal a ha t 1 ∈ W) : W = ⊤ := by
  let z : Fin s := ⟨0, by omega⟩
  have he : diagonal a ha z 1 = 1 := by ext; simp [diagonal_apply, z]
  have hone := he ▸ hw z
  have hother (t : Fin s) (ht : t ≠ z) : axis F t ∈ W := by
    have hne : t.val ≠ 0 := fun e => ht (Fin.ext e)
    have hd : diagonal a ha t 1 - 1 = (a-1) • axis F t := by
      ext j
      by_cases h : j = t <;> simp [diagonal_apply, axis, h, hne]
    have hm := W.smul_mem (a-1)⁻¹ (W.sub_mem (hw t) hone)
    rwa [hd, inv_smul_smul₀ (sub_ne_zero.mpr h1)] at hm
  apply spans
  intro t
  by_cases h : t = z
  · subst t
    have hs' : (∑ i : Fin s, axis F i) = 1 := by
      simpa [axis] using (pi_eq_sum_univ' (1 : Fin s → F)).symm
    have hz : axis F z + ∑ i ∈ univ.erase z, axis F i = 1 :=
      (add_sum_erase _ _ (mem_univ z)).trans hs'
    have hu := W.sub_mem hone (W.sum_mem (t := univ.erase z) (f := axis F)
      fun i hi => hother i (mem_erase.mp hi).1)
    rwa [← hz, add_sub_cancel_right] at hu
  · exact hother t h

def frameFamily (a : F) (ha : a ≠ 0) (h1 : a ≠ 1) (hs : 2 ≤ s) :
    Family F (Fin s → F) (Option (Fin s)) s 1 := by
  let A := fun (i : Option (Fin s)) t =>
    ((chart i).trans (diagonal a ha t)).trans (chart i).symm
  refine Family.ofFull hs le_rfl (by simp) (fun i => F ∙ vector i)
    (fun i => finrank_span_singleton ?_) A
    (fun i t ht => ?_) (fun i => ?_) (fun i j hij t => ?_)
  · intro h
    have he := chart_self (F := F) i
    rw [h, map_zero] at he
    exact zero_ne_one (by simpa using congrFun he (⟨0, by omega⟩ : Fin s) : (0 : F) = 1)
  · apply LinearEquiv.ext
    intro x
    have he : diagonal a ha t (chart i x) = chart i x := by
      ext
      simp [diagonal_apply, ht]
    simp [A, he]
  · let W := ⨆ t, (F ∙ vector i).map (A i t).toLinearMap
    apply Submodule.map_injective_of_injective (chart (F := F) i).injective
    rw [Submodule.map_top, LinearMap.range_eq_top.mpr (chart i).surjective]
    apply diagonal_spans a ha h1 hs
    intro t
    refine ⟨A i t (vector i), le_iSup (fun u => (F ∙ vector i).map (A i u).toLinearMap) t
      ⟨_, mem_span_singleton_self _, rfl⟩, ?_⟩
    simp [A, chart_self]
  · apply line_fixed
    obtain ⟨k,c,hc⟩ := chart_other (F := F) i j hij
    refine ⟨if k = t ∧ t.val ≠ 0 then a else 1, ?_⟩
    apply (chart i).injective
    simp only [A, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, map_smul, hc]
    ext l
    by_cases h : l = k <;> simp [diagonal_apply, axis, h, mul_comm]

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.LineExamples
