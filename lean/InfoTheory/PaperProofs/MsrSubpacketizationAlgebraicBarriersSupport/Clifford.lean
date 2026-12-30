module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.DefsAndLattice
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.LeftIdeal
public import Mathlib.Algebra.CharP.Two

@[expose] public section
noncomputable section

/-!A recognition criterion for two coordinate spaces and an arbitrary
family of graphs. Triangular coordinate repairs and diagonal graph repairs
are specified by pointwise linear identities. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
open Module Submodule

variable {F V J : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
variable {b : ℕ}
structure GraphSystem (F V J : Type) [Field F] [AddCommGroup V] [Module F V] where
  G : J → V →ₗ[F] V
  inj : ∀ i x, G i x = 0 → x = 0
  distinct : ∀ i j, i ≠ j → ∀ x, G i x = G j x → x = 0
  P : Option (Option J) → V →ₗ[F] V
  Q : Option (Option J) → V →ₗ[F] V
  R : V →ₗ[F] V
  S : V →ₗ[F] V
  pinj : ∀ i x, P i x = 0 → x = 0
  qinj : ∀ i x, Q i x = 0 → x = 0
  rinj : ∀ x, R x = 0 → x = 0
  sinj : ∀ x, S x = 0 → x = 0
  lower : ∀ i x, R x + Q none (G i x) = G i (P none x)
  upper : ∀ i x, Q (some none) (G i x) = G i (P (some none) x + S (G i x))
  other : ∀ i j, i ≠ j → ∀ x, Q (some (some i)) (G j x) = G j (P (some (some i)) x)
  self : ∀ i x, Q (some (some i)) (G i x) = G i (P (some (some i)) x) → x = 0

namespace GraphSystem
variable (D : GraphSystem F V J)

def embed : Option (Option J) → V →ₗ[F] (V × V)
  | none => LinearMap.inl F _ _
  | some none => LinearMap.inr F _ _
  | some (some i) => LinearMap.prod LinearMap.id (D.G i)

def op : Option (Option J) → (V × V) →ₗ[F] (V × V)
  | none => ((D.P none).comp (LinearMap.fst F V V)).prod
      ((D.R.comp (LinearMap.fst F V V)) + (D.Q none).comp (LinearMap.snd F V V))
  | some none => (((D.P (some none)).comp (LinearMap.fst F V V)) +
      D.S.comp (LinearMap.snd F V V)).prod ((D.Q (some none)).comp (LinearMap.snd F V V))
  | some (some i) => (D.P (some (some i))).prodMap (D.Q (some (some i)))

omit [FiniteDimensional F V] in
theorem op_injective (i) : Function.Injective (D.op i) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  rcases i with _|(_|i)
  · have hx := D.pinj none x (congrArg Prod.fst h)
    subst x
    have hy : D.R 0 + D.Q none y = 0 := congrArg Prod.snd h
    rw [map_zero, zero_add] at hy
    rw [D.qinj _ _ hy]
    rfl
  · have hy := D.qinj (some none) y (congrArg Prod.snd h)
    subst y
    have hx : D.P (some none) x + D.S 0 = 0 := congrArg Prod.fst h
    rw [map_zero, add_zero] at hx
    rw [D.pinj _ _ hx]
    rfl
  · rw [D.pinj (some (some i)) x (congrArg Prod.fst h),
      D.qinj (some (some i)) y (congrArg Prod.snd h)]
    rfl

omit [FiniteDimensional F V] in
theorem embed_injective (i) : Function.Injective (D.embed i) := by
  intro x y h
  rcases i with _|(_|i)
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h

omit [FiniteDimensional F V] in
theorem separate (i j) (hij : i ≠ j) : Disjoint (LinearMap.range (D.embed i))
    (LinearMap.range (D.embed j)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x,rfl⟩ ⟨y,he⟩
  have h1 := congrArg Prod.fst he
  have h2 := congrArg Prod.snd he
  suffices x = 0 by rw [this,map_zero]
  rcases i with _|(_|i) <;> rcases j with _|(_|j)
  · contradiction
  · exact h1.symm
  · have hy := D.inj j y h2
    exact h1.symm.trans hy
  · exact h2.symm
  · contradiction
  · have hy : y = 0 := h1
    exact h2.symm.trans (by rw [hy]; exact map_zero _)
  · exact D.inj i x h2.symm
  · exact h1.symm
  · have hxy : y = x := h1
    subst y
    exact D.distinct i j (fun e => hij (by rw [e])) x h2.symm

omit [FiniteDimensional F V] in
theorem moves (i) : Disjoint (LinearMap.range (D.embed i))
    ((LinearMap.range (D.embed i)).map (D.op i)) := by
  rw [Submodule.disjoint_def]
  rintro _ ⟨x,rfl⟩ ⟨_,⟨y,rfl⟩,he⟩
  suffices y = 0 by rw [← he,this,map_zero,map_zero]
  rcases i with _|(_|i)
  · apply D.rinj
    have h : D.R y + D.Q none 0 = 0 := congrArg Prod.snd he
    simpa using h
  · apply D.sinj
    have h : D.P (some none) 0 + D.S y = 0 := congrArg Prod.fst he
    simpa using h
  · apply D.self i
    have h1 : D.P (some (some i)) y = x := congrArg Prod.fst he
    rw [h1]
    exact congrArg Prod.snd he

omit [FiniteDimensional F V] in
theorem preserves (i j) (hij : i ≠ j) : (LinearMap.range (D.embed j)).map (D.op i) ≤
    LinearMap.range (D.embed j) := by
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  rcases i with _|(_|i) <;> rcases j with _|(_|j)
  · contradiction
  · exact ⟨D.Q none x, by simp [op,embed]⟩
  · exact ⟨D.P none x, Prod.ext rfl (D.lower j x).symm⟩
  · exact ⟨D.P (some none) x, by simp [op,embed]⟩
  · contradiction
  · exact ⟨D.P (some none) x + D.S (D.G j x), Prod.ext rfl (D.upper j x).symm⟩
  · exact ⟨D.P (some (some i)) x, by simp [op,embed]⟩
  · exact ⟨D.Q (some (some i)) x, by simp [op,embed]⟩
  · exact ⟨_, Prod.ext rfl (D.other i j (fun e => hij (by rw [e])) x).symm⟩

def family (hb : 1 ≤ b) (hd : finrank F V = b) :
    Family F (V × V) (Option (Option J)) 2 b := by
  let A := fun i (t : Fin 2) => if t.val = 0 then LinearEquiv.refl F (V × V)
    else LinearEquiv.ofInjectiveEndo (D.op i) (D.op_injective i)
  have hv : finrank F (V × V) = b * 2 := by rw [finrank_prod, hd]; omega
  have hr (i) : finrank F (LinearMap.range (D.embed i)) = b :=
    (LinearMap.finrank_range_of_inj (D.embed_injective i)).trans hd
  refine Family.ofFull (by decide) hb hv (fun i => LinearMap.range (D.embed i)) hr A
    (fun _ _ ht => by unfold A; rw [ite_eq_left ht]) (fun i => ?_) (fun i j hij t => ?_)
  · let H := LinearMap.range (D.embed i)
    have he : H ⊔ H.map (A i 1).toLinearMap = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h := Submodule.finrank_sup_add_finrank_inf_eq H (H.map (A i 1).toLinearMap)
      have hm : Disjoint H (H.map (A i 1).toLinearMap) := D.moves i
      rw [hm.eq_bot, finrank_bot, (A i 1).finrank_map_eq, hr] at h
      rw [hv]
      omega
    apply top_unique
    rw [← he]
    apply sup_le _ (le_iSup (fun t => H.map (A i t).toLinearMap) 1)
    simpa [A,H] using le_iSup (fun t => H.map (A i t).toLinearMap) 0
  · apply Submodule.eq_of_le_of_finrank_eq _ ((A i t).finrank_map_eq _)
    unfold A
    split
    · simp
    · exact D.preserves i j hij

theorem pairwise (hb : 1 ≤ b) (hd : finrank F V = b) :
    Pairwise (fun i j => Disjoint ((D.family hb hd).H i) ((D.family hb hd).H j)) :=
  fun i j h => D.separate i j h
end GraphSystem
end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers

/-!Odd-characteristic Clifford systems over arbitrary fields with a
square root of −1. The representation space may have arbitrary multiplicity. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
open Module
variable {F V J : Type} [Field F] [AddCommGroup V] [Module F V]

structure OddSystem (F V J : Type) [Field F] [AddCommGroup V] [Module F V] where
  G : J → V →ₗ[F] V
  invol : ∀ i x, G i (G i x) = x
  anti : ∀ i j, i ≠ j → ∀ x, G i (G j x) = -G j (G i x)

namespace OddSystem
variable (D : OddSystem F V J)

def seed (F V : Type) [Field F] [AddCommGroup V] [Module F V] : OddSystem F V Unit where
  G _ := LinearMap.id
  invol _ _ := rfl
  anti _ _ h := (h (Subsingleton.elim _ _)).elim

def grow (u : F) (hu : u*u = -1) : OddSystem F (V × V) (Option (Option J)) where
  G
    | none => (LinearMap.snd F V V).prod (LinearMap.fst F V V)
    | some none => (u • LinearMap.snd F V V).prod ((-u) • LinearMap.fst F V V)
    | some (some j) => (D.G j).prodMap (-D.G j)
  invol := by
    rintro (_|(_|i)) ⟨x,y⟩ <;> simp [D.invol, smul_smul, hu]
  anti := by
    rintro (_|(_|i)) (_|(_|j)) h ⟨x,y⟩ <;> try contradiction
    all_goals simp
    have h' : i ≠ j := fun e => h (by rw [e])
    simp [D.anti _ _ h']

variable [Fintype J]

def total := ∑ i, D.G i

theorem polar (i : J) (x : V) :
    D.total (D.G i x) + D.G i (D.total x) = (2 : F) • x := by
  classical
  simp only [total, LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_eq_single i]
  · rw [D.invol,two_smul]
  · intro j _ hj; rw [D.anti j i hj,neg_add_cancel]
  · simp

theorem total_sq (x : V) : D.total (D.total x) = (Fintype.card J : F) • x := by
  classical
  have aux (S : Finset J) : (∑ i ∈ S, D.G i) ((∑ i ∈ S, D.G i) x) = (S.card : F) • x := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      have hh : D.G i ((∑ j ∈ S, D.G j) x) + (∑ j ∈ S, D.G j) (D.G i x) = 0 := by
        simp only [LinearMap.sum_apply, map_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_eq_zero fun j hj => by
          rw [D.anti i j (fun e => hi (e.symm ▸ hj)),neg_add_cancel]
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, LinearMap.add_apply,
        LinearMap.add_apply, map_add, map_add, D.invol, ih, Nat.cast_add, Nat.cast_one,
        add_smul, one_smul]
      rw [eq_neg_of_add_eq_zero_left hh]
      abel
  exact aux Finset.univ

theorem shift_inj (a : F) (ha : a*a ≠ (Fintype.card J : F)) (x : V)
    (h : D.total x = a • x) : x = 0 := by
  have he := D.total_sq x
  rw [h, map_smul, h, smul_smul] at he
  have hh : (a*a-(Fintype.card J : F)) • x = 0 := by rw [sub_smul,he,sub_self]
  exact (smul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ha)

def graphs (h2 : (2 : F) ≠ 0) (a : F) (ha : a*a ≠ (Fintype.card J : F)) :
    GraphSystem F V J where
  G := D.G
  inj := by
    intro i x h
    have he := D.invol i x
    rwa [h, map_zero, eq_comm] at he
  distinct := by
    intro i j hij x h
    have he := D.anti i j hij x
    have hl : D.G i (D.G j x) = x := by rw [← h, D.invol]
    have hr : D.G j (D.G i x) = x := by rw [h, D.invol]
    rw [hl,hr] at he
    have hz : (2 : F) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp he
    exact (smul_eq_zero.mp hz).resolve_left h2
  P
    | none => D.total + a • LinearMap.id
    | some none => -D.total + a • LinearMap.id
    | some (some i) => D.G i
  Q
    | none => -D.total + a • LinearMap.id
    | some none => D.total + a • LinearMap.id
    | some (some i) => -D.G i
  R := (2 : F) • LinearMap.id
  S := (2 : F) • LinearMap.id
  pinj := by
    rintro (_|(_|i)) x h <;> simp at h
    · apply D.shift_inj (-a) (by simpa using ha)
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h
    · exact D.shift_inj a ha _ (neg_injective (eq_neg_of_add_eq_zero_left h))
    · simpa [h] using (D.invol i x).symm
  qinj := by
    rintro (_|(_|i)) x h <;> simp at h
    · exact D.shift_inj a ha _ (neg_injective (eq_neg_of_add_eq_zero_left h))
    · apply D.shift_inj (-a) (by simpa using ha)
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left h
    · simpa [h] using (D.invol i x).symm
  rinj := by intro x h; exact (smul_eq_zero.mp h).resolve_left h2
  sinj := by intro x h; exact (smul_eq_zero.mp h).resolve_left h2
  lower := by
    intro i x
    simp only [LinearMap.smul_apply,LinearMap.id_apply,LinearMap.add_apply,LinearMap.neg_apply,
      map_add,map_smul,← D.polar i x]
    abel
  upper := by
    intro i x
    simp only [LinearMap.smul_apply,LinearMap.id_apply,LinearMap.add_apply,LinearMap.neg_apply,
      map_add,map_smul,map_neg,D.invol,← D.polar i x]
    abel
  other := by
    intro i j h x
    change - D.G i (D.G j x) = _
    rw [D.anti _ _ h,neg_neg]
  self := by
    intro i x h
    change - D.G i (D.G i x) = D.G i (D.G i x) at h
    rw [D.invol] at h
    have hz : (2 : F) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h.symm
    exact (smul_eq_zero.mp hz).resolve_left h2

open scoped Classical in
def shift (n : ℕ) : F := if (n : F) = 0 then 1 else 0

theorem shift_good (n : ℕ) : shift (F := F) n * shift n ≠ (n : F) := by
  unfold shift
  split <;> simp_all [eq_comm]

end OddSystem

/-- A disjoint realization of the requested dimensions over the specified field. -/
def Realizes (F : Type) [Field F] (b m : ℕ) : Prop :=
  ∃ (V : Type) (_ : AddCommGroup V) (_ : Module F V) (_ : FiniteDimensional F V)
    (J : Type) (_ : Fintype J) (C : Family F V J 2 b),
      Fintype.card J = m ∧ Pairwise (fun i j => Disjoint (C.H i) (C.H j))

theorem GraphSystem.realizes [FiniteDimensional F V] [Fintype J]
    (D : GraphSystem F V J) {b m : ℕ} (hb : 1 ≤ b)
    (hd : finrank F V = b) (hm : Fintype.card J + 2 = m) : Realizes F b m := by
  exact ⟨V × V, inferInstance, inferInstance, inferInstance, Option (Option J),
    inferInstance, D.family hb hd, by simp [← hm], D.pairwise hb hd⟩

theorem odd_realizes (h2 : (2 : F) ≠ 0) (u : F) (hu : u*u = -1)
    (r d : ℕ) (hd : 1 ≤ d) : Realizes F (d*2^r) (2*(r+1)+1) := by
  have aux (n : ℕ) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module F W)
      (_ : FiniteDimensional F W) (I : Type) (_ : Fintype I),
      finrank F W = d*2^n ∧ Fintype.card I = 2*n+1 ∧ Nonempty (OddSystem F W I) := by
    induction n with
    | zero =>
      exact ⟨Fin d → F, inferInstance, inferInstance, inferInstance, Unit, inferInstance,
        by simp, by simp, ⟨OddSystem.seed ..⟩⟩
    | succ n ih =>
      obtain ⟨W,_,_,_,I,_,hw,hi,⟨D⟩⟩ := ih
      exact ⟨W × W, inferInstance, inferInstance, inferInstance, Option (Option I), inferInstance,
        by rw [finrank_prod, hw, pow_succ, ← Nat.mul_assoc]; omega, by simp [hi]; omega,
        ⟨D.grow u hu⟩⟩
  obtain ⟨W,_,_,_,I,_,hw,hi,⟨D⟩⟩ := aux r
  exact (D.graphs h2 _ (OddSystem.shift_good _)).realizes
    (Nat.mul_pos hd (pow_pos (by decide) _)) hw (by omega)

/-- Theorem 3(a), odd prime powers; r = h-1. -/
theorem odd_field_realizes [Fintype F] (hq : Fintype.card F % 4 = 1) (r : ℕ) :
    Realizes F (2^r) (2*(r+1)+1) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero (fun e => by
    have := FiniteField.even_card_of_char_two e
    omega)
  obtain ⟨u,hu⟩ := (FiniteField.isSquare_neg_one_iff (F := F)).mpr (by omega)
  simpa only [one_mul] using odd_realizes h2 u hu.symm r 1 le_rfl

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers

/-!Symplectic Clifford recursion. We shift the generators to a common square w².
No quadratic equation for w is needed: any w other than 0 and 1 works. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
open Module
variable {F V J : Type} [Field F] [AddCommGroup V] [Module F V]

structure EvenSystem (w : F) (V J : Type) [AddCommGroup V] [Module F V] where
  G : J → V →ₗ[F] V
  sq : ∀ i x, G i (G i x) = (w*w) • x
  symp : ∀ i j, i ≠ j → ∀ x, G i (G j x) = G j (G i x) + x
  D : V →ₗ[F] V
  c : F
  δ : F
  bit : δ = 0 ∨ δ = 1
  AS : ∀ x, D (D x) = D x + c • x
  bracket : ∀ i x, D (G i x) = G i (D x) + G i x + (w+δ) • x

namespace EvenSystem
variable [CharP F 2] {w : F}

include F in
theorem double (x : V) : x+x = 0 := by
  rw [← two_smul F x, CharTwo.two_eq_zero,zero_smul]

include F in
theorem twice (x y : V) : x + (x+y) = y := by rw [← add_assoc, double (F := F),zero_add]

def seed (w : F) (V : Type) [AddCommGroup V] [Module F V] : EvenSystem w V Unit where
  G _ := w • LinearMap.id
  sq := by intros; simp [smul_smul]
  symp _ _ h := (h (Subsingleton.elim _ _)).elim
  D := 0
  c := 0
  δ := 0
  bit := Or.inl rfl
  AS := by simp
  bracket := by simp [double (F := F)]

variable (B : EvenSystem w V J)
def growG : Option (Option J) → (V × V) →ₗ[F] (V × V)
  | none => ((w • LinearMap.fst F V V) + LinearMap.snd F V V).prod
      (w • LinearMap.snd F V V)
  | some none => (w • LinearMap.fst F V V).prod
      (LinearMap.fst F V V + w • LinearMap.snd F V V)
  | some (some i) =>
    let T := B.G i + LinearMap.id
    (T.comp (LinearMap.fst F V V) + LinearMap.snd F V V).prod
      (LinearMap.fst F V V + T.comp (LinearMap.snd F V V))

def growD : (V × V) →ₗ[F] (V × V) :=
  ((B.D + LinearMap.id).comp (LinearMap.fst F V V) + (1+B.δ) • LinearMap.snd F V V).prod
    ((1+B.δ) • LinearMap.fst F V V + B.D.comp (LinearMap.snd F V V))

set_option maxHeartbeats 800000 in
def grow : EvenSystem w (V × V) (Option (Option J)) where
  G := B.growG
  D := B.growD
  δ := 1+B.δ
  c := B.c + (1+B.δ)*(1+B.δ)
  bit := by rcases B.bit with h|h <;> simp [h,CharTwo.add_self_eq_zero]
  sq := by
    rintro (_|(_|i)) ⟨x,y⟩ <;> ext <;>
      simp [growG,B.sq,smul_smul,add_assoc,add_left_comm,add_comm,double (F := F),twice (F := F)]
  symp := by
    rintro (_|(_|i)) (_|(_|j)) h ⟨x,y⟩ <;> try contradiction
    all_goals try have hij : i ≠ j := fun e => h (by rw [e])
    all_goals ext <;> simp [growG,add_assoc,add_left_comm,add_comm,twice (F := F)]
    all_goals simp [B.symp i j hij,add_left_comm,add_comm]
  AS := by
    rintro ⟨x,y⟩
    ext <;> simp [growD, B.AS, mul_smul, add_smul, add_assoc,add_left_comm,add_comm,
      double (F := F),twice (F := F)]
  bracket := by
    rintro (_|(_|i)) ⟨x,y⟩ <;> ext <;>
      simp [growD,growG,B.bracket,add_smul,add_assoc,add_left_comm,add_comm,smul_smul,mul_comm,
        twice (F := F)]

theorem zeta_ne (hw : w ≠ 0) (h1 : w ≠ 1) : w+B.δ ≠ 0 := by
  rcases B.bit with h|h <;> simp [h,hw,h1, CharTwo.add_eq_zero]

def twisted (i : J) := B.D + (w+B.δ) • B.G i

theorem twisted_AS (i : J) (x : V) :
    B.twisted i (B.twisted i x) = B.twisted i x +
      (B.c + (w+B.δ)*(w+B.δ) + (w+B.δ)*((w+B.δ)*(w*w))) • x := by
  generalize hz : w+B.δ = z
  unfold twisted
  have he := B.bracket i x
  rw [hz] at he
  simp [hz,B.AS,he,B.sq,mul_smul,add_smul,add_assoc,add_left_comm,add_comm,
    double (F := F)]

theorem twisted_other (i j : J) (hij : i ≠ j) (x : V) :
    B.twisted i (B.G j x) = B.G j (B.twisted i x) + B.G j x := by
  simp [twisted,B.bracket,B.symp i j hij,add_assoc,add_left_comm,add_comm,
    twice (F := F)]

omit [CharP F 2] in
theorem twisted_self (i : J) (x : V) :
    B.twisted i (B.G i x) = B.G i (B.twisted i x) + B.G i x + (w+B.δ) • x := by
  simp [twisted,B.bracket,add_assoc,add_comm]

open scoped Classical
def shift (w c : F) := if c = 0 then w else 0

theorem good (hw : w ≠ 0) (h1 : w ≠ 1) (c : F) :
    shift w c * shift w c + shift w c ≠ c := by
  by_cases h : c = 0
  · rw [h, shift, ite_eq_left rfl, ← mul_add_one]
    exact mul_ne_zero hw (by simpa [CharTwo.add_eq_zero] using h1)
  · simp [shift,h,Ne.symm h]

theorem as_injective (T : V →ₗ[F] V) (c a : F)
    (ht : ∀ x, T (T x) = T x + c • x) (ha : a*a+a ≠ c) (x : V)
    (hx : T x + a • x = 0) : x = 0 := by
  have he : T x = a • x := by
    have h := congrArg (fun z => T x + z) hx
    simpa [twice (F := F)] using h.symm
  have h := ht x
  rw [he,map_smul,he,smul_smul] at h
  have hz : ((a*a+a)-c) • x = 0 := by
    rw [sub_smul,add_smul,h,add_comm (a • x) (c • x), add_assoc, double (F := F),
      add_zero,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ha)

theorem shifted_inj (hw : w ≠ 0) (h1 : w ≠ 1) (T : V →ₗ[F] V) (c : F)
    (ht : ∀ x, T (T x) = T x + c • x) (x : V)
    (hx : T x + (shift w c + 1) • x = 0) : x = 0 := by
  apply as_injective T c _ ht _ x hx
  rw [show (shift w c + 1)*(shift w c + 1) + (shift w c + 1) = shift w c * shift w c + shift w c by
    simp [add_mul,mul_add, add_assoc,add_left_comm,add_comm,
      CharTwo.add_cancel_left]]
  exact good hw h1 c

def beta (i : Option (Option J)) : F :=
  match i with
  | none | some none => B.c
  | some (some _) => B.c + (w+B.δ)*(w+B.δ) + (w+B.δ)*((w+B.δ)*(w*w))

def base (i : Option (Option J)) : V →ₗ[F] V :=
  match i with
  | none | some none => B.D
  | some (some j) => B.twisted j

theorem base_AS (i : Option (Option J)) (x : V) :
    B.base i (B.base i x) = B.base i x + B.beta i • x := by
  rcases i with _|(_|i)
  · exact B.AS x
  · exact B.AS x
  · exact B.twisted_AS i x

def graphs (hw : w ≠ 0) (h1 : w ≠ 1) : GraphSystem F V J where
  G := B.G
  inj := by
    intro i x h
    have he := B.sq i x
    rw [h,map_zero] at he
    exact (smul_eq_zero.mp he.symm).resolve_left (mul_ne_zero hw hw)
  distinct := by
    intro i j hij x h
    have he := B.symp i j hij x
    have hl : B.G i (B.G j x) = (w*w) • x := by rw [← h, B.sq]
    have hr : B.G j (B.G i x) = (w*w) • x := by rw [h, B.sq]
    rw [hl,hr] at he
    exact (add_left_cancel (he.symm.trans (add_zero _).symm))
  P i := B.base i + shift w (B.beta i) • LinearMap.id
  Q i := B.base i + (shift w (B.beta i) + 1) • LinearMap.id
  R := (w+B.δ) • LinearMap.id
  S := ((w+B.δ)/(w*w)) • LinearMap.id
  pinj i := as_injective _ _ _ (B.base_AS i) (good hw h1 _)
  qinj i := shifted_inj hw h1 _ _ (B.base_AS i)
  rinj _ h := (smul_eq_zero.mp h).resolve_left (B.zeta_ne hw h1)
  sinj _ h := (smul_eq_zero.mp h).resolve_left (div_ne_zero (B.zeta_ne hw h1) (mul_ne_zero hw hw))
  lower := by
    intro i x
    simp [base,beta,B.bracket,add_smul,add_assoc,add_left_comm,add_comm,
      twice (F := F)]
  upper := by
    intro i x
    simp only [base,beta,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.add_apply,
      map_add,map_smul,B.sq,smul_smul,div_mul_cancel₀ _ (mul_ne_zero hw hw)]
    simp [B.bracket,add_smul,add_assoc,add_left_comm,add_comm,
      twice (F := F)]
  other := by
    intro i j h x
    simp [base,B.twisted_other i j h,add_smul,add_assoc,add_comm,
      twice (F := F)]
  self := by
    intro i x h
    have he : (w+B.δ) • x = 0 := by
      apply add_right_cancel (b := B.G i (B.twisted i x) + shift w (B.beta (some (some i))) • B.G i x)
      simpa [base,B.twisted_self,add_smul,add_assoc,add_left_comm,add_comm,
        double (F := F),twice (F := F)] using h
    exact (smul_eq_zero.mp he).resolve_left (B.zeta_ne hw h1)

end EvenSystem

theorem even_realizes [CharP F 2] (w : F) (hw : w ≠ 0) (h1 : w ≠ 1)
    (r d : ℕ) (hd : 1 ≤ d) : Realizes F (d*2^r) (2*(r+1)+1) := by
  have aux (n : ℕ) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module F W)
      (_ : FiniteDimensional F W) (I : Type) (_ : Fintype I),
      finrank F W = d*2^n ∧ Fintype.card I = 2*n+1 ∧ Nonempty (EvenSystem w W I) := by
    induction n with
    | zero =>
      exact ⟨Fin d → F, inferInstance, inferInstance, inferInstance, Unit, inferInstance,
        by simp, by simp, ⟨EvenSystem.seed ..⟩⟩
    | succ n ih =>
      obtain ⟨W,_,_,_,I,_,hw',hi,⟨D⟩⟩ := ih
      exact ⟨W × W, inferInstance, inferInstance, inferInstance, Option (Option I), inferInstance,
        by rw [finrank_prod, hw', pow_succ, ← Nat.mul_assoc]; omega, by simp [hi]; omega,
        ⟨D.grow⟩⟩
  obtain ⟨W,_,_,_,I,_,hw',hi,⟨D⟩⟩ := aux r
  exact (D.graphs hw h1).realizes (Nat.mul_pos hd (pow_pos (by decide) _)) hw' (by omega)

theorem disjoint_power_upper {m r : ℕ} (hr : Realizes F (2^r) m) :
    m ≤ 2*(r+1)+1 := by
  obtain ⟨W,_,_,_,I,_,C,hm,hC⟩ := hr
  have he := C.pairwise_bound Finset.univ (fun i _ j _ hij => hC hij)
  rw [Finset.card_univ,hm,C.ambient, ← pow_succ, ← pow_mul, Nat.mul_comm 2,
    ← pow_succ] at he
  have h := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp he
  omega

theorem algebraically_closed_realizes [IsAlgClosed F] (r d : ℕ) (hd : 1 ≤ d) :
    Realizes F (d*2^r) (2*(r+1)+1) := by
  classical
  by_cases h : ringChar F = 2
  · have : CharP F 2 := ringChar.of_eq h
    obtain ⟨w,hw⟩ := Infinite.exists_notMem_finset ({0,1} : Finset F)
    simp at hw
    exact even_realizes w hw.1 hw.2 r d hd
  · obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : F) (by decide : 0 < 2)
    exact odd_realizes (Ring.two_ne_zero h) u (by rwa [pow_two] at hu) r d hd

/-- Theorem 3(a), simultaneous attainment and universal upper bound.
Here h = r+1. The field can in particular be an algebraic closure of any
prime field. -/
theorem disjoint_power_exact (F : Type) [Field F] [IsAlgClosed F] (r : ℕ) :
    IsGreatest {m : ℕ | Realizes F (2^r) m} (2*(r+1)+1) := by
  refine ⟨?_, fun _ h => disjoint_power_upper h⟩
  exact (show Realizes F (2^r) (2*(r+1)+1) by
    simpa only [one_mul] using algebraically_closed_realizes (F := F) r 1 le_rfl)

theorem even_field_realizes [Fintype F] [CharP F 2] (hq : 3 ≤ Fintype.card F) (r : ℕ) :
    Realizes F (2^r) (2*(r+1)+1) := by
  classical
  have hlt : ({0,1} : Finset F).card < (Finset.univ : Finset F).card := by
    rw [Finset.card_pair zero_ne_one, Finset.card_univ]
    omega
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp at hw
  simpa only [one_mul] using even_realizes w hw.1 hw.2 r 1 le_rfl

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers
