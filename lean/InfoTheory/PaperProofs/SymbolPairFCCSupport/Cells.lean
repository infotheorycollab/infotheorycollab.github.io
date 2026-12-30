module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Small
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Basic.Real.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

section
/-! The order-12 and order-4 seeds, the mixed-radix Kronecker sum
and the primitive-cycle condition used by both block constructions. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

abbrev Tile := ℕ → ℕ → Color
def black : Color := (false,false)
def delta (A : Tile) (u v i : ℕ) := xorColor (A u i) (A v i)
def Uniform (n : ℕ) (d : ℕ → Color) :=
  ∀ f : Color → ℝ, 4*∑ i ∈ range n, f (d i) = n*∑ c, f c
def adjacent (n i : ℕ) := if i=0 then 0 else if i+1<n then i+1 else 1
def Independent (n : ℕ) (d : ℕ → Color) :=
  ∀ f : Color → Color → ℝ,
    16*∑ i ∈ range n, f (d i) (d (adjacent n i)) = n*∑ c, ∑ e, f c e

structure GH (n : ℕ) (A : Tile) : Prop where
  pos : 1 ≤ n
  origin : ∀ i < n, A i 0 = black
  balanced : ∀ u < n, ∀ v < n, u ≠ v → Uniform n (delta A u v)

structure CycleGH (n : ℕ) (A : Tile) : Prop extends GH n A where
  large : 16 ≤ n
  joint : ∀ u < n, ∀ v < n, u ≠ v → Independent n (delta A u v)

variable {n m : ℕ} {A B : Tile}

@[simp] theorem xor_zero (a : Color) : xorColor a black = a := by
  simp [xorColor,black]
@[simp] theorem zero_xor (a : Color) : xorColor black a = a := by
  simp [xorColor,black]
@[simp] theorem xor_self (a : Color) : xorColor a a = black := by
  simp [xorColor,black]
theorem xor_swap (a b : Color) : xorColor a b = xorColor b a := by
  simp [xorColor,Bool.xor_comm]
theorem xor_shuffle (a b c d : Color) :
    xorColor (xorColor a b) (xorColor c d) = xorColor (xorColor a c) (xorColor b d) := by
  simp [xorColor,Bool.xor_left_comm]

theorem xor_sum (f : Color → ℝ) (a : Color) :
    ∑ c, f (xorColor a c) = ∑ c, f c := by
  have he : Function.Involutive (xorColor a) := by
    intro c
    simp [xorColor]
  exact he.bijective.sum_comp f

theorem Uniform.shift {d : ℕ → Color} (hd : Uniform n d) (a : Color) :
    Uniform n (fun i => xorColor a (d i)) := by
  intro f
  simpa only [xor_sum] using hd (fun c => f (xorColor a c))

theorem Independent.shift {d : ℕ → Color} (hd : Independent n d) (a : Color) :
    Independent n (fun i => xorColor a (d i)) := by
  intro f
  have h := hd (fun c e => f (xorColor a c) (xorColor a e))
  simp_rw [xor_sum] at h
  rw [xor_sum (fun c => ∑ e, f c e)] at h
  exact h

theorem split_sum (f : ℕ → ℝ) (m n : ℕ) :
    ∑ i ∈ range (m*n), f i = ∑ j ∈ range m, ∑ i ∈ range n, f (j*n+i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

def tensor (A B : Tile) (n : ℕ) : Tile :=
  fun u i => xorColor (A (u/n) (i/n)) (B (u%n) (i%n))

theorem tensor_delta {i : ℕ} (hi : i < n) (j u v : ℕ) :
    delta (tensor A B n) u v (j*n+i) =
      xorColor (delta A (u/n) (v/n) j) (delta B (u%n) (v%n) i) := by
  have hn : 0 < n := by omega
  have hd : (j*n+i)/n = j := by rw [Nat.add_comm,Nat.add_mul_div_right _ _ hn,Nat.div_eq_of_lt hi,zero_add]
  have hm : (j*n+i)%n = i := by rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hi]
  simp only [delta,tensor,hd,hm]
  exact xor_shuffle _ _ _ _

theorem separate_indices {u v : ℕ} (hne : u ≠ v) :
    u/n ≠ v/n ∨ u%n ≠ v%n := by
  by_contra! h
  exact hne (by
    have ht := Nat.mod_add_div u n
    rw [h.1,h.2,Nat.mod_add_div] at ht
    exact ht.symm)

theorem GH.tensor (ha : GH m A) (hb : GH n B) :
    GH (m*n) (SymbolPairFCC.tensor A B n) := by
  have hn := hb.pos
  have hm := ha.pos
  have hi (u : ℕ) (hu : u < m*n) : u/n < m := (Nat.div_lt_iff_lt_mul hn).2 hu
  have hj (u : ℕ) : u%n < n := Nat.mod_lt u hn
  refine ⟨Nat.mul_pos hm hn,?_,?_⟩
  · intro i h
    simp [SymbolPairFCC.tensor, ha.origin _ (hi i h),hb.origin _ (hj i)]
  intro u hu v hv hne f
  rw [split_sum]
  have he (j : ℕ) : (∑ i ∈ range n, f (delta (SymbolPairFCC.tensor A B n) u v (j*n+i))) =
      ∑ i ∈ range n, f (xorColor (delta A (u/n) (v/n) j) (delta B (u%n) (v%n) i)) := by
    apply sum_congr rfl
    intro i h
    rw [tensor_delta (mem_range.mp h)]
  simp_rw [he]
  rcases separate_indices (n := n) hne with h|h
  · rw [sum_comm,Finset.mul_sum]
    have hh (i : ℕ) :
        4*(∑ j ∈ range m, f (xorColor (delta A (u/n) (v/n) j) (delta B (u%n) (v%n) i))) =
        m*∑ c, f c := by
      simp_rw [fun j => xor_swap (delta A (u/n) (v/n) j) (delta B (u%n) (v%n) i)]
      exact (ha.balanced _ (hi u hu) _ (hi v hv) h).shift _ f
    simp_rw [hh]
    simp
    ring
  · rw [Finset.mul_sum]
    have hh (j : ℕ) :
        4*(∑ i ∈ range n, f (xorColor (delta A (u/n) (v/n) j) (delta B (u%n) (v%n) i))) =
        n*∑ c, f c := (hb.balanced _ (hj u) _ (hj v) h).shift _ f
    simp_rw [hh]
    simp
    ring

def digits (L : List ℕ) : Tile := fun i j => color ((L[i]?.getD 0 >>> (2*j))%4)

def twelve : Tile := digits
  [0,2190204,13679076,1503900,5148276,8333712,16377348,10984716,10171512,7196904,11945952,13131672]
def four : Tile := digits [0,228,120,156]

abbrev Seed (n : ℕ) (A : Tile) :=
  (∀ i : Fin n, A i 0 = black) ∧
    ∀ u v : Fin n, u ≠ v → ∀ c : Color,
      ((List.range n).map fun i => if delta A u v i = c then (1:ℕ) else 0).sum*4 = n

theorem seed_sound (hn : 1 ≤ n) (h : Seed n A) : GH n A := by
  refine ⟨hn,fun i hi => h.1 ⟨i,hi⟩,?_⟩
  intro u hu v hv hne f
  have he (c : Color) :
      4*∑ i ∈ range n, (if delta A u v i = c then (1:ℝ) else 0) = n := by
    have hh := h.2 ⟨u,hu⟩ ⟨v,hv⟩ (fun e => hne (congrArg Fin.val e)) c
    have ht : (List.range n).toFinset = range n := by ext; simp
    rw [mul_comm,← ht,List.sum_toFinset _ List.nodup_range]
    have hcast := congrArg (fun i : ℕ => (i:ℝ)) hh
    simpa [Function.comp_def] using hcast
  have hi (i : ℕ) : f (delta A u v i) =
      ∑ c, (if delta A u v i = c then (1:ℝ) else 0)*f c := by simp
  simp_rw [hi]
  rw [sum_comm]
  simp only [← Finset.sum_mul]
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc,he]
  rw [← Finset.mul_sum]

theorem twelve_gh : GH 12 twelve := by
  apply seed_sound (by decide)
  decide +kernel

theorem four_gh : GH 4 four := by
  apply seed_sound (by decide)
  decide +kernel

def powerTile (A : Tile) (n : ℕ) : ℕ → Tile
  | 0 => fun _ _ => black
  | a+1 => tensor (powerTile A n a) A n

theorem GH.power (h : GH n A) (a : ℕ) : GH (n^a) (powerTile A n a) := by
  induction a with
  | zero => exact ⟨by simp,fun _ _ => rfl,fun u hu v hv hne => by simp at hu hv; omega⟩
  | succ a ih =>
    rw [pow_succ,powerTile]
    exact ih.tensor h

def outer64 := powerTile four 4 3
theorem outer64_gh : GH 64 outer64 := by
  exact four_gh.power 3

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Primitive cycles in extensions of the four-element field.
All choices of primitive polynomial and all zero-preserving numberings
of the four symbols have the same required joint transition counts. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

theorem uniform_map {E V : Type} [AddCommGroup E] [Fintype E] [AddCommGroup V] [Fintype V]
    (g : E → V) (ha : ∀ x y, g (x+y) = g x + g y)
    (hs : Function.Surjective g) (f : V → ℝ) :
    (Fintype.card V:ℝ)*∑ i, f (g i) = (Fintype.card E:ℝ)*∑ v, f v := by
  have he (v : V) : ∑ i, f (g i + v) = ∑ i, f (g i) := by
    obtain ⟨j,rfl⟩ := hs v
    simp_rw [← ha]
    exact Equiv.sum_comp (Equiv.addRight j) (fun i => f (g i))
  have hf (i : E) : ∑ v, f (g i + v) = ∑ v, f v :=
    Equiv.sum_comp (Equiv.addLeft (g i)) f
  have h := sum_comm (s := univ) (t := univ) (f := fun v i => f (g i+v))
  simp_rw [he,hf] at h
  simpa using h

variable {K E : Type} [Field K] [Field E] [Fintype K] [Fintype E]
variable {n : ℕ}

theorem primitive_exists (E : Type) [Field E] [Fintype E] :
    ∃ g : E, g ≠ 0 ∧ orderOf g = Fintype.card E - 1 := by
  classical
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Eˣ)
  refine ⟨g,g.ne_zero,?_⟩
  rw [orderOf_units,orderOf_eq_card_of_forall_mem_zpowers hg,Nat.card_eq_fintype_card,
    Fintype.card_units]

def walkField (g : E) (i : ℕ) := if i=0 then 0 else g^(i-1)

theorem powers_cover {g : E} (hc : Fintype.card E = n) (h0 : g ≠ 0)
    (ho : orderOf g = n-1) : Function.Bijective (fun i : Fin n => walkField g i) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,by simp [hc]⟩
  intro i j h
  simp only [walkField] at h
  split at h <;> split at h
  · omega
  · exact False.elim ((pow_ne_zero _ h0) h.symm)
  · exact False.elim ((pow_ne_zero _ h0) h)
  · have hi : i.val-1 ∈ Set.Iio (orderOf g) := by rw [Set.mem_Iio,ho];omega
    have hj : j.val-1 ∈ Set.Iio (orderOf g) := by rw [Set.mem_Iio,ho];omega
    have := pow_injOn_Iio_orderOf hi hj h
    omega

omit [Fintype E] in
theorem powers_succ {g : E} (ho : orderOf g = n-1) {i : ℕ} (h : i < n) :
    walkField g (adjacent n i) = g * walkField g i := by
  by_cases hi : i=0
  · simp [adjacent,hi,walkField]
  unfold adjacent
  rw [ite_eq_right hi]
  conv_rhs => rw [walkField,ite_eq_right hi]
  split
  · simp only [walkField,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
    rw [← pow_succ',Nat.sub_add_cancel (show 1 ≤ i by omega)]
  · rw [← pow_succ',show i-1+1=orderOf g by omega,pow_orderOf_eq_one]
    simp [walkField]

omit [Fintype E] in
theorem primitive_outside [Algebra K E] (hk : Fintype.card K = 4)
    (hn : 16 ≤ n) {g : E} (ho : orderOf g = n-1) (a : K) :
    g ≠ algebraMap K E a := by
  intro he
  have hh : g^4 = g^1 := by
    rw [he,← map_pow,← hk,FiniteField.pow_card,pow_one]
  have := pow_injOn_Iio_orderOf (show 4 ∈ Set.Iio (orderOf g) by rw [Set.mem_Iio,ho];omega)
    (show 1 ∈ Set.Iio (orderOf g) by rw [Set.mem_Iio,ho];omega) hh
  omega

omit [Fintype K] [Fintype E] in
theorem joint_surjective [Algebra K E] (T : E →ₗ[K] K) (ht : Function.Surjective T)
    {g : E} (hg : ∀ a, g ≠ algebraMap K E a) :
    Function.Surjective (fun z => (T z, T (g*z))) := by
  obtain ⟨e,he⟩ := ht 1
  have hh : ∃ z, T z = 0 ∧ T (g*z) ≠ 0 := by
    by_contra! h
    let a := T (g*e)
    have h1 (z : E) : T ((g-algebraMap K E a)*z) = 0 := by
      have h2 := h (z-T z • e) (by rw [map_sub,map_smul,he,smul_eq_mul,mul_one,sub_self])
      rw [mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul] at h2
      rw [sub_mul,← Algebra.smul_def,map_sub,map_smul,smul_eq_mul,mul_comm a]
      exact h2
    have ht' := h1 (e/(g-algebraMap K E a))
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr (hg a)),he] at ht'
    exact one_ne_zero ht'
  obtain ⟨z,hz,hz'⟩ := hh
  rintro ⟨u,v⟩
  refine ⟨u • e + ((v-u*T (g*e))/T (g*z)) • z,?_⟩
  simp only [mul_add,mul_smul_comm,map_add,map_smul,hz,he,smul_eq_mul,mul_zero,mul_one,
    add_zero,div_mul_cancel₀ _ hz',add_sub_cancel]


omit [Fintype K] in
theorem color_add [CharP K 2] (b : K ≃ Color) (h : b 0 = black) (x y : K) :
    b (x+y) = xorColor (b x) (b y) := by
  have hu : ∀ a b c : Color, a ≠ black → b ≠ black → c ≠ black →
      a ≠ b → a ≠ c → b ≠ c → c = xorColor a b := by decide
  by_cases hx : x=0
  · simp [hx,h]
  by_cases hy : y=0
  · simp [hy,h]
  by_cases he : x=y
  · simp [he,CharTwo.add_self_eq_zero,h]
  apply hu <;> simp [← h,b.injective.eq_iff,hx,hy,CharTwo.add_eq_zero,he]

def traceTile [Algebra K E] (g : E) (b : K ≃ Color) : Tile :=
  fun u i => b (Algebra.trace K E (walkField g u * walkField g i))

theorem trace_cycle [Algebra K E] [CharP E 2] [CharP K 2] (b : K ≃ Color) (hb : b 0 = black)
    (hk : Fintype.card K = 4) (hc : Fintype.card E = n)
    (hn : 16 ≤ n) {g : E} (h0 : g ≠ 0) (ho : orderOf g = n-1) :
    CycleGH n (traceTile g b) := by
  have hbi := powers_cover hc h0 ho
  have hT := Algebra.trace_surjective K E
  have hi (u : ℕ) (hu : u < n) (v : ℕ) (hv : v < n) (hne : u ≠ v) :
      Independent n (delta (traceTile g b) u v) := by
    let z := walkField g u + walkField g v
    have hz : z ≠ 0 := by
      intro he
      have hh := CharTwo.add_eq_zero.mp he
      exact hne (congrArg Fin.val (hbi.1 (a₁ := ⟨u,hu⟩) (a₂ := ⟨v,hv⟩) hh))
    let T := Algebra.trace K E
    let G : E → K × K := fun i => (T (z*i), T (g*(z*i)))
    have hs : Function.Surjective G := by
      intro p
      obtain ⟨x,hx⟩ := joint_surjective T hT (primitive_outside hk hn ho) p
      exact ⟨x/z,by simp only [G,mul_div_cancel₀ _ hz];exact hx⟩
    have ha (x y : E) : G (x+y) = G x + G y := by
      simp [G,mul_add,map_add]
    have hd (i : ℕ) : delta (traceTile g b) u v i = b (T (z*walkField g i)) := by
      simp only [delta,traceTile,z,add_mul,T,map_add,color_add b hb]
    intro f
    let F (p : K × K) := f (b p.1) (b p.2)
    have ht := uniform_map G ha hs F
    have he : ∑ p, F p = ∑ c, ∑ e, f c e := by
      rw [Fintype.sum_prod_type]
      simp only [F]
      simp_rw [fun i => b.sum_comp (f (b i))]
      exact b.sum_comp (fun c => ∑ e, f c e)
    rw [he,hc,Fintype.card_prod,hk,← hbi.sum_comp (fun x => F (G x))] at ht
    norm_num only [Nat.cast_mul,Nat.cast_ofNat] at ht
    rw [← Fin.sum_univ_eq_sum_range]
    convert ht using 1
    congr 1

    apply sum_congr rfl
    intro i _
    rw [hd,hd,powers_succ ho i.isLt]
    simp only [F,G]
    rw [mul_left_comm z g]
  refine ⟨⟨by omega,?_,?_⟩,hn,hi⟩
  · intro i _
    simp [traceTile,walkField,hb]
  · intro u hu v hv hne f
    have h := hi u hu v hv hne (fun c _ => f c)
    simp only [sum_const,card_univ,show Fintype.card Color=4 by decide,nsmul_eq_mul,
      ← Finset.mul_sum] at h
    norm_num at h
    linarith

theorem powers_four {a : ℕ} (ha : 2 ≤ a) : ∃ A, CycleGH (4^a) A := by
  let K := GaloisField 2 2
  let E := GaloisField 2 (2*a)
  let : Fintype K := Fintype.ofFinite K
  let : Fintype E := Fintype.ofFinite E
  have hk : Fintype.card K = 4 := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 2 (by decide)]
    rfl
  have hc : Fintype.card E = 4^a := by
    rw [← Nat.card_eq_fintype_card,GaloisField.card 2 (2*a) (by omega),pow_mul]
    rfl
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 2) (K := K) (L := E)
    (by rw [GaloisField.finrank 2 (show 2 ≠ 0 by decide),GaloisField.finrank 2
      (show 2*a ≠ 0 by omega)];exact dvd_mul_right _ _)
  let : Algebra K E := f.toAlgebra
  obtain ⟨g,hg,ho⟩ := primitive_exists E
  rw [hc] at ho
  let c : K ≃ Color := Fintype.equivOfCardEq (hk.trans (by decide))
  let b := c.trans (Equiv.swap (c 0) black)
  exact ⟨_,trace_cycle b (by simp [b]) hk hc (Nat.pow_le_pow_right (show 0 < 4 by decide) ha) hg ho⟩

end InfoTheory.PaperProofs.SymbolPairFCC
end

section
/-! Exact internal-read bookkeeping. A primitive traversal omits
column zero and cuts the cyclic edge back to column one. -/
open Finset
namespace InfoTheory.PaperProofs.SymbolPairFCC

def reads : Word → ℝ
  | [] => 0
  | b::bs => walk b bs

def joinCost (x y : Word) : ℝ :=
  if x=[] ∨ y=[] then 0 else edge (finalBit x) (first y)

def interiorDistance (x y : Word) := reads (diff x y)

theorem reads_zero (x : Word) : 0 ≤ reads x := by
  cases x <;> simp [reads]

theorem join_bounds (x y : Word) : 0 ≤ joinCost x y ∧ joinCost x y ≤ 1 := by
  have h (a b : Bool) : edge a b ≤ 1 := by cases a <;> cases b <;> decide
  unfold joinCost
  split
  · norm_num
  exact ⟨by positivity,by exact_mod_cast h _ _⟩

theorem joined (x y : Word) :
    reads (x++y) = reads x + joinCost x y + reads y := by
  have he (a b : Bool) (p q : Word) :
      walk a (p ++ b::q) = walk a p + edge (lastBit a p) b + walk b q := by
    induction p generalizing a with
    | nil => simp [walk,lastBit]
    | cons c p ih =>
      rw [List.cons_append,walk,walk,lastBit,ih];omega
  cases x <;> cases y <;> simp [reads,joinCost,first,finalBit,he]

theorem reads_append (x y : Word) : reads x + reads y ≤ reads (x++y) := by
  rw [joined];linarith [(join_bounds x y).1]

theorem join_app (x y z : Word) (hy : 0 < y.length) : joinCost (x++y) z = joinCost y z := by
  have he (a b : Bool) (p q : Word) :
      lastBit a (p ++ b::q) = lastBit b q := by
    induction p generalizing a with
    | nil => rfl
    | cons c p ih => exact ih c
  cases y with
  | nil => simp at hy
  | cons b q => cases x <;> simp [joinCost,finalBit,he]

def serial : ℕ → (ℕ → Word) → Word
  | 0, _ => []
  | n+1, f => serial n f ++ f n

variable {f g : ℕ → Word} {n : ℕ}

theorem serial_length (n : ℕ) (f : ℕ → Word) :
    (serial n f).length = ∑ i ∈ range n, (f i).length := by
  induction n with
  | zero => simp [serial]
  | succ n ih => simp [serial,ih,sum_range_succ]

theorem serial_equal (h : ∀ i < n, (f i).length = (g i).length) :
    (serial n f).length = (serial n g).length := by
  rw [serial_length,serial_length]
  exact sum_congr rfl fun i hi => h i (mem_range.mp hi)

theorem serial_diff (h : ∀ i < n, (f i).length = (g i).length) :
    diff (serial n f) (serial n g) = serial n (fun i => diff (f i) (g i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh (i : ℕ) (hi : i<n) := h i (by omega)
    rw [serial,serial,serial,diff_append (serial_equal hh),ih hh]

theorem serial_lower (n : ℕ) (f : ℕ → Word) :
    ∑ i ∈ range n, reads (f i) ≤ reads (serial n f) := by
  induction n with
  | zero => simp [serial,reads]
  | succ n ih =>
    rw [sum_range_succ,serial]
    linarith [reads_append (serial n f) (f n)]

theorem serial_end (hn : 1 ≤ n) (hf : ∀ i < n, 0 < (f i).length) :
    first (serial n f) = first (f 0) ∧ finalBit (serial n f) = finalBit (f (n-1)) ∧
    0 < (serial n f).length := by
  have he (x y : Word) (hx : 0 < x.length) : first (x++y) = first x := by
    cases x <;> simp_all [first]
  have ht (x y : Word) (hy : 0 < y.length) : finalBit (x++y) = finalBit y := by
    have hm (a b : Bool) (p q : Word) : lastBit a (p ++ b::q) = lastBit b q := by
      induction p generalizing a with
      | nil => rfl
      | cons c p ih => exact ih c
    cases y with
    | nil => simp at hy
    | cons b q => cases x <;> simp [finalBit,hm]
  induction n with
  | zero => omega
  | succ n ih =>
    have hh := hf n (by omega)
    rw [serial,ht _ _ hh,Nat.add_sub_cancel,List.length_append]
    refine ⟨?_,rfl,by omega⟩
    by_cases hz : n=0
    · simp [hz,serial]
    obtain ⟨h1,_,h2⟩ := ih (by omega) (fun i hi => hf i (by omega))
    rw [he _ _ h2,h1]

theorem serial_run (hf : ∀ i < n, 0 < (f i).length) :
    reads (serial n f) + joinCost (serial n f) (f n) =
      ∑ i ∈ range n, (reads (f i) + joinCost (f i) (f (i+1))) := by
  induction n with
  | zero => simp [serial,reads,joinCost]
  | succ n ih =>
    rw [sum_range_succ,serial,join_app _ _ _ (hf n (by omega)),joined]
    linarith [ih (fun i hi => hf i (by omega))]

def fragment (n : ℕ) (f : ℕ → Word) := serial (n-1) fun i => f (i+1)
def groupWord (n : ℕ) (omitZero : Bool) (f : ℕ → Word) :=
  (if omitZero then [] else f 0) ++ fragment n f

theorem fragment_end (hn : 2 ≤ n) (hf : ∀ i < n, 0 < (f i).length) :
    first (fragment n f) = first (f 1) ∧ finalBit (fragment n f) = finalBit (f (n-1)) ∧
    0 < (fragment n f).length := by
  have h := serial_end (n := n-1) (f := fun i => f (i+1)) (by omega)
    (fun i hi => hf _ (by omega))
  rw [show n-1-1+1=n-1 by omega] at h
  exact h

theorem fragment_cycle (hn : 2 ≤ n) (hf : ∀ i < n, 0 < (f i).length) :
    reads (fragment n f) + joinCost (fragment n f) (fragment n f) +
      reads (f 0) + joinCost (f 0) (f 0) =
      ∑ i ∈ range n, (reads (f i) + joinCost (f i) (f (adjacent n i))) := by
  have he := fragment_end hn hf
  have hx : joinCost (fragment n f) (fragment n f) = joinCost (f (n-1)) (f 1) := by
    have h0 := List.ne_nil_of_length_pos he.2.2
    have h1 := List.ne_nil_of_length_pos (hf 1 (by omega))
    have h2 := List.ne_nil_of_length_pos (hf (n-1) (by omega))
    simp [joinCost,h0,h1,h2,he.1,he.2.1]
  rw [hx]
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  let g (i : ℕ) := f (i+1)
  have hh := serial_run (n := k) (f := g) (fun i hi => hf _ (by omega))
  have hsum : (∑ i ∈ range k, (reads (f (i+1)) + joinCost (f (i+1))
      (f (adjacent (k+2) (i+1))))) =
      ∑ i ∈ range k, (reads (g i) + joinCost (g i) (g (i+1))) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp [adjacent,g,show i+1+1<k+2 by omega]
  rw [sum_range_succ',sum_range_succ,hsum,← hh]
  rw [show adjacent (k+2) 0=0 by simp [adjacent],
    show adjacent (k+2) (k+1)=1 by simp [adjacent]]
  change reads (serial (k+1) g) + joinCost (g k) (f 1) + _ + _ = _
  rw [serial,joined]
  unfold g
  ring

theorem group_length {B : ℕ} (hn : 2 ≤ n) (hf : ∀ i < n, (f i).length = B) (b : Bool) :
    (groupWord n b f).length + bit b * B = n * B := by
  have he : (fragment n f).length = (n-1)*B := by
    rw [fragment,serial_length]
    have hh := sum_congr (s₁ := range (n-1)) (f := fun i => (f (i+1)).length)
      (g := fun _ => B) rfl (fun i hi => hf (i+1) (by have := mem_range.mp hi;omega))
    simpa using hh
  have h0 := hf 0 (by omega)
  have ht : n*B = (n-1)*B+B := by
    conv_lhs => rw [← Nat.sub_add_cancel (show 1 ≤ n by omega),Nat.succ_mul]
  cases b <;> simp [groupWord,he,h0,bit] <;> omega

theorem group_diff (hn : 2 ≤ n) (h : ∀ i < n, (f i).length = (g i).length) (b : Bool) :
    diff (groupWord n b f) (groupWord n b g) =
      groupWord n b (fun i => diff (f i) (g i)) := by
  unfold groupWord fragment
  rw [diff_append (by cases b <;> simp [h 0 (by omega)]),
    serial_diff (f := fun i => f (i+1)) (g := fun i => g (i+1))
      (fun i hi => h _ (by omega))]
  cases b <;> rfl

theorem group_lower (hn : 2 ≤ n) (hf : ∀ i < n, 0 < (f i).length) (b : Bool) :
    (∑ i ∈ range n, (reads (f i) + joinCost (f i) (f (adjacent n i)))) ≤
      reads (groupWord n b f) + bit b * reads (f 0) + 2 := by
  rw [← fragment_cycle hn hf]
  have h0 := (join_bounds (f 0) (f 0)).2
  have ht := (join_bounds (fragment n f) (fragment n f)).2
  cases b <;> simp [groupWord,bit] <;> linarith [reads_append (f 0) (fragment n f)]

def pattern (c : Color) : Word := [c.1 ^^ c.2,c.1,c.2]
def rim (x y : Color) : ℝ := edge x.2 (y.1 ^^ y.2)
def active (x : Color) : ℝ := if x=black then 0 else 1

theorem pattern_diff (x y : Color) :
    diff (pattern x) (pattern y) = pattern (xorColor x y) := by
  revert x y
  decide

theorem rim_same (x : Color) : rim x x = active x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [rim,active,black,edge,bit]

theorem pattern_reads (x : Color) : reads (pattern x) = 2*active x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [reads,pattern,walk,edge,bit,active,black]

theorem pattern_cost (x y : Color) :
    joinCost (pattern x) (pattern y) = rim x y := by
  rfl

theorem sum_rim (x y : Color) :
    ∑ c, rim (xorColor x c) (xorColor y c) = 3 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    norm_num [Fintype.sum_prod_type,Fintype.sum_bool,xorColor,rim,edge,bit]

theorem sum_pair_rim (x y : Color) :
    ∑ c, ∑ d, rim (xorColor x c) (xorColor y d) = 12 := by
  simp_rw [fun c => xor_sum (rim (xorColor x c)) y]
  rw [xor_sum (fun c => ∑ d, rim c d) x]
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,rim,edge,bit]

theorem sum_active : ∑ c, active c = 3 := by
  norm_num [Fintype.sum_prod_type,Fintype.sum_bool,active,black]

end InfoTheory.PaperProofs.SymbolPairFCC
end
