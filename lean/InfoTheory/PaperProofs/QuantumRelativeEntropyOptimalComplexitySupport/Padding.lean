module
public import Mathlib.Data.Finset.Powerset
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Abel

/-! The padded reflection in Lemma 4. The system and the environment have
arbitrary finite index types, with no equality of their dimensions. -/
@[expose] public section
noncomputable section
open Matrix Finset
open scoped Matrix

namespace InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Padding

variable {D E : Type} [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E]

def marginal (x : D × E → ℂ) : Matrix D D ℂ :=
  Matrix.of fun i j => ∑ k, x (i,k) * star (x (j,k))

def pad (x : D × E → ℂ) (z : ℂ) : D × E × Bool → ℂ :=
  fun i => if i.2.2 then z * x (i.1,i.2.1) else 0

omit [Fintype D] [DecidableEq D] [DecidableEq E] in
lemma marginal_pad (x : D × E → ℂ) {z : ℂ} (hz : star z * z = 1) :
    marginal (pad x z) = marginal x := by
  ext i j
  simp only [marginal,Matrix.of_apply,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  simp only [pad,Fintype.sum_bool, ite_true, Bool.false_eq_true,ite_false,star_mul,star_zero,zero_mul,add_zero]
  linear_combination x (i,k) * star (x (j,k)) * hz

omit [DecidableEq D] [DecidableEq E] in
lemma pad_norm (x : D × E → ℂ) (hx : star x ⬝ᵥ x = 1) {z : ℂ} (hz : star z * z = 1) :
    star (pad x z) ⬝ᵥ pad x z = 1 := by
  rw [← hx]
  simp only [dotProduct,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [pad,Fintype.sum_bool, ite_true, Bool.false_eq_true,ite_false, Pi.star_apply,star_mul,star_zero,zero_mul,add_zero]
  linear_combination star (x (i,j)) * x (i,j) * hz

variable {H : Type} [Fintype H] [DecidableEq H]

def reflector (v : H → ℂ) : Matrix H H ℂ := 1 - vecMulVec v (star v)

omit [Fintype H] in
lemma self_adjoint (v : H → ℂ) : (reflector v)ᴴ = reflector v := by
  unfold reflector
  rw [conjTranspose_sub,conjTranspose_one]
  congr 1
  ext i j
  simp [vecMulVec_apply,mul_comm]

lemma involution (v : H → ℂ) (hv : star v ⬝ᵥ v = 2) :
    reflector v * reflector v = 1 := by
  unfold reflector
  rw [sub_mul,one_mul,mul_sub,mul_one,vecMulVec_mul_vecMulVec,hv,two_smul,vecMulVec_add]
  abel

lemma delta_norm (i : H) (y : H → ℂ) (hy : star y ⬝ᵥ y = 1) (h0 : y i = 0) :
    star (Pi.single i 1 - y) ⬝ᵥ (Pi.single i 1 - y) = 2 := by
  rw [show star (Pi.single i 1 - y) = star (Pi.single i 1 : H → ℂ) - star y by ext k; by_cases h : k = i <;> simp [h], Pi.star_single,star_one, sub_dotProduct, dotProduct_sub,dotProduct_sub,
    hy,single_dotProduct,single_dotProduct,dotProduct_single]
  simp [h0,one_add_one_eq_two]

lemma reflection_action (i : H) (y : H → ℂ) (h0 : y i = 0) :
    reflector (Pi.single i 1 - y) *ᵥ Pi.single i 1 = y := by
  rw [reflector,sub_mulVec,one_mulVec,vecMulVec_mulVec,dotProduct_single]
  simp [h0]

theorem padded_oracle (x : D × E → ℂ) (hx : star x ⬝ᵥ x = 1)
    (i : D) (j : E) {z : ℂ} (hz : star z * z = 1) :
    let init : D × E × Bool → ℂ := Pi.single (i,j,false) 1
    let R := reflector (init - pad x z)
    Rᴴ = R ∧ R * R = 1 ∧ R *ᵥ init = pad x z ∧
      marginal (R *ᵥ init) = marginal x := by
  intro init R
  have ha : R *ᵥ init = pad x z := reflection_action _ _ (by simp [pad])
  exact ⟨self_adjoint _,involution _ (delta_norm _ _ (pad_norm x hx hz) (by simp [pad])),
    ha, (by rw [ha,marginal_pad x hz])⟩

/-- Finite shared random phase instead of a continuous uniform phase. -/
lemma phase_sum {z : ℂ} {n a b : ℕ} (hz : IsPrimitiveRoot z n)
    (hu : star z * z = 1) (ha : a < n) (hb : b < n) :
    ∑ i ∈ range n, (z^i)^a * star ((z^i)^b) = if a = b then (n:ℂ) else 0 := by
  have hc : star (z^b) * z^b = 1 := by rw [star_pow, ← mul_pow, hu, one_pow]
  have hs (i : ℕ) : (z^i)^a * star ((z^i)^b) = (z^a * star (z^b))^i := by
    rw [mul_pow, ← star_pow,pow_right_comm z a i,pow_right_comm z b i]
  simp_rw [hs]
  split_ifs with h
  · rw [h,mul_comm,hc]
    simp
  have hn : z^a * star (z^b) ≠ 1 := by
    intro he
    apply h
    apply hz.pow_inj ha hb
    calc
      z^a = (z^a * star (z^b))*z^b := by rw [mul_assoc,hc,mul_one]
      _ = z^b := by rw [he,one_mul]
  have he := geom_sum_mul (z^a * star (z^b)) n
  rw [mul_pow,← star_pow,pow_right_comm z a n,pow_right_comm z b n,
    hz.pow_eq_one,one_pow,one_pow,star_one,mul_one,sub_self] at he
  exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hn)

variable {m : ℕ}

def count (t : Fin m → D × E × Bool) := #{i | (t i).2.2}

def coeff (v : D × E × Bool → ℂ) (t : Fin m → D × E × Bool) := ∏ i, v (t i)

omit [Fintype D] [Fintype E] in
lemma branch (x : D × E → ℂ) (i : D) (j : E) (z : ℂ) (t : Fin m → D × E × Bool) :
    let init : D × E × Bool → ℂ := Pi.single (i,j,false) 1
    coeff (init - pad x z) t = z^(count t) * coeff (init - pad x 1) t := by
  intro init
  unfold count coeff
  rw [← prod_const, prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro k _
  rcases h : t k with ⟨d,e,f⟩
  cases f <;> simp [init,pad,Pi.single_apply]

omit [Fintype D] [Fintype E] in
/-- Entrywise phase averaging of m program copies deletes exactly the
off-diagonal blocks between sectors with different flag counts.
Both sides use the unnormalized program vector (common factor 2^m). -/
theorem phase_twirl (x : D × E → ℂ) (i : D) (j : E) {z : ℂ}
    (hz : IsPrimitiveRoot z (m+1))
    (s t : Fin m → D × E × Bool) :
    let init : D × E × Bool → ℂ := Pi.single (i,j,false) 1
    let w := fun u : ℂ => coeff (m:=m) (init - pad x u)
    (∑ k ∈ range (m+1), w (z^k) s * star (w (z^k) t)) =
      if count s = count t then ((m+1:ℕ):ℂ) * (w 1 s * star (w 1 t)) else 0 := by
  intro init w
  have hu : star z * z = 1 := by
    rw [Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,
      hz.norm'_eq_one (by omega),one_pow,Complex.ofReal_one]
  have hb (r : Fin m → D × E × Bool) : count r < m+1 := by
    apply Nat.lt_succ_of_le
    exact (card_filter_le _ _).trans_eq (by simp)
  have aux (k : ℕ) : w (z^k) s * star (w (z^k) t) =
      ((z^k)^count s * star ((z^k)^count t)) * (w 1 s * star (w 1 t)) := by
    rw [show w (z^k) s = _ from branch x i j (z^k) s,
        show w (z^k) t = _ from branch x i j (z^k) t,star_mul]
    dsimp [w,init]
    ring
  simp_rw [aux]
  rw [← sum_mul,phase_sum hz hu (hb s) (hb t)]
  split_ifs <;> simp

/-! In the branch with j input copies, the map W coherently fills all
j-subsets and inserts the known basis state elsewhere. Its columns have
squared norm choose(m,j), so the branch probability cancels the normalization. -/
abbrev Target (m : ℕ) (D E : Type) := Fin m → D × E × Bool
abbrev Input (j : ℕ) (D E : Type) := Fin j → D × E
def mask (t : Target m D E) := univ.filter fun i => (t i).2.2
variable {j : ℕ}
abbrev Masks (m j : ℕ) := ↥((univ : Finset (Fin m)).powersetCard j)
def slots (s : Masks m j) : s.val ≃ Fin j :=
  Finset.equivFinOfCardEq (mem_powersetCard.mp s.property).2

def place (d : D) (e : E) (s : Masks m j) (u : Input j D E) : Target m D E :=
  fun i => if h : i ∈ s.val then
    ((u (slots s ⟨i,h⟩)).1,(u (slots s ⟨i,h⟩)).2,true) else (d,e,false)

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
lemma mask_place (d : D) (e : E) (s : Masks m j) (u : Input j D E) :
    mask (place d e s u) = s.val := by
  ext i
  rw [mask,mem_filter];by_cases h : i ∈ s.val <;> simp [place,h]

def read (s : Masks m j) (t : Target m D E) : Input j D E :=
  fun k => ((t ((slots s).symm k).val).1,(t ((slots s).symm k).val).2.1)

omit [Fintype D] [Fintype E] [DecidableEq D] [DecidableEq E] in
lemma read_place (d : D) (e : E) (s : Masks m j) (u : Input j D E) :
    read s (place d e s u) = u := by
  ext k <;> simp [read,place]

def embed (d : D) (e : E) (s : Masks m j) : Matrix (Target m D E) (Input j D E) ℂ :=
  Matrix.of fun t u => if t = place d e s u then 1 else 0

def W (m j : ℕ) (d : D) (e : E) : Matrix (Target m D E) (Input j D E) ℂ :=
  ∑ s : Masks m j, embed d e s

lemma embed_product (d : D) (e : E) (s r : Masks m j) :
    (embed d e s)ᴴ * embed d e r = if s=r then 1 else 0 := by
  ext u v
  have he : place d e s u = place d e r v ↔ s=r ∧ u=v := by
    constructor
    · intro h
      have he : s=r := Subtype.ext (by simpa only [mask_place] using congrArg mask h)
      subst r
      exact ⟨rfl,by simpa only [read_place] using congrArg (read s) h⟩
    · rintro ⟨rfl,rfl⟩
      rfl
  by_cases a : s=r <;> by_cases b : u=v <;>
    simp [Matrix.mul_apply,embed,Matrix.one_apply,a,b,apply_ite] <;> grind

theorem W_norm (m j : ℕ) (d : D) (e : E) :
    (W m j d e)ᴴ * W m j d e = ((m.choose j : ℂ) • (1:Matrix (Input j D E) (Input j D E) ℂ)) := by
  rw [W,conjTranspose_sum,Matrix.sum_mul]
  simp [Matrix.mul_sum,embed_product,Masks,card_powersetCard,
    nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

def wave (j : ℕ) (x : D × E → ℂ) (u : Input j D E) := ∏ i, -x (u i)
def initial (d : D) (e : E) (x : D × E → ℂ) := Pi.single (d,e,false) 1 - pad x 1

omit [Fintype D] [Fintype E] in
lemma place_coeff (d : D) (e : E) (s : Masks m j) (u : Input j D E) (x : D × E → ℂ) :
    coeff (initial d e x) (place d e s u) = wave j x u := by
  unfold coeff wave
  rw [← Equiv.prod_comp (slots s),← prod_subset (subset_univ s.val)]
  · rw [← prod_coe_sort]
    apply prod_congr rfl
    intro i _
    simp [initial,place,pad]
  intro i _ hi
  simp [initial,place,pad,hi]

omit [Fintype D] [Fintype E] in
lemma valid_read (d : D) (e : E) (s : Masks m j) (t : Target m D E) (x : D × E → ℂ)
    (ht : mask t=s.val) (hc : coeff (initial d e x) t ≠ 0) :
    place d e s (read s t) = t := by
  funext i
  by_cases hi : i ∈ s.val
  · have hh := hi
    rw [← ht,mask,mem_filter] at hh
    simp [place,hi,read,← hh.2]
  · rw [← ht,mask,mem_filter] at hi
    have hn : (t i).2.2 = false := by simpa using hi
    have hb : t i = (d,e,false) := by
      by_contra he
      apply hc
      apply prod_eq_zero (mem_univ i)
      simp [initial,pad,hn,Pi.single_apply,he]
    have hni : i ∉ s.val := by rwa [← ht,mask,mem_filter]
    simp [place,hni,hb]

lemma embed_wave (d : D) (e : E) (s : Masks m j) (t : Target m D E) (x : D × E → ℂ) :
    (embed d e s *ᵥ wave j x) t =
      if mask t = s.val then coeff (initial d e x) t else 0 := by
  rw [mulVec,dotProduct,sum_eq_single (read s t)]
  · by_cases h : t = place d e s (read s t)
    · have ht : mask t = s.val := by conv_lhs => rw [h,mask_place]
      rw [ite_eq_left ht,embed,Matrix.of_apply,ite_eq_left h,one_mul]
      exact ((place_coeff d e s (read s t) x).symm.trans (congrArg _ h.symm))
    rw [embed,Matrix.of_apply,ite_eq_right h,zero_mul]
    split_ifs with ht
    · exact (by_contra fun hn => h (valid_read d e s t x ht hn).symm).symm
    rfl
  · intro u _ hu
    have hn : t ≠ place d e s u := fun h => hu (by rw [h,read_place])
    simp [embed,hn]
  simp

lemma W_wave (d : D) (e : E) (j : ℕ) (t : Target m D E) (x : D × E → ℂ) :
    (W m j d e *ᵥ wave j x) t =
      if count t = j then coeff (initial d e x) t else 0 := by
  rw [W,sum_mulVec,Finset.sum_apply]
  simp_rw [embed_wave]
  split_ifs with h
  · let s : Masks m j := ⟨mask t,mem_powersetCard.mpr ⟨subset_univ _,h⟩⟩
    rw [sum_eq_single s]
    · exact ite_eq_left rfl
    · intro u _ hu
      exact ite_eq_right (fun he => hu (Subtype.ext he.symm))
    simp
  · apply sum_eq_zero
    intro u _
    apply ite_eq_right
    intro he
    exact h ((congrArg Finset.card he).trans (mem_powersetCard.mp u.property).2)

theorem program (x : D × E → ℂ) (d : D) (e : E) {z : ℂ} (hz : IsPrimitiveRoot z (m+1))
    (s t : Target m D E) :
    let init : D × E × Bool → ℂ := Pi.single (d,e,false) 1
    let w := fun u : ℂ => coeff (m:=m) (init - pad x u)
    let wj := fun j => W m j d e *ᵥ wave j x
    (∑ k ∈ range (m+1), w (z^k) s * star (w (z^k) t)) =
      ((m+1:ℕ):ℂ) * ∑ j ∈ range (m+1), wj j s * star (wj j t) := by
  intro init w wj
  have hb : count s < m+1 :=
    Nat.lt_succ_of_le ((card_filter_le _ _).trans_eq (by simp))
  rw [show _ = _ from phase_twirl x d e hz s t,sum_eq_single_of_mem (count s) (mem_range.mpr hb)]
  · simp only [wj,W_wave,ite_true,initial]
    by_cases h : count s=count t <;> simp [h,eq_comm]
  intro b _ h
  simp [wj,W_wave,Ne.symm h]

end InfoTheory.PaperProofs.QuantumRelativeEntropyOptimalComplexity.Padding
end
