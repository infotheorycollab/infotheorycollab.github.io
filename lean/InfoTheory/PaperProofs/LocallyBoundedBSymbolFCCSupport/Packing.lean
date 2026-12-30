module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Palette
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Boundary

/-! Volume bounds and the double-logarithmic upper bound. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Volume

variable {k r t b m l : ℕ} {A Y : Type}

variable {n s ρ : ℕ}

def smear (ρ : ℕ) (a : Fin n) := univ.filter fun i : Fin n => offset n i a < ρ

theorem smear_count (h : ρ < n) (a : Fin n) : (smear ρ a).card ≤ ρ := by
  refine le_trans ?_ (offset_card a.isLt h.le).le
  refine card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn
  intro i hi
  exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(mem_filter.mp hi).2⟩

def envelope (ρ : ℕ) (w : Fin s → Fin n) := univ.biUnion fun j => smear ρ (w j)

theorem envelope_count (h : ρ < n) (w : Fin s → Fin n) :
    (envelope ρ w).card ≤ s*ρ := by
  refine card_biUnion_le.trans ((sum_le_sum (fun i _ => smear_count h (w i))).trans ?_)
  simp

theorem contained (hb : 1 ≤ b) (hr : ρ < n) (u v : Fin n → A)
    (hd : dist b u v ≤ ρ) :
    ∃ w : Fin (ρ/b) → Fin n, ∀ i, u i ≠ v i → i ∈ envelope ρ w := by
  let D := supp n (neqAt u v)
  let S := cuts n b D
  have hD : D ⊆ range n := filter_subset _ _
  have hS : S ⊆ D := filter_subset _ _
  have he (i : Fin n) (hi : u i ≠ v i) : i.val ∈ D :=
    mem_filter.mpr ⟨mem_range.mpr i.isLt,i.isLt,hi⟩
  by_cases hn : D.Nonempty
  case neg => exact ⟨fun _ => ⟨ρ,hr⟩,fun i hi => (hn ⟨_,he i hi⟩).elim⟩
  obtain ⟨h1,h2,_,h4,h5,h6⟩ := burst_decomposition n b ρ (neqAt u v) hb hn hr hd
  change 1 ≤ S.card at h1
  have h7 (j : ↥S) : ∃ a : Fin n, step n a j = gap n D j := by
    obtain ⟨a,ha,ea,_⟩ := (h5 j j.property).2.2.1
    exact ⟨⟨a,mem_range.mp (hD ha)⟩,ea⟩
  choose a ha using h7
  obtain ⟨w,hw⟩ := cover_request (univ.image a) (image_nonempty.mpr
    (by obtain ⟨j,hj⟩ := card_pos.mp h1; exact ⟨⟨j,hj⟩,mem_univ _⟩))
    (card_image_le.trans (by simpa using h2))
  refine ⟨w,?_⟩
  intro i hi
  obtain ⟨j,hj,hij⟩ := mem_biUnion.mp (h4 (he i hi))
  let z : ↥S := ⟨j,hj⟩
  obtain ⟨p,hp,ep⟩ := mem_image.mp (show a z ∈ univ.image w by rw [hw]; exact mem_image_of_mem _ (mem_univ _))
  refine mem_biUnion.mpr ⟨p,hp,?_⟩
  rw [ep]
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have h9 := Nat.mul_le_mul h1 hb
  change S.card*b + ∑ j ∈ S, ((piece n D S j).card-1) = dist b u v at h6
  have h10 : (piece n D S j).card-1 ≤ ∑ x ∈ S, ((piece n D S x).card-1) :=
    single_le_sum (f := fun x => (piece n D S x).card-1) (fun _ _ => Nat.zero_le _) hj
  rw [piece_card hD hS hj] at h10
  obtain ⟨h11,h12⟩ : gap n D j ≤ step n i j ∧ step n i j ≤ gap n S j := by
    exact mem_Icc.mp (mem_filter.mp hij).2
  have h13 : step n (a z) j = gap n D j := ha z
  have h14 := mem_range.mp (hD (hS hj))
  unfold step at h11 h12 h13
  unfold offset
  split_ifs at h11 h12 h13 ⊢ <;> omega

variable [Fintype A] [Nontrivial A]

def slab (u : Fin n → A) (T : Finset (Fin n)) :=
  univ.filter fun v : Fin n → A => ∀ i, u i ≠ v i → i ∈ T

omit [Nontrivial A] in
theorem slab_count (u : Fin n → A) (T : Finset (Fin n)) :
    (slab u T).card ≤ Fintype.card A^T.card := by
  let g (v : ↥(slab u T)) (i : ↥T) := v.val i.val
  have h : Function.Injective g := by
    intro x y e
    apply Subtype.ext; funext i
    by_cases hi : i ∈ T
    · exact congrFun e ⟨i,hi⟩
    · have hx := (mem_filter.mp x.property).2 i
      have hy := (mem_filter.mp y.property).2 i
      exact (not_not.mp (mt hx hi)).symm.trans (not_not.mp (mt hy hi))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ h

theorem volume (hb : 1 ≤ b) (hr : ρ < n) (u : Fin n → A) :
    (ball u b ρ).card ≤ n^(ρ/b) * Fintype.card A^(ρ/b*ρ) := by
  let B (w : Fin (ρ/b) → Fin n) := slab u (envelope ρ w)
  have h : ball u b ρ ⊆ univ.biUnion B := by
    intro v hv
    obtain ⟨w,hw⟩ := contained hb hr u v (mem_filter.mp hv).2
    exact mem_biUnion.mpr ⟨w,mem_univ _,mem_filter.mpr ⟨mem_univ _,hw⟩⟩
  have he (w : Fin (ρ/b) → Fin n) : (B w).card ≤ Fintype.card A^(ρ/b*ρ) :=
    (slab_count u _).trans (Nat.pow_le_pow_right Fintype.card_pos (envelope_count hr w))
  refine (card_le_card h).trans (card_biUnion_le.trans ((sum_le_sum (fun i _ => he i)).trans ?_))
  simp

end Volume

section Gilbert

variable {k r t b m l : ℕ} {A Y : Type}

variable {n ρ : ℕ} [Fintype A] [Nontrivial A]

theorem gilbert (A : Type) [Fintype A] [Nontrivial A] (hb : 1 ≤ b) (hr : ρ < n)
    (h : m * (n^(ρ/b) * Fintype.card A^(ρ/b*ρ)) ≤ Fintype.card A^n) :
    ∃ c : Fin m → Fin n → A, ∀ x y, x ≠ y → ρ < dist b (c x) (c y) := by
  let good (C : Finset (Fin n → A)) :=
    ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ρ < dist b x y
  let T := univ.filter good
  obtain ⟨C,hC,hmax⟩ := exists_max_image T Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [good]⟩⟩
  have he := (mem_filter.mp hC).2
  have hall : univ ⊆ C.biUnion (fun x => ball x b ρ) := by
    intro z _
    by_contra hn
    have hf (x) (hx : x ∈ C) : ρ < dist b x z := by
      by_contra! h
      exact hn (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    have hz : z ∉ C := fun h => (hf z h).not_ge (by simp [refl_dist])
    have hg : good (insert z C) := by
      intro x hx y hy hxy
      rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy
      · exact (hxy rfl).elim
      · rw [dist_symm]; exact hf _ hy
      · exact hf _ hx'
      · exact he x hx' y hy hxy
    have hm := hmax _ (mem_filter.mpr ⟨mem_univ _,hg⟩)
    rw [card_insert_of_notMem hz] at hm
    omega
  have hc := (card_le_card hall).trans (card_biUnion_le.trans
    (sum_le_sum (fun x _ => volume hb hr x)))
  rw [card_univ,Fintype.card_fun,Fintype.card_fin,sum_const,smul_eq_mul] at hc
  have hn : 0 < n := by omega
  have hm := Nat.le_of_mul_le_mul_right (h.trans hc) (by have := Fintype.card_pos (α := A); positivity)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card ↥C by simpa)
  exact ⟨fun x => (e x).val,fun x y hxy =>
    he _ (e x).property _ (e y).property (fun h => hxy (e.injective (Subtype.ext h)))⟩

theorem gilbert_upper (hb : 1 ≤ b) (hk : b ≤ k) (ht : b ≤ 2*t) (hr : 2*t ≤ r)
    (h : X A k b t l * (r^((2*t-1)/b) * Fintype.card A^((2*t-1)/b*(2*t-1))) ≤
      Fintype.card A^r) : R A k b t l ≤ r := by
  refine R_le fun _ f hf => (color_bound hb hk t).trans (Nat.sInf_le ?_)
  change separated A (chi f b t) b (2*t) r
  obtain ⟨c,hc⟩ := gilbert A hb (by omega : 2*t-1 < r)
    ((Nat.mul_le_mul_right _ (chi_le_X hf)).trans h)
  exact ⟨ht.trans hr,c,fun x y hxy => by have := hc x y hxy; omega⟩

end Gilbert

section Budget

variable {k r t b m l : ℕ} {A Y : Type}

open Real Filter
variable {q s : ℕ}

theorem logq_control (hq : 2 ≤ q) {x : ℝ} (hx : 0 < x) :
    logb q x ≤ 2*x := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have h1 := log_le_log (by norm_num) hq'
  rw [logb,div_le_iff₀ (log_pos (by linarith))]
  nlinarith [log_le_sub_one_of_pos hx]

/-- Inversion of a polynomial volume loss with the leading and next logarithms explicit. -/
theorem budget {C : ℝ} {x : ℕ → ℝ} (hc : 0 < C) (hx : Tendsto x atTop atTop)
    (hq : 2 ≤ q) (s m : ℕ) :
    ∃ D : ℝ, ∀ᶠ k in atTop, ∃ r : ℕ, m ≤ r ∧
      C*x k*(r:ℝ)^s ≤ (q:ℝ)^r ∧
      (r:ℝ) ≤ logb q (x k) + s * logb q (logb q (x k)) + D := by
  let B := 3+2*(s:ℝ)
  have hb : 0 < B := by unfold B; positivity
  let E := max 0 (logb q (C*B^s))
  have he : 0 ≤ E := le_max_left _ _
  have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
  have H := (tendsto_logb_atTop hq').comp hx
  refine ⟨E+1,?_⟩
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    H.eventually (eventually_ge_atTop (E+1+(m:ℝ)))] with k hk h
  let y := logb q (x k)
  change E+1+(m:ℝ) ≤ y at h
  have hy : 1 ≤ y := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hy' : 0 < y := by linarith
  have hl := logb_nonneg hq' hy
  let z := y + s * logb q y + E
  have hz : 0 ≤ z := by unfold z; positivity
  let n := ⌈z⌉₊
  have hn : z ≤ (n:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) < z+1 := Nat.ceil_lt_add_one hz
  have hs := mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hl
  have hm : (m:ℝ) ≤ n := by unfold z at hn; linarith
  have hu : (n:ℝ) ≤ B*y := by
    unfold z at hn'
    unfold B
    linarith [mul_le_mul_of_nonneg_left (logq_control hq hy') (Nat.cast_nonneg (α := ℝ) s),
      Nat.cast_nonneg (α := ℝ) m]
  refine ⟨n,by exact_mod_cast hm,?_,by change (n:ℝ) ≤ y + s * logb q y + (E+1); unfold z at hn'; linarith⟩
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hu s)
    (mul_pos hc hk).le).trans ?_
  rw [mul_pow,show C * x k * (B^s*y^s) = C*B^s*x k*y^s by ring,
    ← logb_le_logb hq' (by positivity) (by positivity),
    logb_mul (by positivity) (by positivity),logb_mul (by positivity) hk.ne',
    logb_pow,logb_pow,logb_self_eq_one hq']
  have he' : logb q (C*B^s) ≤ E := le_max_right _ _
  unfold z y at hn
  unfold y
  linarith

end Budget

section DoubleLog

variable {k r t b m l : ℕ} {A Y : Type}

open Real Filter
variable [Fintype A] [Nontrivial A]

theorem chi_linear (hl : 3 ≤ l) (b t : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, (X A k b t l:ℝ) ≤ C * L2 k := by
  let a := (2:ℝ)^(l-1)*(l-1:ℕ)
  have ha : 0 ≤ a := by unfold a; positivity
  let q := Fintype.card A
  have hq : 2 ≤ q := Fintype.one_lt_card
  refine ⟨2*a+1,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*q)] with k hk
  have hk' : 1 ≤ k := by omega
  have hd := digit_pos hq hk'
  have h1 : 2*digits q k ≤ k^2 := by
    refine (Nat.mul_le_mul_left _ (digits_le hq k)).trans ?_
    rw [sq,← mul_assoc,Nat.mul_comm 2,mul_assoc]
    exact Nat.mul_le_mul_left _ hk
  have h2 := log_le_log (by positivity)
    (show (2:ℝ)*digits q k ≤ (k:ℝ)^2 by exact_mod_cast h1)
  rw [log_pow] at h2
  have h3 : 1 ≤ L2 k := by
    have hk2 : (2:ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by norm_num) hk2
    rwa [logb_self_eq_one (by norm_num)] at this
  have h4 : log k ≤ L2 k := by
    rw [L2,logb,le_div_iff₀ (log_pos (by norm_num))]
    have h : 0 ≤ log k := log_nonneg (by exact_mod_cast hk')
    nlinarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h5 : 0 ≤ log (2*digits q k) := log_nonneg (by
    have : 1 ≤ (digits q k:ℝ) := by exact_mod_cast hd
    linarith)
  have h6 : (sampleSize (l-1) (digits q k):ℝ) < a * log (2*digits q k)+1 :=
    Nat.ceil_lt_add_one (mul_nonneg ha h5)
  have h7 : (X A k b t l:ℝ) ≤ sampleSize (l-1) (digits q k) := by
    exact_mod_cast all_X_upper (A := A) hk' hl b t
  norm_num at h2
  linarith [mul_le_mul_of_nonneg_left h2 ha,mul_le_mul_of_nonneg_left h4 ha]

theorem double_log (hb : 1 ≤ b) (ht : b ≤ 2*t) (hl : 3 ≤ l) :
    let q := Fintype.card A
    let s := (2*t-1)/b
    ∃ D : ℝ, ∀ᶠ k : ℕ in atTop, (R A k b t l:ℝ) ≤
      logb q (L2 k) + s * logb q (logb q (L2 k)) + D := by
  intro q s
  obtain ⟨C,hc,h⟩ := chi_linear (A := A) hl b t
  have hx : Tendsto (fun k : ℕ => L2 k) atTop atTop :=
    (tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have hq : 2 ≤ q := Fintype.one_lt_card
  obtain ⟨D,hD⟩ := budget (mul_pos hc (by positivity : 0 < (q:ℝ)^(s*(2*t-1)))) hx hq s (2*t)
  refine ⟨D,?_⟩
  filter_upwards [hD,h,eventually_ge_atTop b] with k H h1 hk
  obtain ⟨r,hr,h2,h3⟩ := H
  refine le_trans ?_ h3
  have h4 : (X A k b t l:ℝ) * ((r:ℝ)^s * (q:ℝ)^(s*(2*t-1))) ≤ (q:ℝ)^r := by
    refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
    convert h2 using 1
    ring
  have h5 : X A k b t l * (r^s * q^(s*(2*t-1))) ≤ q^r := by exact_mod_cast h4
  exact_mod_cast gilbert_upper hb hk ht hr h5

end DoubleLog

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
