module
public import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Covariance

/-! # Cyclic block offsets and orthogonal masks

All columns of a fixed finite ensemble are enumerated. Signs from
different blocks are orthogonal until the block labels wrap around.
-/
@[expose] public section
noncomputable section
open Finset
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy.Signs
open Line
variable {m n H : ℕ} {a d : ℝ}

def block (m n b : ℕ) (o : Fin m) := (b/n+o.val)/m
def cell (hm : 0 < m) (n b : ℕ) (o : Fin m) := idx hm (b/n+o.val)


theorem avg_le {ι : Type} [Fintype ι] {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

theorem shifted (hm : 0 < m) (b h : ℕ) (z : ℝ) :
    avg (fun o : Fin m => if (idx hm (b+o.val)).val+h < m then z else 0) =
      ((m-h:ℕ)*z)/(m:ℝ) := by
  let f (o : Fin m) := idx hm (b+o.val)
  have hi : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hl|hl|hl
    · exact (idx_ne (i := b+i.val) (j := b+j.val) hm (by omega) (by omega) he).elim
    · exact Fin.ext hl
    · exact (idx_ne (i := b+j.val) (j := b+i.val) hm (by omega) (by omega) he.symm).elim
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  unfold avg
  change (∑ i, if (e i).val+h<m then z else 0) / (Fintype.card (Fin m):ℝ) = _
  rw [e.sum_comp (fun i => if i.val+h<m then z else 0),Fintype.card_fin,
    Fin.sum_univ_eq_sum_range (fun i => if i+h<m then z else 0)]
  have he : (range m).filter (fun j => j+h<m) = range (m-h) := by
    ext j;simp only [mem_filter,mem_range];omega
  rw [← sum_filter,he,sum_const,card_range,nsmul_eq_mul]

theorem block_cases (hm : 0 < m) (hH : 0 < H) (b c h : ℕ)
    (hc : c/n=b/n+h) (hh : h+m ≤ H*m) (o : Fin m) :
    (block m n b o = block m n c o ∧ (cell hm n c o).val=(cell hm n b o).val+h ∧
      (cell hm n b o).val+h < m) ∨
    (idx hH (block m n b o) ≠ idx hH (block m n c o) ∧ m ≤ (cell hm n b o).val+h) := by
  unfold block cell idx
  simp only [hc]
  have h1 := Nat.mod_add_div (b/n+o.val) m
  have h2 := Nat.mod_add_div (b/n+h+o.val) m
  have h3 := Nat.mod_lt (b/n+o.val) hm
  have h4 := Nat.mod_lt (b/n+h+o.val) hm
  have hl := Nat.div_le_div_right (show b/n+o.val ≤ b/n+h+o.val by omega) (c := m)
  rcases hl.eq_or_lt with he|he
  · rw [he] at h1
    left;omega
  · right
    have hx := Nat.mul_le_mul_left m (Nat.succ_le_of_lt he)
    rw [Nat.mul_succ] at hx
    have hu : (b/n+h+o.val)/m < (b/n+o.val)/m + H := by
      by_contra! hn
      have := Nat.mul_le_mul_left m hn
      rw [Nat.mul_add,Nat.mul_comm m H] at this
      omega
    exact ⟨idx_ne hH he hu,by omega⟩

structure Mask (H : ℕ) where
  pos : 0 < H
  f : Fin H → Fin H → ℝ
  signs : ∀ i j, Sign (f i j)
  ortho : ∀ i j, (∑ c, f i c * f j c) = if i = j then (H:ℝ) else 0

abbrev BlockCol (m n H : ℕ) := Fin m × Fin H × Fin m × Perms m n

def Design.col (v : Design m n a d) (hm : 0 < m) (U : Mask H)
    (b : ℕ) (c : BlockCol m n H) :=
  U.f (idx U.pos (block m n b c.1)) c.2.1 *
    v.v c.2.2.1 (cell hm n b c.1) (c.2.2.2 (cell hm n b c.1) (idx (by have := v.hn;omega) b))

theorem Design.decompose (v : Design m n a d) (hm : 0 < m) (U : Mask H)
    (hn : 0 < n) (b c : ℕ) :
    avg (fun p => v.col hm U b p * v.col hm U c p) =
      avg (fun o : Fin m => (if idx U.pos (block m n b o) = idx U.pos (block m n c o)
        then (1:ℝ) else 0) *
        avg (fun k => prodAvg (v.v k) (cell hm n b o) (cell hm n c o) (idx hn b) (idx hn c))) := by
  rw [avg_prod]
  congr 1
  funext o
  have he (i j : Fin H) : avg (fun k => U.f i k * U.f j k) = if i=j then (1:ℝ) else 0 := by
    rw [avg,U.ortho,Fintype.card_fin]
    have hp := U.pos
    split <;> simp [hp.ne']
  rw [← he,← avg_mul]
  unfold Design.col
  rw [avg_prod]
  congr 1
  funext l
  rw [← mul_avg,avg_prod]
  unfold prodAvg
  congr 1
  funext k
  rw [← mul_avg]
  congr 1
  funext p
  ring

theorem Design.blocks (v : Design m n a d) (hm : 0 < m) (hH : Had H)
    (ha : 0 < a) :
    ∃ P F, 0 < P ∧ Code P F ∧ ∀ b c : ℕ, b < c → ∀ h, c/n = b/n+h →
      h+m ≤ H*m →
      (4*n/a-4)*(F b c / P) ≤ (m-h:ℕ)*(2*max a (a*h)-d+a)/m := by
  obtain ⟨hH,U,hU,hU'⟩ := hH
  let M : Mask H := ⟨hH,U,hU,hU'⟩
  let p := v.col hm M
  let _ : NeZero m := ⟨hm.ne'⟩
  let _ : NeZero H := ⟨hH.ne'⟩
  refine ⟨Fintype.card (BlockCol m n H),Corr p,Fintype.card_pos,
    Code.pack _ (fun b c => (M.signs _ _).mul (v.good _ _ _)) rfl,?_⟩
  intro b c hbc h hc hh
  have hn := lt_trans Nat.one_pos v.hn
  change (4*n/a-4)*avg (fun i => v.col hm M b i * v.col hm M c i) ≤ _
  rw [v.decompose hm M hn,← mul_avg,← shifted hm (b/n)]
  apply avg_le
  intro o
  rcases block_cases hm M.pos b c h hc hh o with ⟨he,hs,ht⟩|⟨he,ht⟩
  · unfold cell at ht; rw [ite_eq_left (congrArg (idx M.pos) he),one_mul,ite_eq_left ht]
    have hd : cell hm n b o = cell hm n c o → idx hn b ≠ idx hn c := by
      intro eq
      rw [eq] at hs
      have h0 : h=0 := by omega
      have h1 := Nat.mod_add_div b n
      have h2 := Nat.mod_add_div c n
      rw [hc,h0,add_zero] at h2
      apply idx_ne hn hbc
      have := Nat.mod_lt c hn;omega
    have hlag : |lag a (cell hm n b o) (cell hm n c o)| = a*h := by
      rw [lag,hs,Nat.cast_add,abs_mul,abs_of_pos ha]
      simp
    have hv := v.bound _ _ _ _ hd
    rw [hlag] at hv; exact hv.le
  · unfold cell at ht; rw [ite_eq_right he,zero_mul,mul_zero,ite_eq_right (not_lt.mpr ht)]
def CellBound (n : ℕ) (a d : ℝ) :=
  ∃ R P F, 0 < R ∧ 0 < P ∧ Code P F ∧ ∀ b c : ℕ, b<c → ∀ h, c/n=b/n+h →
    (4*n/a-4)*(F b c/P) ≤ 2*a*(min h R)-d+5*a

theorem attenuate (ha : 0 < a) (hw : (m:ℝ)*a^2=1) (hd : d ≤ 4) {h : ℕ} (hh : h ≤ m) :
    (m-h:ℕ)*(2*max a (a*h)-d+a)/m ≤ 2*a*h-d+5*a := by
  have hm : (m:ℝ) ≠ 0 := by intro he;rw [he,zero_mul] at hw;norm_num at hw
  have he : (1:ℝ)/m = a^2 := by rw [div_eq_iff hm,mul_comm,hw]
  have hh' : ((m-h:ℕ):ℝ) = (m:ℝ)-h := Nat.cast_sub hh
  have hmax : max a (a*h) ≤ a*h+a := max_le
    (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right ha.le)
  have h1 : ((m-h:ℕ):ℝ)*(2*max a (a*h)-d+a)/m ≤
      ((m-h:ℕ):ℝ)*(2*(a*h+a)-d+a)/m := by
    gcongr
  apply h1.trans
  rw [hh',div_eq_mul_one_div,he]
  have h2 : (a*h)*(d-2*a*h) ≤ 2 := by
    nlinarith [sq_nonneg (a*h-1),mul_le_mul_of_nonneg_left hd (show 0 ≤ a*h by positivity)]
  linarith only [congrArg (fun x => x*(2*(a*h+a)-d+a)) hw,
    mul_le_mul_of_nonneg_left h2 ha.le,show 0 ≤ a^3*h by positivity]

theorem Design.cell_bound (v : Design m n a d) (hm : 0 < m) (hH : Had H) (ha : 0 < a)
    (ha' : a ≤ 1/10) (hw : (m:ℝ)*a^2=1) (hd : d ≤ 4) (hH' : 2 ≤ H)
    (hbig : 4*n/a ≤ 2*a*((H-1)*m:ℕ)) : CellBound n a d := by
  obtain ⟨P,F,hP,hf,h⟩ := v.blocks hm hH ha
  have hR : m ≤ (H-1)*m := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨(H-1)*m,P,F,hm.trans_le hR,hP,hf,?_⟩
  intro b c hbc k hk
  by_cases hu : k ≤ (H-1)*m
  · rw [min_eq_left hu]
    have he := h b c hbc k hk (by rw [Nat.sub_mul,one_mul] at hu;have := Nat.le_mul_of_pos_left m (show 0 < H by omega);omega)
    apply he.trans
    by_cases hl : k ≤ m
    · exact attenuate ha hw hd hl
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_mul,zero_div]
    have h1 : (m:ℝ) ≤ k := by exact_mod_cast (show m ≤ k by omega)
    have h2 : 10 ≤ m*a := by apply le_of_mul_le_mul_right _ ha;nlinarith
    nlinarith
  · rw [min_eq_right (by omega)]
    have h1 : (1:ℝ) < n := by exact_mod_cast v.hn
    have hx : 0 ≤ 4*n/a-4 := by rw [sub_nonneg,le_div_iff₀ ha];linarith
    have hp : (0:ℝ) < P := by exact_mod_cast hP
    have h2 := mul_le_of_le_one_right hx ((div_le_one hp).mpr (hf.le b c))
    linarith
