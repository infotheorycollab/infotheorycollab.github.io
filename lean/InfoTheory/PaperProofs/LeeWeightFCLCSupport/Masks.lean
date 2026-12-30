module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Concentration
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Regular
public import Mathlib.NumberTheory.PrimesCongruentOne

/-! Alternating character tensors, assembly and integer block sizes. -/
@[expose] public section
noncomputable section

/-! ## Masks -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Real
variable {q t m K B H n : ℕ} [NeZero q] {e : ℝ}

def Order (q K : ℕ) : Prop :=
  ∃ F : Type, ∃ _ : Field F, ∃ _ : Fintype F, Fintype.card F = K ∧ q ∣ K-1

theorem Order.pulse (hq : 2 ≤ q) (h : Order q B) :
    ∃ v : Fin B → Word q (q*B), ∀ i j, i ≠ j →
      (∑ k, rho (v i k) (v j k)) = -(q:ℝ) := by
  obtain ⟨F,hF,hc,hB,hd⟩ := h
  have hf : q ∣ Fintype.card F-1 := hB.symm ▸ hd
  obtain ⟨χ,hs⟩ := character_exists hf
  let z := (Fintype.equivFinOfCardEq hB).symm
  let w := (Fintype.equivFinOfCardEq (α := F × ZMod q)
    (show Fintype.card (F × ZMod q)=q*B by simp [hB,mul_comm])).symm
  refine ⟨fun i k => array χ (z i) (w k),fun i j hij => ?_⟩
  dsimp only
  rw [Equiv.sum_comp w (fun k => rho (array χ (z i) k) (array χ (z j) k))]
  have hx := char_dist hs (z.injective.ne hij)
  rw [leeDist,Nat.cast_sum] at hx
  have hp := delta_pos hq
  simp only [rho,sum_sub_distrib,sum_const,card_univ,Fintype.card_prod,ZMod.card,
    nsmul_eq_mul,Nat.cast_mul,← sum_div,hx,mul_div_cancel_right₀ _ hp.ne']
  ring

theorem Order.ortho (hq : 2 ≤ q) (h : Order q K) :
    ∃ v : Fin K → Word q (q*(K+1)), ∀ i j, i ≠ j → ∀ σ : ZMod q,
      (∑ k, rho (σ+v i k) (v j k)) = 0 := by
  obtain ⟨F,hF,hc,hK,hd⟩ := h
  have hf : q ∣ Fintype.card F-1 := hK.symm ▸ hd
  obtain ⟨χ,hs⟩ := character_exists hf
  let z := (Fintype.equivFinOfCardEq hK).symm
  let I := (F × ZMod q) ⊕ ZMod q
  let w := (Fintype.equivFinOfCardEq (α := I)
    (show Fintype.card I = q*(K+1) by simp [I,hK,mul_add,mul_comm])).symm
  refine ⟨fun i k => padded χ (z i) (w k),fun i j hij σ => ?_⟩
  dsimp only
  rw [Equiv.sum_comp w (fun k => rho (σ+padded χ (z i) k) (padded χ (z j) k))]
  have hx := char_uniform hs (z.injective.ne hij) (fun x => rho (σ+x) 0)
  have hy : (∑ x, rho (σ+x) 0) = 0 := by
    rw [← avg_mul_card,avg_rho hq,zero_mul]
  rw [hy,mul_zero] at hx
  simpa only [rho,sub_zero,add_sub_assoc] using hx

abbrev Noise (q m n H : ℕ) := (Fin m × Fin n) → Fin H → ZMod q
def atMask (v : Fin K → Word q n) (U : Noise q m n H)
    (g : Fin H) (i : Fin K) (l : Fin m × Fin n) := v i l.2 + U l g

def deviation (q K H m n : ℕ) (e : ℝ) :=
  4*((m:ℝ)*n)*log (((H:ℝ)*K)^2*q+1) ≤ e^2

theorem noise (hq : 2 ≤ q) (he : 0 ≤ e) (hc : deviation q K H m n e)
    (v : Fin K → Word q n) :
    ∃ U : Noise q m n H, ∀ g g' : Fin H, g ≠ g' → ∀ i j : Fin K, ∀ σ : ZMod q,
    ∑ l, rho (σ+atMask v U g i l) (atMask v U g' j l) ≤ e := by
  let I := (Fin H × Fin K) × (Fin H × Fin K) × ZMod q
  let f (x : I) (l : Fin m × Fin n) (p : Fin H → ZMod q) :=
    rho (x.2.2 + v x.1.2 l.2 + p x.1.1) (v x.2.1.2 l.2+p x.2.1.1)
  have hc' : 4*(Fintype.card (Fin m × Fin n):ℝ)*log (Fintype.card I+1) ≤ e^2 := by
    simpa only [I,Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.cast_mul,deviation,
      sq,mul_assoc] using hc
  obtain ⟨U,hU⟩ := select f (fun _ _ _ => rho_abs hq _ _) he hc'
  refine ⟨U,fun g g' hg i j σ => ?_⟩
  simpa only [f,atMask,← add_assoc,independent_rho hq hg,sum_const_zero,zero_add]
    using hU ((g,i),(g',j),σ)

def phase (e : ℕ) (u : ZMod q) := if e%2=0 then 0 else u

theorem alternate (hq : 2 ≤ q) (a b : ZMod q) (i j : ℕ) (h : i%2 ≠ j%2) :
    ∑ u, rho (a+phase i u) (b+phase j u) = 0 := by
  have hx (a b : ZMod q) : (∑ u, rho (a+u) b) = 0 := by
    rw [← avg_mul_card,avg_rho hq,zero_mul]
  by_cases hi : i%2=0
  · simp only [phase,hi,ite_true,ite_eq_right (show j%2 ≠ 0 by omega),add_zero]
    simp_rw [rho_symm a]
    exact hx _ _
  · simp only [phase,ite_eq_right hi,show j%2=0 by omega,ite_true,add_zero]
    exact hx _ _

abbrev Slots (q m n : ℕ) := ZMod q × (Fin m × Fin n)

def mask (hK : 0 < K) (hH : 0 < H) (v : Fin K → Word q n) (U : Noise q m n H)
    (b : ℕ) (z : Slots q m n) :=
  atMask v U (idx hH (b/K)) (idx hK b) z.2 + phase (b/K) z.1

theorem masking (hq : 2 ≤ q) (hK : 0 < K) (hH : 2*t < H) (he : 0 ≤ e)
    (ho : Order q K) (hc : deviation q K H m (q*(K+1)) e) :
    ∃ M : ℕ → Slots q m (q*(K+1)) → ZMod q, ∀ b c, b<c → c-b ≤ 2*t → ∀ σ,
      (∑ z, rho (σ+M b z) (M c z)) ≤ if c-b ≤ K then 0 else q*e := by
  obtain ⟨v,hv⟩ := ho.ortho hq
  obtain ⟨U,hU⟩ := noise hq he hc v
  have hp : 0 < H := by omega
  refine ⟨mask hK hp v U,fun b c hbc ht σ => ?_⟩
  rw [Fintype.sum_prod_type]
  simp only [mask,← add_assoc]
  have hn : 0 ≤ (if c-b ≤ K then 0 else (q:ℝ)*e) := by split <;> positivity
  by_cases h : b/K=c/K
  · have hg : idx hK b ≠ idx hK c := by
      have := Nat.mod_add_div b K
      have hy := Nat.mod_add_div c K
      rw [← h] at hy
      apply idx_ne hK hbc
      have := Nat.mod_lt c hK;omega
    simp only [h,rho_shift,Fintype.sum_prod_type,atMask,← add_assoc,hv _ _ hg,
      sum_const_zero]
    exact hn
  by_cases hy : b/K%2 = c/K%2
  · have hx : b/K < c/K := lt_of_le_of_ne (Nat.div_le_div_right hbc.le) h
    have hg := idx_ne hp hx (by have := bin_gap hK hbc;omega)
    have hl : K < c-b := by
      have hm := Nat.mul_le_mul_left K (show b/K+2 ≤ c/K by omega)
      rw [Nat.mul_add] at hm
      have := Nat.mod_add_div b K
      have := Nat.mod_add_div c K
      have := Nat.mod_lt b hK
      omega
    rw [ite_eq_right hl.not_ge]
    simp only [phase,hy,rho_shift]
    exact (sum_le_sum (s := univ) (fun _ : ZMod q => fun _ => hU _ _ hg
      (idx hK b) (idx hK c) σ)).trans (by simp)
  rw [sum_comm]
  simp only [alternate hq _ _ _ _ hy,sum_const_zero]
  exact hn

end InfoTheory.PaperProofs.LeeWeightFCLC.Ach

/-! ## Main Block -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Real
variable {q Q t m K B H n r : ℕ} [NeZero q] [NeZero Q] {D : ℝ}

def unitSize (q B K : ℕ) := q^3*B*(K+1)
def mainCap (B K : ℕ) (cost : ℝ) (i j : ℕ) :=
  if i/B=j/B then -cost/B else if j/B-i/B ≤ K then (0:ℝ) else K*B/2

theorem tensor (hq : 2 ≤ q) (hK : 0 < K) (hB : 0 < B) (hH : 2*t < H)
    (ho : Order q K) (hb : Order q B) (hD : 0 < D) {e : ℝ} (he : 0 ≤ e)
    (hc : deviation q K H m (q*(K+1)) e)
    (hl : D*q^2*e ≤ K/2) (hr : r=m*unitSize q B K) :
    Piece q t r D (mainCap B K (D*r)) := by
  obtain ⟨M,hM⟩ := masking hq hK hH he ho hc
  obtain ⟨A,hA⟩ := hb.pulse hq
  let I := Fin (q*B) × Slots q m (q*(K+1))
  have hs : Fintype.card (Slots q m (q*(K+1))) = q*m*(q*(K+1)) := by
    simp [Slots,mul_assoc]
  have hc' : Fintype.card I = r := by
    rw [hr,unitSize]
    unfold I
    rw [Fintype.card_prod,hs,Fintype.card_fin]
    ring
  refine Piece.pack hc' (fun i z => A (idx hB i) z.1 + M (i/B) z.2) ?_
  intro i j hij ht
  dsimp only [mainCap]
  split
  · rename_i h
    have hx : idx hB i ≠ idx hB j := by
      have := Nat.mod_add_div i B
      have hy := Nat.mod_add_div j B
      rw [← h] at hy
      apply idx_ne hB hij
      have := Nat.mod_lt j hB;omega
    rw [Fintype.sum_prod_type]
    simp only [h,rho_shift,sum_const,card_univ,hs,nsmul_eq_mul,← mul_sum,hA _ _ hx]
    rw [hr,unitSize]
    push_cast
    have hp : (0:ℝ) < B := by exact_mod_cast hB
    field_simp
    exact le_of_eq (by ring)
  rename_i h
  have h₁ := lt_of_le_of_ne (Nat.div_le_div_right hij.le) h
  have h₂ := (bin_gap hB hij).trans ht
  have hx (k : Fin (q*B)) :
      ∑ z, rho (A (idx hB i) k + M (i/B) z) (A (idx hB j) k + M (j/B) z) ≤
      if j/B-i/B ≤ K then (0:ℝ) else q*e := by
    have he (x y u v : ZMod q) : rho (x+u) (y+v) = rho (x-y+u) v := by
      unfold rho
      rw [show x+u-(y+v) = x-y+u-v by abel]
    simp_rw [he]
    exact hM _ _ h₁ h₂ _
  rw [Fintype.sum_prod_type]
  apply le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun k _ => hx k)) hD.le)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
  split
  · simp
  · linarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg B)]

theorem main_piece (hq : 2 ≤ q) (hK : 0 < K) (hB : 0 < B) (hH : 2*t < H)
    (ho : Order q K) (hb : Order q B) (hD : 0 < D)
    (hc : 32*t*D*q^2*log (((H:ℝ)*K)^2*q+1) ≤ (K:ℝ)^2*B)
    (hr : r=m*unitSize q B K) (hu : D*r ≤ 2*t) :
    Piece q t r D (mainCap B K (D*r)) := by
  let e := (K:ℝ)/(2*D*q^2)
  apply tensor hq hK hB hH ho hb hD (by unfold e;positivity : 0 ≤ e) _ _ hr
  · unfold deviation e
    have hB' : (0:ℝ) < B := by exact_mod_cast hB
    have hl : 0 ≤ log (((H:ℝ)*K)^2*q+1) := log_nonneg (by
      exact le_add_of_nonneg_left (by positivity))
    rw [div_pow,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hB'
    apply le_trans _ hc
    rw [hr,unitSize] at hu
    push_cast at *
    linarith only [mul_le_mul_of_nonneg_right hu
      (show 0 ≤ D*q^2*log (((H:ℝ)*K)^2*q+1) by positivity)]
  · unfold e
    field_simp
    exact le_rfl

def Embed (q Q : ℕ) :=
  ∃ f : ZMod q → ZMod Q, ∀ x y, delta Q*rho x y = delta Q-lee (f x-f y)

omit [NeZero q] in
theorem embed_self (hq : 2 ≤ q) : Embed q q :=
  ⟨id,fun i j => by rw [rho,mul_sub,mul_one,mul_div_cancel₀ _ (delta_pos hq).ne'];rfl⟩

omit [NeZero Q] in
theorem embed_even (hQ : 2 ≤ Q) (he : 2 ∣ Q) : Embed 2 Q := by
  let : NeZero Q := ⟨by omega⟩
  let f (x : ZMod 2) : ZMod Q := ↑(x.val*half Q)
  refine ⟨f,fun x y => ?_⟩
  have hx (x : ZMod 2) : x.val*half Q ≤ half Q := by
    simpa using Nat.mul_le_mul_right (half Q) (show x.val ≤ 1 by have := x.val_lt;omega)
  have hv : lee (f x-f y) = lee (x-y)*half Q := by
    rw [lee_nat (hx x) (hx y),binary_lee,gap,← Nat.sub_mul,← Nat.sub_mul,← Nat.add_mul]
    congr 1
    have := x.val_lt
    have := y.val_lt
    rw [sub_value]
    split <;> omega
  rw [rho,delta_even hQ he,hv,Nat.cast_mul]
  norm_num [delta,half];ring

omit [NeZero q] in
theorem finish {G : ℕ → ℕ → ℝ} (hp : Piece q t r (delta Q) G) (he : Embed q Q)
    (h : ∀ i j : ℕ, i < j → j-i ≤ 2*t → G i j ≤ (j:ℝ)-i + delta Q*r - (2*t+1)) :
    red .wt Q 1 t ≤ r := by
  obtain ⟨p,hp⟩ := hp
  obtain ⟨f,hf⟩ := he
  refine red_le ⟨fun i k => f (p i k),trivial,Chain.of_lt ?_⟩
  intro i j hij _
  by_cases ht : j-i ≤ 2*t
  · have hx := (hp i j hij ht).trans (h _ _ hij ht)
    simp only [mul_sum,hf,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hx
    apply Nat.cast_le (α := ℝ) |>.mp
    simp only [leeDist,Nat.cast_add,Nat.cast_sub hij.le,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      Nat.cast_sum]
    linarith
  omega

end InfoTheory.PaperProofs.LeeWeightFCLC.Ach

/-! ## Assembly -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Real
variable {q Q t m n K B H r u v l i j : ℕ} [NeZero q] [NeZero Q] {a s d D : ℝ}

theorem lag_bound (hB : 0 < B) (hn : 0 < n) (hij : i < j)
    (hb : n*(B:ℝ) ≤ a*s) (he : (a*s-n*B)*m ≤ a*s) :
    a*s*(min (j/B/n-i/B/n) m) ≤ (j:ℝ)-i + 2*a*s := by
  let z := min (j/B/n-i/B/n) m
  have hl : z*(n*B) ≤ (j-i)+n*B := by
    have hx := Nat.mod_add_div i (n*B)
    have hy := Nat.mod_add_div j (n*B)
    have hu := Nat.mod_lt i (Nat.mul_pos hn hB)
    have h : i/(n*B)+z ≤ j/(n*B) := by
      unfold z
      rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm B]
      have := Nat.div_le_div_right (c := n*B) hij.le
      omega
    have ht := Nat.mul_le_mul_left (n*B) h
    rw [Nat.mul_add,Nat.mul_comm (n*B) z] at ht;omega
  have hl' : (z:ℝ)*(n*(B:ℝ)) ≤ (↑(j-i:ℕ):ℝ)+n*B := by exact_mod_cast hl
  rw [Nat.cast_sub hij.le] at hl'
  have hz : (z:ℝ) ≤ m := Nat.cast_le.mpr (min_le_right _ _)
  change a*s*z ≤ _
  linarith [mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hb)]

theorem far (hB : 0 < B) (hf : K < j/B-i/B) :
    (K:ℝ)*B ≤ (j:ℝ)-i := by
  rw [le_sub_iff_add_le]
  have hx := Nat.mod_add_div i B
  have hy := Nat.mod_add_div j B
  have hu := Nat.mod_lt i hB
  have h := Nat.mul_le_mul_left B (show i/B+K+1 ≤ j/B by omega)
  rw [Nat.mul_add,Nat.mul_add,mul_one,Nat.mul_comm B K] at h
  exact_mod_cast (show K*B+i ≤ j by omega)

theorem budget (hB : 0 < B) (hn : 0 < n) (hij : i < j)
    (ha : 1 ≤ a*s) (hs : 0 < s) (hd : d ≤ 4)
    (hb : n*(B:ℝ) ≤ a*s) (he : (a*s-n*B)*m ≤ a*s)
    (hf : 2*a*s*m ≤ K*B) (hu : D*u ≤ D*r/B-2*s)
    (hr : 2*t-(d-16*a)*s/2 ≤ D*(r+u+v:ℕ)) :
    mainCap B K (D*r) i j + (blockCap m n B a d s (D*u) i j + a*s) + a*s ≤
      (j:ℝ)-i + D*(r+u+v:ℕ) - (2*t+1) := by
  have hp : (i:ℝ) ≤ j := Nat.cast_le.mpr hij.le
  unfold blockCap mainCap
  split
  · rw [neg_div];linarith [mul_le_mul_of_nonneg_right hd hs.le]
  split
  · linarith [lag_bound hB hn hij hb he]
  rename_i h
  have hh := far hB (lt_of_not_ge h)
  have hx : ((min (j/B/n-i/B/n) m:ℕ):ℝ) ≤ m := Nat.cast_le.mpr (min_le_right _ _)
  linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ a*s by linarith)]

def scale (D s : ℝ) (u n : ℕ) := 2*D*u/(s*n)

theorem assemble (hq : 2 ≤ q) (hQ : 2 ≤ Q) (hE : Embed q Q) (hD : D = delta Q)
    (hm : 0 < m) (hK : 0 < K) (hB : 0 < B) (hH : 2*t < H)
    (hH' : 2*t+m ≤ H*m) (ho : Order q K) (hb : Order q B)
    (hc : 32*t*D*q^2*log (((H:ℝ)*K)^2*q+1) ≤ (K:ℝ)^2*B)
    (hr : r=l*unitSize q B K) (hu : D*r ≤ 2*t)
    (ha : 0 < a) (ha' : a ≤ 1/10) (hs : 0 < s) (has : 1 ≤ a*s)
    (hw : (m:ℝ)*a^2=1) (hd : d ≤ 4)
    (design : Nonempty (Design q m n a d (scale D s u n)))
    (hc₂ : Concentrates (B*(n*(m*H))) u D (a*s))
    (hc₃ : Concentrates (2*t+1) v D (a*s))
    (hb₁ : n*(B:ℝ) ≤ a*s) (he : (a*s-n*B)*m ≤ a*s)
    (hf : 2*a*s*m ≤ K*B) (hu' : D*u ≤ D*r/B-2*s)
    (hr' : 2*t-(d-16*a)*s/2 ≤ D*(r+u+v:ℕ)) :
    red .wt Q 1 t ≤ r+u+v := by
  obtain ⟨z⟩ := design
  have hn := lt_trans Nat.one_pos z.hn
  have hD' : 0 < D := hD.symm ▸ delta_pos hQ
  have h₁ := main_piece hq hK hB hH ho hb hD' hc hr hu
  have h₂ := covariance z hm hH' hq ha hw hd ha' hB hs hD' (by positivity) hc₂
    (by unfold scale;field_simp)
  have h₃ := filler hq hD' (by positivity) hc₃
  have hp := (h₁.add h₂).add h₃
  subst D
  exact finish hp hE (fun i j hij _ => budget hB hn hij has hs hd hb₁ he hf hu' hr')

end InfoTheory.PaperProofs.LeeWeightFCLC.Ach

/-! ## Orders -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Real Filter
open scoped Topology
variable {N q p : ℕ} {a d x s W z : ℝ}

theorem uniform_design (hN : 10 ≤ N) (hd : SDP N d) :
    ∃ L : ℕ, ∀ (q r : ℕ) (g z : ℝ), 2 ≤ q → L ≤ z → z*q ≤ r →
      |g-4/(1/N:ℝ)| ≤ 1/z → Nonempty (Design q (N^2) (r*q) (1/N) d g) := by
  by_contra! h
  choose Q R g Z hq hz hr hg hn using h
  have hu : Tendsto Z atTop atTop := tendsto_atTop_mono hz tendsto_natCast_atTop_atTop
  have hv : Tendsto (fun t => (R t:ℝ)/Q t) atTop atTop := by
    apply tendsto_atTop_mono _ hu
    intro t
    exact (le_div_iff₀ (by exact_mod_cast (show 0 < Q t by have := hq t;omega))).mpr (hr t)
  have hl : Tendsto (fun t => ((R t*Q t:ℕ):ℝ)) atTop atTop := by
    apply tendsto_atTop_mono _ hv
    intro t
    have h : (1:ℝ) ≤ Q t := by exact_mod_cast (show 1 ≤ Q t by have := hq t;omega)
    rw [Nat.cast_mul]
    exact (div_le_self (by positivity) h).trans (le_mul_of_one_le_right (by positivity) h)
  have hc : Tendsto (fun t => g t - 4/(1/N:ℝ)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun t => by rw [Real.norm_eq_abs];exact hg t) (tendsto_const_nhds.div_atTop hu)
  have hg' : Tendsto g atTop (𝓝 (4/(1/N:ℝ))) := by
    simpa using hc.add_const (4/(1/N:ℝ))
  obtain ⟨t,ht⟩ := (design hN hd (Eventually.of_forall hq) hl hv
    (Eventually.of_forall fun _ => rfl) hg').exists
  exact (hn t).false ht.some

theorem order_near (hp : p.Prime) (hd : p ≡ 1 [MOD q]) (hx : p ≤ x) :
    ∃ B : ℕ, 0 < B ∧ Order q B ∧ B ≤ x ∧ x ≤ p*(B:ℝ) := by
  have hr : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  obtain ⟨n,hb,hb'⟩ := exists_nat_pow_near (hr.le.trans hx) hr
  have hn : n ≠ 0 := by intro h; rw [h,zero_add,pow_one] at hb';linarith
  have he : p^n ≡ 1 [MOD q] := by simpa using hd.pow n
  have hg : 0 < p^n := pow_pos hp.pos _
  let : Fact p.Prime := ⟨hp⟩
  let F := GaloisField p n
  let _ := Fintype.ofFinite F
  have hF : Fintype.card F = p^n := by rw [← Nat.card_eq_fintype_card];exact GaloisField.card _ _ hn
  refine ⟨p^n,hg,⟨F,inferInstance,inferInstance,hF,he.symm.dvd'⟩,by simpa using hb,?_⟩
  rw [pow_succ] at hb'
  push_cast;linarith

theorem coarse (hW : 1 ≤ W) (hq : 1 ≤ x) (hz : 1 ≤ z) (hp : 1 ≤ a)
    (hs : W^5*x^6*a^2*z^10 ≤ s) :
    W^2*x^2*a*z^6 ≤ s ∧ W^2*x^3*a*z^6 ≤ s ∧ W^5*x^6*a^2*z^8 ≤ s := by
  refine ⟨le_trans ?_ hs,le_trans ?_ hs,le_trans ?_ hs⟩
  all_goals
    have h : a ≤ a^2 := by nlinarith
    gcongr <;> norm_num

theorem orders (hW : 1 ≤ W) (hq : 2 ≤ q) (hz : 1000 ≤ z)
    (hp : p.Prime) (hd : p ≡ 1 [MOD q]) (hs : W^5*q^6*p^2*z^10 ≤ s) :
    ∃ B K : ℕ, 0 < B ∧ 0 < K ∧ Order q B ∧ Order q K ∧
      W^2*z^4 ≤ B ∧ B*(q:ℝ)^2*z^2 ≤ s ∧ s*z^4 ≤ K*(B:ℝ) ∧
      K*(B:ℝ)*W^2*q^3*z^2 ≤ s^2 ∧ 32*s^2*W*q^2*(8*z) ≤ (K:ℝ)^2*B := by
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.one_le
  have hz' : 1 ≤ z := by linarith
  obtain ⟨hb,hk,hr⟩ := coarse hW hq' hz' hp' hs
  have hs' : 0 < s := lt_of_lt_of_le (by positivity) hb
  have h₁ : (p:ℝ) ≤ s/((q:ℝ)^2*z^2) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ hb
    calc
      _ = 1*(q:ℝ)^2*p*z^2 := by ring
      _ ≤ _ := by gcongr <;> norm_num; rw [abs_of_pos (by linarith : 0 < W)];exact hW
  obtain ⟨B,hB,hO,h₁,h₂⟩ := order_near hp hd h₁
  rw [le_div_iff₀ (by positivity)] at h₁
  rw [div_le_iff₀ (by positivity)] at h₂
  have h₃ : W^2*z^4 ≤ B := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<p*q^2*z^2)
    linarith only [hb,h₂]
  have h₄ : (B:ℝ) ≤ s := by
    apply le_trans _ h₁
    exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hq') (one_le_pow₀ hz'))
  have h₅ : s*z^4 * (W^2*q^3*z^2*p) ≤ s^2 := by
    linarith only [mul_le_mul_of_nonneg_left hk hs'.le]
  have h₆ : (p:ℝ) ≤ s^2/(B*W^2*q^3*z^2) := by
    rw [le_div_iff₀ (by positivity)]
    have : (B:ℝ) ≤ s*z^4 := h₄.trans (le_mul_of_one_le_right hs'.le (one_le_pow₀ hz'))
    linarith only [mul_le_mul_of_nonneg_right this (by positivity : (0:ℝ) ≤ W^2*q^3*z^2*p),h₅]
  obtain ⟨K,hK,hO',h₆,h₇⟩ := order_near hp hd h₆
  rw [le_div_iff₀ (by positivity)] at h₆
  rw [div_le_iff₀ (by positivity)] at h₇
  refine ⟨B,K,hB,hK,hO,hO',h₃,by linarith,?_,by linarith,?_⟩
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<W^2*q^3*z^2*p)
    linarith only [h₅,h₇]
  · have ht : 256*W^5*q^6*p^2*z^3 ≤ s := by
      apply le_trans _ hr
      have h : 256 ≤ z^5 := by exact le_trans (by linarith : 256 ≤ z) (le_self_pow₀ hz' (by decide))
      linarith only [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ W^5*q^6*p^2*z^3)]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<B*W^4*q^6*z^4*p^2)
    have h₈ := mul_le_mul ht h₁ (by positivity) hs'.le
    have h₉ := pow_le_pow_left₀ (by positivity) h₇ 2
    linarith only [mul_le_mul_of_nonneg_left h₈ (sq_nonneg s),h₉]

end InfoTheory.PaperProofs.LeeWeightFCLC.Ach

/-! ## Lengths -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.Ach
open Finset
open scoped Classical

open Real
variable {q t r m n K B H N : ℕ} {D W z a s d : ℝ}

theorem divisions (hq : 2 ≤ q) (hB : 0 < B) (hz : 1000 ≤ z)
    (ha : 0 < a) (ha' : a ≤ 1) (hz' : 1000 ≤ a^2*z)
    (hm : (m:ℝ)*a^2 = 1) (h : B*(q:ℝ)^2*z^2 ≤ s) :
    ∃ b : ℕ, z*q ≤ b ∧
      ((b*q:ℕ):ℝ)*B ≤ a*s ∧ (a*s-((b*q:ℕ):ℝ)*B)*z^2 ≤ s ∧
      (a*s-((b*q:ℕ):ℝ)*B)*m ≤ a*s ∧ a*s ≤ 2*((b*q:ℕ):ℝ)*B := by
  have hp : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hs : 0 < s := lt_of_lt_of_le (by positivity) h
  have h₀ : 2*z ≤ a*z^2 := by
    have h₁ : 2 ≤ a*z := by nlinarith [mul_le_mul_of_nonneg_right (show a^2 ≤ a by nlinarith) (show 0 ≤ z by linarith)]
    linarith [mul_le_mul_of_nonneg_right h₁ (show 0 ≤ z by linarith)]
  let b := ⌊a*s/(q*(B:ℝ))⌋₊
  have hl : (b:ℝ)*(q*(B:ℝ)) ≤ a*s := (le_div_iff₀ (by positivity)).mp
    (by exact Nat.floor_le (by positivity))
  have hu : a*s < ((b:ℝ)+1)*(q*(B:ℝ)) := (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hqB : q*(B:ℝ)*z^2 ≤ s := by
    have h' : (q:ℝ) ≤ (q:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ B*z^2 by positivity),h]
  have hg : (a*s-((b*q:ℕ):ℝ)*B)*z^2 ≤ s := by
    push_cast;linarith only [hqB,mul_lt_mul_of_pos_right hu (show 0 < z^2 by positivity)]
  refine ⟨b,?_,by push_cast;linarith,hg,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (show 0 < (q:ℝ)*B by positivity)
    have hq' : 1 ≤ (q:ℝ)*z := one_le_mul_of_one_le_of_one_le hp (by linarith)
    linarith only [hu,mul_le_mul_of_nonneg_right hq' (show 0 ≤ q*(B:ℝ) by positivity),
      mul_le_mul_of_nonneg_left h₀ (show 0 ≤ B*(q:ℝ)^2 by positivity),
      mul_le_mul_of_nonneg_left h ha.le]
  · apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
    have hma : (m:ℝ) ≤ z := by
      apply le_of_mul_le_mul_right _ (show 0 < a^2 by positivity)
      linarith
    linarith only [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_right (show (m:ℝ) ≤ a*z^2 by linarith) hs.le]
  · apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
    linarith only [hg,mul_le_mul_of_nonneg_right (show 2 ≤ a*z^2 by linarith) hs.le]

theorem lengths (hD : 0 < D) (hW : 1 ≤ W) (hDW : D ≤ W)
    (hz : 1000 ≤ z) (ha : 0 < a) (ha' : a ≤ 1/10) (hz' : 1000 ≤ a^2*z)
    (hd : 0 ≤ d) (hd' : d ≤ 4)
    (hb : W^2*z^4 ≤ B) (hb' : B*z^2 ≤ s)
    {V : ℕ} (hv : 0 < V) (hu : V*(W:ℝ)^2*z^2 ≤ 2*s^2) :
    ∃ l r u v : ℕ, r=l*V ∧ D*r ≤ 2*s^2 ∧
      D*u ≤ D*r/B-2*s ∧ D*u*B ≤ 2*s^2 ∧
      2*s^2-(d-16*a)*s/2 ≤ D*(r+u+v:ℕ) ∧
      D*(r+u+v:ℕ) ≤ 2*s^2-(d-17*a)*s/2 ∧
      (2*s^2-D*u*B)*z^2 ≤ 14*s^2 ∧
      (u:ℝ)*D^2*z^2 ≤ 14*s^2 ∧ (v:ℝ)*D^2*z^2 ≤ 14*s^2 := by
  have hz₁ : 1 ≤ z := by linarith
  have hB : (1:ℝ) ≤ B := (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hW) (one_le_pow₀ hz₁)).trans hb
  have hB' : (0:ℝ) < B := by linarith
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hb'
  have hW' : W^2*z^2 ≤ B := le_trans (by gcongr;norm_num) hb
  have hDB : D*z^2 ≤ B := le_trans (by gcongr;nlinarith) hW'
  have hBs : (B:ℝ) ≤ s := (le_mul_of_one_le_right hB'.le (one_le_pow₀ hz₁)).trans hb'
  have hDs : D ≤ s := (le_mul_of_one_le_right hD.le (one_le_pow₀ hz₁)).trans (hDB.trans hBs)
  have hD' : 2*D ≤ a*s := by
    have h₁ : 2 ≤ a*z^2 := by nlinarith [mul_le_mul_of_nonneg_right (show a^2 ≤ a by nlinarith) (show 0 ≤ z by linarith)]
    linarith [mul_le_mul_of_nonneg_left h₁ hD.le,mul_le_mul_of_nonneg_left (hDB.trans hBs) ha.le]
  have hL : 8*s^2/B ≤ 2*s^2 := by
    rw [div_le_iff₀ hB']
    have hh : (4:ℝ) ≤ B := by nlinarith [show z^2 ≤ W^2*z^2 from le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hW)]
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg s)]
  let l := ⌊(2*s^2-8*s^2/B)/(D*V)⌋₊
  let r := l*V
  have hlu : D*r ≤ 2*s^2-8*s^2/B := by
    unfold r; rw [Nat.cast_mul]
    have hh := (le_div_iff₀ (show (0:ℝ)<D*V by positivity)).mp
      (Nat.floor_le (div_nonneg (sub_nonneg.mpr hL) (show 0 ≤ D*V by positivity)))
    unfold l;linarith
  have hll : 2*s^2-8*s^2/B ≤ D*r + D*V := by
    have hh := (div_lt_iff₀ (show (0:ℝ)<D*V by positivity)).mp
      (Nat.lt_floor_add_one ((2*s^2-8*s^2/B)/(D*V)))
    unfold r l;push_cast;linarith
  have h₁ : (2*s^2-D*r)*W*z^2 ≤ 10*s^2 := by
    have h₂ : W*z^2 ≤ B := le_trans (by gcongr;nlinarith) hW'
    have h₃ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 8*s^2/B by positivity)
    rw [div_mul_cancel₀ _ hB'.ne'] at h₃
    have h₄ := mul_le_mul_of_nonneg_right hDW (show 0 ≤ (V:ℝ)*W*z^2 by positivity)
    linarith only [h₃,h₄,hu,mul_le_mul_of_nonneg_right hll (show 0 ≤ W*z^2 by positivity)]
  have h₂ : D*r ≤ 2*s^2 := by linarith [show 0 ≤ 8*s^2/B by positivity]
  have h₃ : (2*s^2-D*r)*z^2 ≤ 10*s^2 := by
    linarith [mul_le_mul_of_nonneg_left hW (show 0 ≤ (2*s^2-D*r)*z^2 from
      mul_nonneg (by linarith) (sq_nonneg _))]
  have h₄ : 0 ≤ D*r/B-2*s := by
    rw [sub_nonneg,le_div_iff₀ hB']
    apply le_of_mul_le_mul_right _ (show 0 < z^2 by positivity)
    linarith only [h₃,sq_nonneg s,mul_le_mul_of_nonneg_left hb' hs.le,
      mul_le_mul_of_nonneg_left (show 12 ≤ z^2 by nlinarith) (sq_nonneg s)]
  let u := ⌊(D*r/B-2*s)/D⌋₊
  have huu : D*u ≤ D*r/B-2*s := (le_div_iff₀' hD).mp (Nat.floor_le (div_nonneg h₄ hD.le))
  have hul : D*r/B-2*s ≤ D*u+D := by
    have hx := (div_lt_iff₀ hD).mp (Nat.lt_floor_add_one ((D*r/B-2*s)/D))
    unfold u;linarith
  have huB : D*u*B ≤ 2*s^2 := by
    have hx := (le_div_iff₀ hB').mp (show D*u ≤ D*r/B by linarith)
    exact hx.trans h₂
  let x := 2*s^2-(d-16*a)*s/2
  have hx : D*(r+u:ℕ) ≤ x := by
    push_cast
    unfold x
    have hx' := div_le_div_of_nonneg_right h₂ hB'.le
    rw [mul_div_assoc 8] at hlu
    rw [mul_div_assoc 2] at hx'
    linarith [show 0 ≤ s^2/B by positivity, mul_le_mul_of_nonneg_right hd' hs.le,
      mul_pos ha hs]
  let v := ⌈(x-D*(r+u:ℕ))/D⌉₊
  have hv₁ : x ≤ D*(r+u+v:ℕ) := by
    have hh := (div_le_iff₀ hD).mp (Nat.le_ceil ((x-D*(r+u:ℕ))/D))
    unfold v;rw [Nat.cast_add];linarith
  have hv₂ : D*(r+u+v:ℕ) ≤ x+D := by
    have hh := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr hx) hD.le)
    have he : (v:ℝ)-1 ≤ (x-D*(r+u:ℕ))/D := by unfold v;linarith
    rw [Nat.cast_add]
    linarith [(le_div_iff₀ hD).mp he]
  refine ⟨l,r,u,v,rfl,h₂,huu,huB,hv₁,?_,?_,?_,?_⟩
  · unfold x at hv₂;linarith
  · have hx' := (div_le_iff₀ hB').mp (show D*r/B ≤ D*u+D+2*s by linarith)
    linarith only [h₃,sq_nonneg s,mul_le_mul_of_nonneg_right hx' (sq_nonneg z),
      mul_le_mul_of_nonneg_left hb' hs.le,mul_le_mul_of_nonneg_right hDs
        (show 0 ≤ B*z^2 by positivity)]
  · linarith only [huB,mul_le_mul_of_nonneg_left hDB (show 0 ≤ D*u by positivity),sq_nonneg s]
  · have hv₃ : D*v ≤ (2*s^2-D*r)+2*s := by
      unfold x at hv₂
      push_cast at hv₂
      linarith [mul_le_mul_of_nonneg_right hd hs.le,mul_le_mul_of_nonneg_right ha' hs.le,
        show 0 ≤ D*u by positivity]
    have h₅ := mul_le_mul_of_nonneg_left hDW (show 0 ≤ (2*s^2-D*r)*z^2 from
      mul_nonneg (by linarith) (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_right hv₃ (show 0 ≤ D*z^2 by positivity),h₅,h₁,
      mul_le_mul_of_nonneg_left (hDB.trans hBs) hs.le,sq_nonneg s]

end InfoTheory.PaperProofs.LeeWeightFCLC.Ach
