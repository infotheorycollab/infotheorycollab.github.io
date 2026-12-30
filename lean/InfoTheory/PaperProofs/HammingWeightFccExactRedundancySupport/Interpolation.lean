import InfoTheory.PaperProofs.HammingWeightFccExactRedundancySupport.Endpoint

/-!
# Rounding endpoint mixtures in Hamming distance

The integer cuts for different atoms need not have the same denominator.
Each atom uses a block of threshold bits. We use the common-threshold
interpolation identity of SymbolPairFCCSupport.Limit; in Hamming distance
the number of unequal bits is exactly the hit count, with no path loss.
-/

noncomputable section
namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
open InfoTheory.PaperProofs.SymbolPairFCC
open InfoTheory.PaperProofs.HammingWeightSquareRoot Finset
open scoped Classical

variable {d : Mode} {H r u T t : ℕ} {α : ℝ} {m : Flow H}

/-- For the separable class it is enough to reproduce every distance by a
literal concatenation. This allows us to group the position bits at the end. -/
def Shape (d : Mode) (T : ℕ) (p : ℕ → Word r) : Prop :=
  (d = .bin → ∀ x y, x/T = y/T → p x = p y) ∧
  (d = .sep → ∃ u v, r = u+v ∧ ∃ a : ℕ → Word u, ∃ b : ℕ → Word v,
    ∀ x y, hammingDist (p x) (p y) = hammingDist (a (x%T)) (a (y%T)) +
      hammingDist (b (x/T)) (b (y/T)))

theorem Shape.binOnly (d : Mode) (q : ℕ → Word r) :
    Shape d T (fun x => q (x/T)) := by
  refine ⟨fun _ _ _ h => congrArg q h,fun _ =>
    ⟨0,r,by omega,fun _ => Fin.elim0,q,?_⟩⟩
  intro x y
  rw [hammingDist_self, zero_add]

theorem Shape.residue (q : ℕ → Word r) :
    Shape .sep T (fun x => q (x%T)) := by
  refine ⟨by simp,fun _ => ⟨r,0,rfl,q,fun _ => Fin.elim0,?_⟩⟩
  intro x y
  rw [hammingDist_self,add_zero]

theorem Shape.append {p : ℕ → Word r} {q : ℕ → Word u} (hp : Shape d T p) (hq : Shape d T q) :
    Shape d T (fun x => Fin.append (p x) (q x)) := by
  constructor
  · intro hd x y he
    dsimp
    rw [hp.1 hd x y he,hq.1 hd x y he]
  intro hd
  obtain ⟨a,b,hr,p₁,p₂,hp⟩ := hp.2 hd
  obtain ⟨c,e,hu,q₁,q₂,hq⟩ := hq.2 hd
  refine ⟨a+c,b+e,by omega,fun i => Fin.append (p₁ i) (q₁ i),
    fun i => Fin.append (p₂ i) (q₂ i),?_⟩
  intro x y
  simp only [append_dist,hp,hq]
  omega

theorem Shape.rate_bound (hT : 0 < T) {p : ℕ → Word r} (hp : Shape d T p) (hc : Chain T t p) :
    rate d T t ≤ r := by
  cases d with
  | full => exact (stabilization hT t).2.2.2 ⟨_,hc⟩
  | bin =>
    apply Nat.sInf_le (s := {r | Bin T t r})
    refine ⟨fun i => p (T*i), ?_⟩
    intro x y hxy
    dsimp
    rw [hp.1 rfl _ x (Nat.mul_div_cancel_left _ hT), hp.1 rfl _ y (Nat.mul_div_cancel_left _ hT)]
    exact hc x y hxy
  | sep =>
    obtain ⟨u,v,he,a,b,hd⟩ := hp.2 rfl
    apply Nat.sInf_le (s := {r | Sep T t r})
    refine ⟨u,v,he,a,b,?_⟩
    intro x y hxy
    rw [append_dist,← hd]
    exact hc x y hxy

def block (s : Phase) (i n y : ℕ) : Word n :=
  fun j => (s i (decide (j.val < y))).1

theorem block_dist {s : Phase} (hs : ∀ i a, (s i a).2 = false) (i j n y z : ℕ) :
    hammingDist (block s i n y) (block s j n z) = hits s i j n y z := by
  rw [hammingDist,card_filter]
  unfold block
  induction n generalizing y z with
  | zero => simp [hits]
  | succ n ih =>
    rw [Fin.sum_univ_succ,hits]
    congr 1
    · have he (a b : Bool) : (s i a).1 = (s j b).1 ↔ s i a = s j b :=
        ⟨fun h => Prod.ext h ((hs _ _).trans (hs _ _).symm),fun h => congrArg Prod.fst h⟩
      simp only [Fin.val_zero,distinctAt,ne_eq,he]
      by_cases h : s i (decide (0<y)) = s j (decide (0<z))
      · simp [h,bit]; exact h
      · rw [show (s i (decide (0<y)) != s j (decide (0<z))) = true from bne_iff_ne.mpr h]
        simp [bit]; exact h
    · rw [← ih]
      refine sum_congr rfl fun k _ => ?_
      simp only [Fin.val_succ,show k.val+1 < y ↔ k.val < y-1 by omega,
        show k.val+1 < z ↔ k.val < z-1 by omega]

theorem allowed_stream (hH : 0 < H) {s : Phase} (hw : ∀ i, Allowed d (window s i H)) :
    (∀ i a, (s i a).2 = false) ∧
    (d = .full ∨ (∀ i, s i true = s i false) ∨ d = .sep ∧ s = thermostat) := by
  have hz (i : ℕ) (a : Bool) : (s i a).2 = false := (hw i).1 0 a
  refine ⟨hz,?_⟩
  by_cases h : d = .full
  · exact Or.inl h
  right
  have hu (i : ℕ) : BinEdge (window s i H) ∨ d = .sep ∧ Therm (window s i H) :=
    (hw i).2.resolve_left h
  have same (i : ℕ) : s i true = s i false ↔ s (i+1) true = s (i+1) false := by
    rcases hu i with hb|⟨_,ht⟩
    · exact ⟨fun _ => hb ⟨1,by omega⟩,fun _ => hb 0⟩
    · have hx (k : Fin (H+1)) : window s i H k true ≠ window s i H k false := by
        rw [ht,ht]; decide
      exact ⟨fun he => False.elim (hx 0 he),fun he => False.elim (hx ⟨1,by omega⟩ he)⟩
  have all (i : ℕ) : s i true = s i false ↔ s 0 true = s 0 false := by
    induction i with
    | zero => rfl
    | succ i ih => exact (same i).symm.trans ih
  by_cases he : s 0 true = s 0 false
  · exact Or.inl fun i => (all i).mpr he
  have ht (i : ℕ) := (hu i).resolve_left (fun hb => he ((all i).mp (hb 0)))
  exact Or.inr ⟨(ht 0).1,funext fun i => funext fun a => (ht i).2 0 a⟩

def relative (T x : ℕ) := ((x%T:ℕ) : ℝ) / ((T:ℝ)-1)

def streamBlock (t T : ℕ) (s : Phase) (w : ℝ) (x : ℕ) : Word (countBits (t*w)) :=
  block s (x/T) (countBits (t*w)) (cutoff (t*w) (relative T x))

theorem block_shape (hH : 0 < H) {s : Phase} (hw : ∀ i, Allowed d (window s i H)) (w : ℝ) :
    Shape d T (streamBlock t T s w) := by
  rcases (allowed_stream hH hw).2 with rfl | hb | ⟨rfl,rfl⟩
  · exact ⟨by simp,by simp⟩
  · let q (i : ℕ) : Word (countBits (t*w)) := fun _ => (s i false).1
    have he : streamBlock t T s w = fun x => q (x/T) := by
      funext x j
      unfold streamBlock block q
      cases decide (j.val < cutoff (t*w) (relative T x)) <;> simp [hb]
    rw [he]
    exact Shape.binOnly d q
  · exact Shape.residue (T := T) (fun a =>
      block thermostat 0 (countBits (t*w)) (cutoff (t*w) ((a:ℝ)/((T:ℝ)-1))))

theorem relative_bounds (hT : 2 ≤ T) (x : ℕ) :
    0 ≤ relative T x ∧ relative T x ≤ 1 ∧ relative T x * ((T:ℝ)-1) = (x%T:ℕ) := by
  have hp : 0 < (T:ℝ)-1 := by exact sub_pos.mpr (by exact_mod_cast hT)
  have hm : ((x%T:ℕ):ℝ)+1 ≤ T := by exact_mod_cast Nat.mod_lt x (by omega : 0 < T)
  exact ⟨div_nonneg (by positivity) hp.le,(div_le_one hp).mpr (by linarith),
    div_mul_cancel₀ _ hp.ne'⟩

theorem grid {L : Atoms} (hH : 0 < H) (hT : 2 ≤ T) (t : ℕ)
    (hn : ∀ l ∈ L, 0 ≤ l.2) (hs : ∀ l ∈ L, ∀ i, Allowed d (window l.1 i H)) :
    ∃ n : ℕ, ∃ p : ℕ → Word n, Shape d T p ∧
    (n:ℝ) ≤ t*payout L (fun _ => 1) + L.length ∧
    ∀ x y, (t:ℝ)*payout L (fun s => mix (relative T x) (relative T y)
        (SymbolPairFCC.mismatch s (x/T) (y/T))) ≤
      (hammingDist (p x) (p y) : ℝ) + 3*L.length := by
  induction L with
  | nil =>
    refine ⟨0,fun _ => Fin.elim0,Shape.binOnly d (fun _ => Fin.elim0),?_ ,?_⟩ <;>
      simp [payout]
  | cons l L ih =>
    obtain ⟨s,w⟩ := l
    have hw : 0 ≤ w := hn (s,w) (by simp)
    have hv : 0 ≤ (t:ℝ)*w := by positivity
    have hsw : ∀ i, Allowed d (window s i H) := hs (s,w) (by simp)
    obtain ⟨n,p,hp,hn',hd⟩ := ih (fun l hl => hn l (List.mem_cons_of_mem _ hl))
      (fun l hl => hs l (List.mem_cons_of_mem _ hl))
    refine ⟨countBits (t*w)+n, fun x => Fin.append (streamBlock t T s w x) (p x),
      (block_shape hH hsw w).append hp, ?_, ?_⟩
    · have hf := Nat.floor_le hv
      simp only [countBits,payout,List.map_cons,List.sum_cons,List.length_cons,
        Nat.cast_add,Nat.cast_one,mul_one] at hn' ⊢
      linarith
    intro x y
    obtain ⟨hx,hx',_⟩ := relative_bounds hT x
    obtain ⟨hy,hy',_⟩ := relative_bounds hT y
    have hh := rounded_hits s (x/T) (y/T) hv hx hx' hy hy'
    specialize hd x y
    rw [append_dist]
    simp only [payout,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      streamBlock,block_dist (allowed_stream hH hsw).1] at hd ⊢
    linarith only [hh,hd]

theorem interpolated (hH : 0 < H) (hT : 2 ≤ T) (t : ℕ)
    (hm : Restricted d α m) {L : Atoms} (hl : Realizes L m) (hs : Supported m L) :
    ∃ n : ℕ, ∃ p : ℕ → Word n, Shape d T p ∧
    (n:ℝ) ≤ t*value m (fun _ => 1) + L.length ∧
    ∀ x y h, x/T+h = y/T → 1 ≤ h → h ≤ H →
      (t:ℝ)*(2-α*(h+relative T y-relative T x)) ≤
      (hammingDist (p x) (p y) : ℝ) + 3*L.length := by
  have ho (l : Phase × ℝ) (he : l ∈ L) (i : ℕ) : Allowed d (window l.1 i H) := by
    by_contra h
    exact ((hs l he).1 i).ne' (hm.2.1 _ h)
  obtain ⟨n,p,hp,hn,hd⟩ := grid hH hT t hl.1 ho
  have hv := hl.2 0 (fun _ => 1)
  exact ⟨n,p,hp,by rw [← hv]; exact hn, fun x y h he hh hh' => by
    apply le_trans _ (hd x y)
    rw [payout_mix,← mix_linear]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    obtain ⟨hx,hx',_⟩ := relative_bounds hT x
    obtain ⟨hy,hy',_⟩ := relative_bounds hT y
    apply mix_mono hx hx' hy hy'
    intro a b
    have heq := hl.2 (x/T) (fun w => point w h a b)
    simp only [point,window,Fin.val_zero,Nat.add_zero,Nat.min_eq_left hh',he] at heq
    apply (hm.1.2 h hh hh' a b).trans
    simpa only [point, SymbolPairFCC.mismatch, Nat.min_eq_left hh'] using heq.ge⟩


def suffix (H B i : ℕ) := nestedRep (B*(H+1)) (B*(i%(H+1)))

theorem suffix_dist (B : ℕ) {i j : ℕ} (hij : i < j) (hh : j-i ≤ H) :
    B ≤ hammingDist (suffix H B i) (suffix H B j) := by
  have hw (i : ℕ) : B*(i%(H+1)) ≤ B*(H+1) := Nat.mul_le_mul_left B (Nat.mod_lt i (Nat.succ_pos H)).le
  unfold suffix
  rw [hammingDist_nestedRep (hw i) (hw j)]
  have hne : i%(H+1) ≠ j%(H+1) := by
    intro he
    have hm : Nat.ModEq (H+1) i j := he
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) hm.dvd'
    omega
  unfold natDist
  rcases lt_or_gt_of_ne hne with h|h
  · have := Nat.mul_le_mul_left B (show i%(H+1)+1 ≤ j%(H+1) from h)
    rw [Nat.mul_succ] at this
    omega
  · have := Nat.mul_le_mul_left B (show j%(H+1)+1 ≤ i%(H+1) from h)
    rw [Nat.mul_succ] at this
    omega

theorem interpolation_loss (hT : 2 ≤ T) (ha : α*t ≤ (T:ℝ)+1)
    {x y h D L : ℕ} (he : x/T+h = y/T) (hh : 1 ≤ h) (hh' : h ≤ H)
    (hc : (t:ℝ)*(2-α*(h+relative T y-relative T x)) ≤ (D:ℝ)+3*L) :
    2*t+1 ≤ natDist x y + (D+(3*L+H+3)) := by
  obtain ⟨hx,hx',ex⟩ := relative_bounds hT x
  obtain ⟨hy,hy',ey⟩ := relative_bounds hT y
  have hl : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hu : (h:ℝ) ≤ H := by exact_mod_cast hh'
  have hh0 : 0 ≤ (h:ℝ)+relative T y-relative T x := by linarith
  have hc' := mul_le_mul_of_nonneg_right ha hh0
  have hgap : T*h+y%T ≤ natDist x y+x%T := by
    have h1 := Nat.mod_add_div x T
    have h2 := Nat.mod_add_div y T
    rw [← he,Nat.mul_add] at h2
    unfold natDist
    omega
  have hd : (T:ℝ)*h+(y%T:ℕ) ≤ (natDist x y:ℝ)+(x%T:ℕ) := by exact_mod_cast hgap
  have hb : 2*(t:ℝ)+1 ≤ (natDist x y:ℝ)+(D+(3*L+(H:ℝ)+3)) := by
    linarith only [hx,hy',ex,ey,hu,hc',hd,hc]
  exact_mod_cast hb

theorem finish_code (hT : 2 ≤ T) (hh : 2*t ≤ H*T) (ha : α*t ≤ (T:ℝ)+1)
    {L : ℕ} {p : ℕ → Word r} (hp : Shape d T p)
    (hd : ∀ x y h, x/T+h = y/T → 1 ≤ h → h ≤ H →
      (t:ℝ)*(2-α*(h+relative T y-relative T x)) ≤
      (hammingDist (p x) (p y) : ℝ) + 3*L) :
    rate d T t ≤ r+(3*L+H+3)*(H+1) := by
  let B := 3*L+H+3
  let q := fun x => Fin.append (p x) (suffix H B (x/T))
  have hq : Shape d T q := hp.append (Shape.binOnly d (suffix H B))
  have hpos : 0 < T := by omega
  apply hq.rate_bound hpos
  have aux (x y : ℕ) (hlt : x/T < y/T) : 2*t+1 ≤ natDist x y + hammingDist (q x) (q y) := by
    by_cases hk : y/T-x/T ≤ H
    · have he : x/T+(y/T-x/T) = y/T := by omega
      have hy := interpolation_loss hT ha he (by omega) hk (hd _ _ _ he (by omega) hk)
      unfold q
      rw [append_dist]
      exact hy.trans (Nat.add_le_add_left (Nat.add_le_add_left (suffix_dist B hlt hk) _) _)
    · have hg := sharp_gap hpos hlt.ne
      rw [natDist_eq_sub_of_le hlt.le] at hg
      have hm := Nat.mul_le_mul_left T (show H ≤ y/T-x/T-1 by omega)
      rw [mul_comm H T] at hh
      omega
  intro x y hne
  rcases lt_or_gt_of_ne hne with h|h
  · exact aux x y h
  · rw [hammingDist_comm,show natDist x y = natDist y x from Nat.add_comm _ _]
    exact aux y x h

theorem code_upper {H : ℕ} (hH : 0 < H) :
    ∃ K : ℝ, ∀ d : Mode, ∀ t T : ℕ, 2 ≤ T → 2*t ≤ H*T → ∀ α : ℝ,
      0 < α → T = ⌊α*t⌋₊ → rate d T t ≤ t*Cost d H α + K := by
  obtain ⟨B,hB⟩ := uniformly_realized H
  refine ⟨((B+(3*B+H+3)*(H+1):ℕ):ℝ), fun d t T hT ht α hα he => ?_⟩
  obtain ⟨m,hm,heq⟩ := cost_attained d H hα.le
  obtain ⟨L,hL,hl,hs⟩ := hB m hm.1.1
  obtain ⟨n,p,hp,hn,hd⟩ := interpolated hH hT t hm hL hs
  have ha : α*t ≤ (T:ℝ)+1 := by rw [he]; exact (Nat.lt_floor_add_one _).le
  have hx := finish_code hT ht ha hp hd
  have hle : rate d T t ≤ n+(3*B+H+3)*(H+1) :=
    hx.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  have hle' : (rate d T t:ℝ) ≤ n+((3*B+H+3)*(H+1):ℕ) := by exact_mod_cast hle
  rw [heq] at hn
  have hl' : (L.length:ℝ) ≤ B := by exact_mod_cast hl
  rw [Nat.cast_add]
  linarith

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
end
