module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Powers

/-! Dense Singer deletion, the exact projective threshold and the strict drop at width t minus one. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Dense

variable {k r t b m l : ℕ} {A Y : Type}

namespace Singer

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {α : E} {n q : ℕ} {x : Fin n → F} {w : Fin n → E}

variable [Fintype F] [Fintype E] {D : ℕ}

omit [Fintype E] in
theorem pair_separate (h : FullPeriod F r α)
    (f : Fin n → ℕ) (hf : StrictMono f) (hP : ∀ i, f i < projectivePoints (Fintype.card F) r)
    (hs : (support x).card ≤ 2) (hz : syndrome (fun i => α^(f i)) x = 0) :
    x = 0 := by
  have he : (∑ i ∈ support x, x i • α^(f i)) = 0 := by
    rw [← hz]
    exact sum_subset (subset_univ _) (fun i _ hi => by
      have : x i = 0 := by simpa [mem_support] using hi
      rw [this,zero_smul])
  by_cases hu : x = 0
  · exact hu
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  have hi' : i ∈ support x := mem_support.mpr hi
  by_cases h1 : (support x).card ≤ 1
  · have h2 : support x = {i} := eq_singleton_iff_unique_mem.mpr
      ⟨hi',fun j hj => card_le_one.mp h1 _ hj _ hi'⟩
    rw [h2,sum_singleton] at he
    exact (smul_ne_zero (mem_support.mp hi') (pow_ne_zero _ h.nz) he).elim
  have aux (a b : Fin n) (hab : a < b) (e : support x = {a,b}) : False := by
    have hb : x b ≠ 0 := mem_support.mp (by simp [e])
    rw [e,sum_pair hab.ne] at he
    apply power_distinct h (hf hab) (hP b) (-(x b)⁻¹*x a)
    rw [mul_smul,← neg_eq_of_add_eq_zero_left he,smul_neg,neg_smul,neg_neg,inv_smul_smul₀ hb]
  obtain ⟨a,b,hne,e⟩ := card_eq_two.mp (show (support x).card = 2 by omega)
  rcases lt_or_gt_of_ne hne with hh|hh
  · exact (aux a b hh e).elim
  exact (aux b a hh (e.trans (pair_comm _ _))).elim

theorem dense_order (h : FullPeriod F r α) (he : Fintype.card E = Fintype.card F^r)
    (ht : 0 < t) (hr : t+2 ≤ r) (hP : n+D = projectivePoints (Fintype.card F) r)
    (hD : D*t ≤ n-r) : ∃ w : Fin n → E, Good F r t w := by
  let f (i : Fin n) := index D t i.val
  have hf : StrictMono f := fun _ _ h => index_strict D t h
  have hp (i) : f i < n+D := index_lt i.isLt
  let w (i : Fin n) := α^f i
  refine ⟨w,fun x hx hs => ?_⟩
  rcases hx with hx|⟨a,ha⟩|hx
  · exact pair_separate h f hf (fun i => (hp i).trans_eq hP) hx hs
  · let g (i : ↥(support x)) : Fin r :=
      ⟨offset (n+D) (f a) (f i.val),lt_of_le_of_lt (index_arc hD ht hr (ha i.val i.property)) (by omega)⟩
    have hg : Function.Injective g := by
      intro i j e
      have e' := congrArg Fin.val e
      apply Subtype.ext
      apply hf.injective
      dsimp only [g,offset] at e'
      have := hp i.val; have := hp j.val
      split_ifs at e' <;> omega
    refine no_short h g hg (α^f a) (pow_ne_zero _ h.nz) ?_ hs
    intro i
    change ∃ c : F, c ≠ 0 ∧ α^f i.val = α^f a*(c • α^(g i).val)
    by_cases hi : f a ≤ f i.val
    · exact ⟨1,one_ne_zero,by simp [g,offset,hi,← pow_add,Nat.add_sub_of_le hi]⟩
    obtain ⟨u,hu,h1⟩ := power_period h he
    rw [← hP] at h1
    refine ⟨u⁻¹,inv_ne_zero hu,?_⟩
    have h2 : f a+(g i).val = n+D+f i.val := by
      simp only [g,offset,ite_eq_right hi]
      have := hp a;omega
    rw [Algebra.smul_def,map_inv₀,mul_left_comm,← pow_add,h2,pow_add,h1,
      inv_mul_cancel_left₀ ((map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr hu)]
  let g (i : ↥(support x)) : Fin r := ⟨i.val.val-(n-r),by omega⟩
  have hg : Function.Injective g := by
    intro i j eq
    have h1 := hx i.val i.property;have h2 := hx j.val j.property
    have h3 := congrArg Fin.val eq
    dsimp only [g] at h3
    apply Subtype.ext;apply Fin.ext;omega
  refine no_short h g hg (α^(n-r+D)) (pow_ne_zero _ h.nz) ?_ hs
  intro i
  refine ⟨1,one_ne_zero,?_⟩
  have hi := hx i.val i.property
  simp only [w,f,g,index_tail hD ht hi,one_smul,← pow_add]
  congr 1
  omega

theorem ordering (h : FullPeriod F r α) (he : Fintype.card E = Fintype.card F^r)
    (ht : 0 < t) (hr : t+2 ≤ r) (hn : t+1 < n) (hP : n ≤ projectivePoints (Fintype.card F) r)
    (hD : r + (t+1)^2*projectivePoints (Fintype.card F) t ≤ projectivePoints (Fintype.card F) r) :
    ∃ w : Fin n → E, Good F r t w := by
  let C := (t+1)*projectivePoints (Fintype.card F) t
  let D := projectivePoints (Fintype.card F) r-n
  by_cases h1 : n+C ≤ projectivePoints (Fintype.card F) r
  · exact sparse_order h he (by omega) hn h1
  have h2 : D < C := by unfold D;omega
  have h3 : r+C*(t+1) ≤ projectivePoints (Fintype.card F) r := by
    unfold C;convert hD using 1;ring
  have h4 := Nat.mul_le_mul_right (t+1) h2
  rw [Nat.succ_mul] at h4
  have h5 : n+D = projectivePoints (Fintype.card F) r := Nat.add_sub_of_le hP
  refine dense_order h he ht hr h5 ?_
  rw [Nat.mul_succ] at h4
  omega

end Singer

end Dense

section Exact

variable {k r t b m l : ℕ} {A Y : Type}

namespace Singer

variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {α : E} {n q : ℕ} {x : Fin n → F} {w : Fin n → E}

variable [Fintype F]

def Fits (q k t : ℕ) :=
  let r := threshold q t k
  t+2 ≤ r ∧ r+(t+1)^2*projectivePoints q t ≤ projectivePoints q r

theorem threshold_spec (F : Type) [Fintype F] [Field F] (ht : 1 ≤ t) (hk : t ≤ k) :
    let r := threshold (Fintype.card F) t k
    t+1 ≤ r ∧ k+r ≤ projectivePoints (Fintype.card F) r := by
  let q := Fintype.card F
  let l := 1+(q-1)*k
  have h1 := projective_lower (A := F) ht hk (le_rfl : 1+(q-1)*k ≤ l)
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hl : 2 ≤ l := by
    unfold l;have := Nat.mul_pos (show 0 < q-1 by omega) (ht.trans hk); omega
  have h2 := universal_lower (A := F) ht hk hl t
  exact Nat.sInf_mem (s := {j | t+1 ≤ j ∧ k+j ≤ projectivePoints q j})
    ⟨R F k t t l,by omega,h1.2⟩

open Filter
theorem threshold_eventual (F : Type) [Fintype F] [Field F] (ht : 1 ≤ t) :
    ∀ᶠ k in atTop, Fits (Fintype.card F) k t := by
  let q := Fintype.card F
  filter_upwards [eventually_ge_atTop t,eventually_ge_atTop (projectivePoints q (t+1)+1),
    eventually_ge_atTop ((t+1)^2*projectivePoints q t)] with k hk h1 h2
  obtain ⟨h3,h4⟩ := threshold_spec F ht hk
  unfold q at h1 h2
  refine ⟨?_,by omega⟩
  by_contra! h
  have he : threshold (Fintype.card F) t k = t+1 := by omega
  rw [he] at h4
  omega

theorem projective_upper (ht : 1 ≤ t) (hk : t ≤ k)
    (hf : Fits (Fintype.card F) k t) (l : ℕ) :
    R F k t t l ≤ threshold (Fintype.card F) t k := by
  let r := threshold (Fintype.card F) t k
  have hr : t+2 ≤ r := hf.1
  obtain ⟨E,inst1,inst2,inst3,he,α,hα⟩ := extension_data F (show 0 < r by omega)
  obtain ⟨w,hw⟩ := ordering hα he ht hr (by omega : t+1 < k+r) (threshold_spec F ht hk).2 hf.2
  exact code_of_check ht (by omega) he hw l

theorem projective_exact (ht : 1 ≤ t) (hk : t ≤ k)
    (hf : Fits (Fintype.card F) k t) (hl : 1+(Fintype.card F-1)*k ≤ l) :
    R F k t t l = threshold (Fintype.card F) t k :=
  le_antisymm (projective_upper ht hk hf l) (projective_lower ht hk hl).1

theorem point_drop (ht : 3 ≤ t) (hk : 2*t+1 ≤ k) (hf : Fits (Fintype.card F) k t)
    (hl : 1+Fintype.card F*(Fintype.card F-1)*k-(Fintype.card F-1)^2 ≤ l) :
    R F k t t l < R F k (t-1) t l :=
  (projective_upper (by omega) (by omega) hf l).trans_lt (point_drop_lower ht hk hf.1 hl)

end Singer

end Exact

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
