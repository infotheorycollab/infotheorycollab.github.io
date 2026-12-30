module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Boundary
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-! Cyclic independence over arbitrary alphabets and the wide-window exact formula. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Cyclic

variable {k r t b m l : ℕ} {A Y : Type}

variable {n h : ℕ}

def arc (n h : ℕ) (j : Fin n) := univ.filter fun i : Fin n => offset n i.val j.val < h

theorem arc_card (j : Fin n) (hh : h ≤ n) : (arc n h j).card = h := by
  have he : (arc n h j).image Fin.val = (range n).filter fun i => offset n i j.val < h := by
    ext a
    simp only [mem_image,arc,mem_filter,mem_univ,true_and,mem_range]
    exact ⟨by rintro ⟨i,hi,rfl⟩; exact ⟨i.isLt,hi⟩, fun h => ⟨⟨a,h.1⟩,h.2,rfl⟩⟩
  rw [← card_image_of_injective _ Fin.val_injective,he,offset_card j.isLt hh]

theorem mem_arc {j i : Fin n} :
    i ∈ arc n h j ↔ (i.val ≤ j.val ∧ j.val < i.val + h) ∨ n+j.val < i.val + h := by
  simp [arc,offset_lt_iff i.isLt j.isLt]

theorem arc_complement (j : Fin n) (hh : h ≤ n) :
    ∃ a : Fin n, ∀ i, i ∈ arc n h j ↔ i ∉ arc n (n-h) a := by
  let a : Fin n := ⟨if h ≤ j.val then j.val-h else n+j.val-h,by split <;> omega⟩
  refine ⟨a,fun i => ?_⟩
  rw [mem_arc,mem_arc]
  unfold a; dsimp only; split <;> omega

variable [CommRing A]

/-- Every cyclic h-run determines the h input symbols under matrix evaluation. -/
def Cyclic (C : Fin n → Fin h → A) :=
  ∀ j : Fin n, ∀ x y : Fin h → A, (∀ i ∈ arc n h j, C i ⬝ᵥ x = C i ⬝ᵥ y) → x = y

def synd (C : Fin n → Fin h → A) (u : Fin n → A) : Fin h → A :=
  fun a => u ⬝ᵥ fun i => C i a

theorem pairing (C : Fin n → Fin h → A) (u : Fin n → A) (x : Fin h → A) :
    synd C u ⬝ᵥ x = u ⬝ᵥ (fun i => C i ⬝ᵥ x) := by
  simp only [synd,dotProduct,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]

theorem duplicate (hh : h ≤ n) (hp : 1 ≤ h) {C : Fin n → Fin h → A} (hc : Cyclic C) :
    ∃ D : Fin (n+h) → Fin h → A, Cyclic D := by
  let f (i : Fin (n+h)) : Fin n := if hi : i.val < n then ⟨i.val,hi⟩ else ⟨i.val-n,by omega⟩
  refine ⟨C ∘ f,?_⟩
  intro j x y he
  have H : ∀ i ∈ arc (n+h) h j, C (f i) ⬝ᵥ x = C (f i) ⬝ᵥ y := he
  by_cases hj : j.val < n
  · by_cases hj' : h ≤ j.val + 1
    · apply hc ⟨j.val,hj⟩
      intro i hi
      rw [mem_arc] at hi
      dsimp only at hi
      have h1 : (⟨i.val,by omega⟩ : Fin (n+h)) ∈ arc (n+h) h j := by
        rw [mem_arc]; dsimp only; omega
      simpa [f] using H _ h1
    · apply hc ⟨h-1,by omega⟩
      intro i hi
      rw [mem_arc] at hi
      dsimp only at hi
      by_cases hij : i.val ≤ j.val
      · have h1 : (⟨i.val,by omega⟩ : Fin (n+h)) ∈ arc (n+h) h j := by
          rw [mem_arc]; dsimp only; omega
        simpa [f] using H _ h1
      · have h1 : (⟨n+i.val,by omega⟩ : Fin (n+h)) ∈ arc (n+h) h j := by
          rw [mem_arc]; dsimp only; omega
        simpa [f,show ¬ n+i.val < n by omega] using H _ h1
  · apply hc ⟨j.val-n,by omega⟩
    intro i hi
    rw [mem_arc] at hi
    dsimp only at hi
    by_cases hij : n+i.val ≤ j.val
    · have h1 : (⟨n+i.val,by omega⟩ : Fin (n+h)) ∈ arc (n+h) h j := by
        rw [mem_arc]; dsimp only; omega
      simpa [f,show ¬ n+i.val < n by omega] using H _ h1
    · have h1 : (⟨i.val,by omega⟩ : Fin (n+h)) ∈ arc (n+h) h j := by
        rw [mem_arc]; dsimp only; omega
      simpa [f] using H _ h1

variable [Fintype A]

theorem Cyclic.interpolate {C : Fin n → Fin h → A} (hc : Cyclic C) (hh : h ≤ n)
    (j : Fin n) (u : Fin n → A) : ∃ x, ∀ i ∈ arc n h j, C i ⬝ᵥ x = u i := by
  let f (x : Fin h → A) (i : ↥(arc n h j)) := C i.val ⬝ᵥ x
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    exact ⟨fun x y he => hc j x y (fun i hi => congrFun he ⟨i,hi⟩),
      by simp [arc_card j hh]⟩
  obtain ⟨x,hx⟩ := hf.2 (fun i => u i.val)
  exact ⟨x,fun i hi => congrFun hx ⟨i,hi⟩⟩

theorem Cyclic.separate {C : Fin n → Fin h → A} (hc : Cyclic C) (hh : h ≤ n)
    (j : Fin n) (u v : Fin n → A) (hout : ∀ i ∉ arc n h j, u i = v i)
    (he : synd C u = synd C v) : u = v := by
  funext a
  obtain ⟨x,hx⟩ := hc.interpolate hh j (Pi.single a 1)
  have he' := congrArg (fun z => z ⬝ᵥ x) he
  rw [pairing,pairing,← sub_eq_zero,← sub_dotProduct] at he'
  have heq : (u-v) ⬝ᵥ (fun i => C i ⬝ᵥ x) = (u-v) ⬝ᵥ Pi.single a 1 := by
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ arc n h j
    · exact congrArg (fun y => (u-v) i * y) (hx i hi)
    · simp [hout i hi]
  rw [heq,dotProduct_single_one,Pi.sub_apply,sub_eq_zero] at he'
  exact he'

theorem Cyclic.complete {C : Fin (k+h) → Fin h → A} (hc : Cyclic C) (hp : 1 ≤ h)
    (u : Fin k → A) : ∃ p : Fin h → A, synd C (cat u p) = 0 := by
  let f := fun p => synd C (cat u p)
  have hf : Function.Bijective f := by
    apply (Fintype.bijective_iff_injective_and_card f).mpr
    refine ⟨?_,rfl⟩
    intro p q e
    have H : cat u p = cat u q := by
      refine hc.separate (by omega) ⟨k+h-1,by omega⟩ _ _ ?_ e
      intro i hi
      rw [mem_arc] at hi
      dsimp only at hi
      simp [cat,show i.val < k by omega]
    funext i
    have he := congrFun H ⟨k+i.val,by omega⟩
    simpa [cat,show ¬ k+i.val < k by omega] using he
  exact hf.2 0

theorem Cyclic.dual {C : Fin (k+h) → Fin h → A} (hc : Cyclic C) (hp : 1 ≤ h) :
    ∃ D : Fin (k+h) → Fin k → A, Cyclic D := by
  choose p hp' using fun a : Fin k => hc.complete hp (Pi.single a 1)
  let D (i : Fin (k+h)) (a : Fin k) := cat (Pi.single a 1) (p a) i
  let w (x : Fin k → A) (i : Fin (k+h)) := D i ⬝ᵥ x
  have hs (x : Fin k → A) : synd C (w x) = 0 := by
    funext r
    change (w x ⬝ᵥ (fun i => C i r)) = 0
    rw [dotProduct_comm,← pairing]
    have hzero : synd D (fun i => C i r) = 0 := by
      funext a
      change ((fun i => C i r) ⬝ᵥ fun i => D i a) = 0
      rw [dotProduct_comm]
      exact congrFun (hp' a) r
    rw [hzero,zero_dotProduct]
  have he (x : Fin k → A) (i : Fin k) : w x ⟨i.val,by omega⟩ = x i := by
    have h1 : D ⟨i.val,by omega⟩ = Pi.single i 1 := by
      funext a
      by_cases hi : a = i
      · subst a; simp [D,cat]
      · simp [D,cat,Pi.single_apply,hi,Ne.symm hi]
    unfold w
    rw [h1,single_dotProduct,one_mul]
  refine ⟨D,?_⟩
  intro j x y heq
  obtain ⟨a,ha⟩ := arc_complement j (by omega : k ≤ k+h)
  rw [show k+h-k = h by omega] at ha
  have H := hc.separate (by omega) a (w x) (w y)
    (fun i hi => heq i ((ha i).mpr hi)) ((hs x).trans (hs y).symm)
  funext i
  exact (he x i).symm.trans ((congrFun H _).trans (he y i))

theorem cyclic_exists (n h : ℕ) (hp : 1 ≤ h) (hh : h ≤ n) :
    ∃ C : Fin n → Fin h → A, Cyclic C := by
  induction n using Nat.strong_induction_on generalizing h with
  | ind n ih =>
    by_cases he : h = n
    · subst h
      refine ⟨fun i => Pi.single i 1,?_⟩
      intro j x y h
      funext i
      have hi : i ∈ arc n n j := by rw [mem_arc]; omega
      simpa [single_dotProduct] using h i hi
    by_cases hl : 2*h ≤ n
    · obtain ⟨C,hc⟩ := ih (n-h) (by omega) h hp (by omega)
      have H := duplicate (by omega) hp hc
      rwa [Nat.sub_add_cancel hh] at H
    · let a := n-h
      have ha : 1 ≤ a := by unfold a; omega
      have ha' : a ≤ h := by unfold a; omega
      obtain ⟨C,hc⟩ := ih h (by omega) a ha ha'
      obtain ⟨D,hd⟩ := duplicate ha' ha hc
      have H := hd.dual ha
      rwa [show h+a = n by unfold a; omega] at H

end Cyclic

section Wide

variable {k r t b m l : ℕ} {A Y : Type}

variable {n : ℕ}

theorem short_burst (hb : t < b) (ht : 2*t < n) (P : ℕ → Prop)
    (hd : (supp n P).Nonempty) (hw : (starts n b P).card ≤ 2*t) :
    ∃ j : Fin n, ∀ i : Fin n, P i.val → i ∈ arc n (2*t+1-b) j := by
  let D := supp n P
  let S := cuts n b D
  have hs : D ⊆ range n := filter_subset _ _
  have H := burst_decomposition n b (2*t) P (by omega) hd ht hw
  have h1 : 1 ≤ S.card := H.1
  have h2 : S.card * b ≤ 2*t := (Nat.le_div_iff_mul_le (by omega : 0 < b)).mp H.2.1
  have h3 : S.card = 1 := by
    by_contra hn
    have := Nat.mul_le_mul_right b (show 2 ≤ S.card by omega)
    omega
  obtain ⟨a,ha⟩ := card_eq_one.mp h3
  have ha' : a ∈ S := ha.symm ▸ mem_singleton_self _
  have ha'' := mem_range.mp (hs (mem_filter.mp ha').1)
  have hw' : (starts n b P).card + ∑ j ∈ S, gap n D j = S.card*b + ∑ j ∈ D, gap n D j :=
    cuts_weight n b P
  rw [gap_sum hs hd,h3,ha,sum_singleton,one_mul] at hw'
  obtain ⟨j,hj,hgap⟩ := gap_eq n a (show D.Nonempty from hd)
  have hj' := mem_range.mp (hs hj)
  refine ⟨⟨j,hj'⟩,?_⟩
  intro i hi
  have hmin := gap_le n a (show i.val ∈ D from mem_filter.mpr ⟨mem_range.mpr i.isLt,hi⟩)
  rw [mem_arc]
  dsimp only
  unfold step at hgap hmin
  split_ifs at hgap hmin <;> omega

variable [CommRing A] [Fintype A]

theorem wide_separation {C : Fin n → Fin (2*t+1-b) → A} (hc : Cyclic C)
    (hb : t < b) (ht : 2*t < n) {u v : Fin n → A} (huv : u ≠ v)
    (hd : dist b u v ≤ 2*t) : synd C u ≠ synd C v := by
  obtain ⟨i,hi,h⟩ := distinct_support huv
  obtain ⟨j,hj⟩ := short_burst hb ht (neqAt u v)
    ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,h⟩⟩ hd
  intro he
  apply huv
  refine hc.separate (by omega) j u v ?_ he
  exact fun i hn => by_contra fun h => hn (hj i ⟨i.isLt,h⟩)

theorem wide_X (hb : t < b) (ht : b ≤ 2*t) (hk : 2*t < k) (l : ℕ) :
    min l (Fintype.card A ^ (2*t+1-b)) ≤ X A k b t l ∧
    X A k b t l ≤ Fintype.card A ^ (2*t+1-b) := by
  obtain ⟨C,hc⟩ := cyclic_exists (A := A) k (2*t+1-b) (by omega) (by omega)
  refine ⟨X_lower hk (by omega) ht l,X_le ?_⟩
  intro Y f _
  have H := chrom_le (R := conflict f b (2*t)) (synd C)
    (fun _ _ he => wide_separation hc hb hk (fun e => he.1 (congrArg f e)) he.2)
  simpa [chi,Fintype.card_fun] using H

theorem wide_red (hb : t < b) (ht : b ≤ 2*t) (hk : b ≤ k) (f : (Fin k → A) → Y) :
    red f b t ≤ 2*t+1-b := by
  let s := 2*t+1-b
  have hs : 1 ≤ s := by unfold s; omega
  have hn : 2*t < k+s := by unfold s; omega
  obtain ⟨C,hc⟩ := cyclic_exists (A := A) (k+s) s hs (by omega)
  choose p hp using hc.complete hs
  refine red_le (p := p) ?_
  intro u v he
  by_contra hd
  have hx : cat u (p u) ≠ cat v (p v) := by
    obtain ⟨i,hi,h⟩ := distinct_support (show u ≠ v from fun e => he (congrArg f e))
    obtain ⟨hi',h'⟩ := preserve (p := p u) (q := p v) i hi h
    exact fun e => h' (congrFun e _)
  exact wide_separation hc hb hn hx (by omega) ((hp u).trans (hp v).symm)

theorem wide_exact [Nontrivial A] (hb : t < b) (ht : b ≤ 2*t) (hk : b ≤ k) (hl : 2 ≤ l) :
    R A k b t l = 2*t+1-b ∧ 2*t+1-b < N A l b (2*t) := by
  have hn := N_lower (A := A) hl (by omega : 1 ≤ b) (2*t)
  exact ⟨le_antisymm (R_le fun _ f _ => wide_red hb ht hk f)
    (universal_lower (by omega) hk hl t),by omega⟩

theorem wide_drop [Nontrivial A] (hb : t ≤ b) (ht : b < 2*t) (hk : b+1 ≤ k) (hl : 2 ≤ l) :
    R A k (b+1) t l + 1 ≤ R A k b t l ∧
    (t < b → R A k (b+1) t l + 1 = R A k b t l) := by
  have h := (wide_exact (A := A) (by omega : t < b+1) ht hk hl).1
  have := universal_lower (A := A) (by omega : 1 ≤ b) (by omega : b ≤ k) hl t
  refine ⟨by omega,fun he => ?_⟩
  have := (wide_exact (A := A) he ht.le (by omega : b ≤ k) hl).1
  omega

end Wide

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
