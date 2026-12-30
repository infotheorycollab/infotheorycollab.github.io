module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Merging
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Biclique
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Projective

/-! All-neighbor constraints, rigidity of neighborhoods, and the hyperplane bound. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Fibers

variable {k r t b m l : ℕ} {A Y : Type}

variable {V : Type} {B : V → V → Prop} {f : V → Fin 5}

/-- Each triple must occur at the specified center. If a pair {a,b} is absent at i,
use the three colors outside {i,a}. Along any i-a edge, i takes b and a avoids b. -/
theorem full_pairs (hr : ∀ v, B v v) (hs : ∀ u v, B u v → B v u)
    (hf : Bounded B f 3) (hχ : 4 ≤ chrom (nearGraph B f))
    (i a b : Fin 5) (hia : i ≠ a) (hib : i ≠ b) (hab : a ≠ b) :
    ∃ u, f u = i ∧ a ∈ observed f (B u) ∧ b ∈ observed f (B u) := by
  by_contra hn
  let C := (univ.erase i).erase a
  have hc : C.card = 3 := by
    unfold C
    rw [card_erase_of_mem (mem_erase.mpr ⟨hia.symm,mem_univ _⟩),
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
  have hmem (x) : x ∈ C ↔ x ≠ a ∧ x ≠ i := by simp [C]
  let D (u : V) := (observed f (B u)).erase (f u)
  have hD (u) : (D u).card ≤ 2 := by
    unfold D
    rw [card_erase_of_mem (mem_observed.mpr ⟨u,hr u,rfl⟩)]
    have := hf u
    omega
  have hchoose (u : V) : ∃ y : ↥C, y.val ∉ D u ∧
      (f u ∈ C → y.val = f u) ∧ (f u = i → a ∈ D u → y.val = b) ∧
      (f u = a → i ∈ D u → y.val ≠ b) := by
    by_cases hu : f u ∈ C
    · obtain ⟨ha,hi⟩ := (hmem _).mp hu
      exact ⟨⟨f u,hu⟩,notMem_erase _ _,fun _ => rfl,fun e => (hi e).elim,fun e => (ha e).elim⟩
    by_cases hx : f u = i ∧ a ∈ D u
    · have hb : b ∉ D u := fun he => hn ⟨u,hx.1,(mem_erase.mp hx.2).2,(mem_erase.mp he).2⟩
      exact ⟨⟨b,(hmem _).mpr ⟨hab.symm,hib.symm⟩⟩,hb,fun e => (hu e).elim,fun _ _ => rfl,
        fun e => (hia (hx.1.symm.trans e)).elim⟩
    by_cases hy : f u = a ∧ i ∈ D u
    · have h1 : (insert b ((D u).erase i)).card < C.card := by
        refine lt_of_le_of_lt (card_insert_le _ _) ?_
        rw [card_erase_of_mem hy.2]
        have := hD u
        omega
      obtain ⟨y,hy',he⟩ := exists_mem_notMem_of_card_lt_card h1
      have hne := ((hmem _).mp hy').2
      exact ⟨⟨y,hy'⟩,fun e => he (mem_insert_of_mem (mem_erase.mpr ⟨hne,e⟩)),
        fun e => (hu e).elim,fun e h => (hx ⟨e,h⟩).elim,fun _ _ e =>
          he (mem_insert.mpr (Or.inl e))⟩
    obtain ⟨y,hy',he⟩ := exists_mem_notMem_of_card_lt_card
      (show (D u).card < C.card by have := hD u; omega)
    exact ⟨⟨y,hy'⟩,he,fun e => (hu e).elim,fun e h => (hx ⟨e,h⟩).elim,fun e h => (hy ⟨e,h⟩).elim⟩
  choose c hp using hchoose
  have hproper (u v : V) (he : nearGraph B f u v) : c u ≠ c v := by
    have hv : f v ∈ D u := mem_erase.mpr ⟨he.2.symm,mem_observed.mpr ⟨v,he.1,rfl⟩⟩
    have hu : f u ∈ D v := mem_erase.mpr ⟨he.2,mem_observed.mpr ⟨u,hs _ _ he.1,rfl⟩⟩
    intro e
    by_cases h1 : f u ∈ C
    · apply (hp v).1; rwa [← e,(hp u).2.1 h1]
    by_cases h2 : f v ∈ C
    · apply (hp u).1; rwa [e,(hp v).2.1 h2]
    rw [hmem] at h1 h2
    have h3 : f u = a ∨ f u = i := by tauto
    have h4 : f v = a ∨ f v = i := by tauto
    rcases h3 with u'|u' <;> rcases h4 with v'|v'
    · exact he.2 (u'.trans v'.symm)
    · apply (hp u).2.2.2 u' (v' ▸ hv)
      rw [e]; exact (hp v).2.2.1 v' (u' ▸ hu)
    · apply (hp v).2.2.2 v' (u' ▸ hu)
      rw [← e]; exact (hp u).2.2.1 u' (v' ▸ hv)
    · exact he.2 (u'.trans v'.symm)
  have h := hχ.trans (chrom_le c hproper)
  rw [Fintype.card_coe,hc] at h
  omega

theorem exact_pair (hr : ∀ v, B v v) (hs : ∀ u v, B u v → B v u)
    (hf : Bounded B f 3) (hχ : 4 ≤ chrom (nearGraph B f))
    (i : Fin 5) (P : Finset (Fin 5)) (hp : P.card = 2) (hi : i ∉ P) :
    ∃ u, f u = i ∧ observed f (B u) = insert i P := by
  obtain ⟨a,b,hab,e⟩ := card_eq_two.mp hp
  obtain ⟨hia,hib⟩ : i ≠ a ∧ i ≠ b := by simpa [e] using hi
  obtain ⟨u,hu,ha,hb⟩ := full_pairs hr hs hf hχ i a b hia hib hab
  refine ⟨u,hu,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · rw [e]
    exact insert_subset (mem_observed.mpr ⟨u,hr u,hu⟩)
      (insert_subset ha (singleton_subset_iff.mpr hb))
  rw [card_insert_of_notMem hi,hp]
  exact hf _

theorem six_members (hr : ∀ v, B v v) (hs : ∀ u v, B u v → B v u)
    (hf : Bounded B f 3) (hχ : 4 ≤ chrom (nearGraph B f)) (i : Fin 5) :
    ∃ S : Finset V, S.card = 6 ∧ ∀ x ∈ S, f x = i := by
  let T := powersetCard 2 (univ.erase i)
  have h1 (p : ↥T) : ∃ u, f u = i ∧ observed f (B u) = insert i p.val := by
    obtain ⟨hs',hc⟩ := mem_powersetCard.mp p.property
    exact exact_pair hr hs hf hχ i _ hc (fun hi => (mem_erase.mp (hs' hi)).1 rfl)
  choose g hg using h1
  have he (p : ↥T) : (observed f (B (g p))).erase i = p.val := by
    rw [(hg p).2,erase_insert (by
      intro hi
      exact (mem_erase.mp ((mem_powersetCard.mp p.property).1 hi)).1 rfl)]
  have hi : Function.Injective g := by
    intro p q h
    apply Subtype.ext
    rw [← he p,← he q,h]
  refine ⟨univ.image g,?_,?_⟩
  · rw [card_image_of_injective _ hi,card_univ,Fintype.card_coe]
    unfold T
    rw [card_powersetCard,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    decide
  intro x hx
  obtain ⟨p,_,rfl⟩ := mem_image.mp hx
  exact (hg p).1

theorem no_inclusion {H : V → V → Prop} (hr : ∀ v, H v v) (hs : ∀ u v, H u v → H v u)
    (ht : ∀ u v, (∀ w, H u w → H v w) → u = v)
    (hf : Bounded (squareGraph H) f 3) (hχ : 4 ≤ chrom (nearGraph (squareGraph H) f))
    (i : Fin 5) (x : V) : ∃ v, f v = i ∧ ¬ H x v := by
  by_contra! hall
  have h1 (u) : squareGraph H u u := ⟨u,hr u,hr u⟩
  have h2 (u v) (h : squareGraph H u v) : squareGraph H v u :=
    let ⟨w,hu,hv⟩ := h; ⟨w,hv,hu⟩
  obtain ⟨S,hS,he⟩ := six_members h1 h2 hf hχ i
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < S.card by omega)
  let R := observed f (squareGraph H x)
  have hi : i ∈ R := mem_observed.mpr ⟨u,⟨u,hall _ (he u hu),hr u⟩,he u hu⟩
  have hm : 2 ≤ (univ \ R).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have h : R.card ≤ 3 := hf x
    omega
  obtain ⟨P,hp,hp'⟩ := exists_subset_card_eq hm
  have hP (a) (ha : a ∈ P) : a ∉ R := (mem_sdiff.mp (hp ha)).2
  obtain ⟨v,hv,hh⟩ := exact_pair h1 h2 hf hχ i P hp' (fun h => hP i h hi)
  have hxv := hall v hv
  have he' : v = x := by
    apply ht
    intro w hw
    have hR : f w ∈ R := mem_observed.mpr ⟨w,⟨v,hxv,hs _ _ hw⟩,rfl⟩
    have hv' : f w ∈ observed f (squareGraph H v) := mem_observed.mpr ⟨w,⟨w,hw,hr w⟩,rfl⟩
    rw [hh] at hv'
    exact hall w ((mem_insert.mp hv').resolve_right fun h => hP _ h hR)
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < P.card by omega)
  apply hP _ ha
  unfold R
  rw [← he',hh]
  exact mem_insert_of_mem ha

theorem hamming_square (t : ℕ) (u v : Fin k → A) :
    squareGraph (fun x y => dist 1 x y ≤ t) u v ↔ dist 1 u v ≤ 2*t := by
  constructor
  · rintro ⟨w,h1,h2⟩
    have h3 := dist_triangle 1 u w v
    rw [dist_symm 1 w v] at h3
    omega
  intro h
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq (min_le_right t (dif u v).card)
  let w (i) := if i ∈ S then v i else u i
  have h1 : dif u w = S := by
    ext i; rw [mem_dif]
    by_cases hi : i ∈ S
    · simp [w,hi,mem_dif.mp (hS hi)]
    simp [w,hi]
  have h2 : dif v w = dif u v \ S := by ext i; by_cases hi : i ∈ S <;> simp [mem_dif,w,hi,ne_comm]
  refine ⟨w,?_,?_⟩
  · dsimp only; rw [← hdif,h1,hc]; exact min_le_left _ _
  dsimp only; rw [← hdif,h2,card_sdiff_of_subset hS,hc,hdif]
  omega

theorem hamming_inclusion [Nontrivial A] (hk : t < k) (u v : Fin k → A)
    (h : ∀ w, dist 1 u w ≤ t → dist 1 v w ≤ t) : u = v := by
  by_contra hn
  have h1 := h u (by simp [refl_dist])
  have h2 : 0 < dist 1 v u := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    rw [← hdif]; exact card_pos.mpr ⟨i,mem_dif.mpr hi.symm⟩
  let D := dif v u
  have hd : D.card = dist 1 v u := hdif _ _
  have he : t+1-D.card ≤ (univ \ D).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    omega
  obtain ⟨S,hS,hc⟩ := exists_subset_card_eq he
  have hne (i) (hi : i ∈ S) : v i = u i := by
    by_contra hn
    exact (mem_sdiff.mp (hS hi)).2 (mem_dif.mpr hn)
  choose a ha using fun i => exists_ne (u i)
  let w (i) := if i ∈ S then a i else u i
  have h3 : dif u w = S := by ext i; by_cases hi : i ∈ S <;> simp [mem_dif,w,hi,(ha i).symm]
  have h4 : dif v w = D ∪ S := by
    ext i
    by_cases hi : i ∈ S
    · simp [w,hi,mem_dif,hne i hi,(ha i).symm]
    · simp [w,D,hi,mem_dif]
  have h5 := h w (by rw [← hdif,h3]; omega)
  have h6 : Disjoint D S := disjoint_left.mpr fun _ hD hi => (mem_sdiff.mp (hS hi)).2 hD
  rw [← hdif,h4,card_union_of_disjoint h6] at h5
  omega

variable {d n : ℕ}

def circle (u v : Fin n) :=
  min (u.val-v.val+(v.val-u.val)) (n-(u.val-v.val+(v.val-u.val)))

theorem circle_witness (hn : 2*t+2 ≤ n) (u v : Fin n) (hne : u ≠ v)
    (h : circle u v ≤ t) : ∃ w, circle u w ≤ t ∧ t < circle v w := by
  unfold circle at h ⊢
  rcases le_total u.val v.val with hle|hle
  · by_cases h1 : v.val-u.val ≤ t
    · by_cases h2 : t+1 ≤ v.val
      · exact ⟨⟨v.val-(t+1),by omega⟩,by simp only; omega⟩
      exact ⟨⟨n+v.val-(t+1),by omega⟩,by simp only; omega⟩
    exact ⟨⟨v.val+t+1-n,by omega⟩,by simp only; omega⟩
  · by_cases h1 : u.val-v.val ≤ t
    · by_cases h2 : v.val+t+1 < n
      · exact ⟨⟨v.val+t+1,h2⟩,by simp only; omega⟩
      exact ⟨⟨v.val+t+1-n,by omega⟩,by simp only; omega⟩
    exact ⟨⟨n+v.val-(t+1),by omega⟩,by simp only; omega⟩

def torus (u v : Fin d → Fin n) := ∑ i, circle (u i) (v i)

theorem torus_inclusion (hn : 2*t+2 ≤ n) (u v : Fin d → Fin n)
    (h : ∀ w, torus u w ≤ t → torus v w ≤ t) : u = v := by
  by_contra hne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have h1 := h u (by simp [torus,circle])
  have h2 : circle (u i) (v i) ≤ t := by
    rw [show circle (u i) (v i) = circle (v i) (u i) by unfold circle; rw [Nat.add_comm]]
    exact (single_le_sum (f := fun j => circle (v j) (u j)) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans h1
  obtain ⟨z,hz,hz'⟩ := circle_witness hn _ _ hi h2
  let w := Function.update u i z
  have h3 : torus u w ≤ t := by
    rw [torus,sum_eq_single i]
    · simpa [w] using hz
    · intro j _ hji; simp [w,hji,circle]
    · simp
  have h4 := (single_le_sum (f := fun j => circle (v j) (w j))
    (fun _ _ => Nat.zero_le _) (mem_univ i)).trans (h _ h3)
  exact hz'.not_ge (by simpa [w] using h4)

end Fibers

section Rigidity

variable {k r t b m l : ℕ} {A Y : Type}

variable [Fintype A]

omit [Fintype A] in
theorem agree_one {u v : Fin (2*t+1) → A} (i : Fin (2*t+1)) (h : u i = v i) :
    dist 1 u v ≤ 2*t := by
  rw [ham_card]
  have h1 : (univ.filter fun j => u j ≠ v j) ⊆ univ.erase i := by
    intro j hj
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    rintro rfl
    exact (mem_filter.mp hj).2 h
  have h2 := card_le_card h1
  rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h2
  omega

theorem hyperplane {f : (Fin (2*t+1) → A) → Y} (ht : 1 ≤ t)
    (hf : Local f 1 t 3) : (univ.image f).card ≤ 3 := by
  by_contra! h
  let i₀ : Fin (2*t+1) := ⟨0,by omega⟩
  let i₁ : Fin (2*t+1) := ⟨1,by omega⟩
  let i₂ : Fin (2*t+1) := ⟨2,by omega⟩
  have he (u v : Fin (2*t+1) → A) (i j : Fin (2*t+1)) (hij : i ≠ j)
      (hi : i₂ ≠ i) (hj : i₂ ≠ j) (huv : u i = v i) : f u = f v := by
    by_contra hn
    obtain ⟨a,ha,ha'⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (card_le_two (a := f u) (b := f v)) (by omega : 2 < (univ.image f).card))
    obtain ⟨w,_,rfl⟩ := mem_image.mp ha
    obtain ⟨a,ha,ha''⟩ := exists_mem_notMem_of_card_lt_card
      (lt_of_le_of_lt (card_le_three (a := f w) (b := f u) (c := f v)) h)
    obtain ⟨z,_,rfl⟩ := mem_image.mp ha
    let x (a : Fin (2*t+1)) := if a = i then u i else if a = j then w j else z a
    have hm (y) (a) (e : x a = y a) : f y ∈ (ball x 1 (2*t)).image f :=
      mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,agree_one a e⟩)
    have hs : ({f z,f w,f u,f v} : Finset Y) ⊆ (ball x 1 (2*t)).image f :=
      insert_subset (hm z i₂ (by simp [x,hi,hj])) (insert_subset
        (hm w j (by simp [x,hij.symm])) (insert_subset (hm u i (by simp [x]))
        (singleton_subset_iff.mpr (hm v i (by simp [x,huv])))))
    have h4 := (card_le_card hs).trans (hf x)
    rw [card_insert_of_notMem ha'',card_insert_of_notMem ha',card_insert_of_notMem
      (by simpa using hn : f u ∉ ({f v} : Finset Y)),card_singleton] at h4
    omega
  have hall (u v : Fin (2*t+1) → A) : f u = f v := by
    let w (i : Fin (2*t+1)) := if i = i₀ then u i else v i
    have h1 : i₀ ≠ i₁ := by simp [i₀,i₁]
    have h2 : i₂ ≠ i₀ := by simp [i₂,i₀]
    have h3 : i₂ ≠ i₁ := by simp [i₂,i₁]
    exact (he u w i₀ i₁ h1 h2 h3 (by simp [w])).trans
      (he w v i₁ i₀ h1.symm h3 h2 (by simp [w,h1.symm]))
  have hs : (univ.image f).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha c hc
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hc
    exact hall u v
  omega

variable [Nontrivial A]

theorem three_lower (ht : 1 ≤ t) (hk : 2 ≤ k) : 3 ≤ X A k 1 t 3 := by
  have hq : 2 ≤ Fintype.card A := Fintype.one_lt_card
  have h := (multi_burst (A := A) (by decide : 1 ≤ 1) k t 3).1
  rw [Nat.div_one] at h
  refine le_trans (le_min le_rfl ?_) h
  have h1 : range 2 ⊆ range (t+1) := range_mono (by omega)
  refine le_trans ?_ (sum_le_sum_of_subset h1)
  have h2 := Nat.mul_le_mul hk (by omega : 1 ≤ Fintype.card A-1)
  simp [sum_range_succ]; omega

theorem hyperplane_exact (ht : 1 ≤ t) :
    X A (2*t+1) 1 t 3 = 3 ∧
    (Fintype.card A = 2 → R A (2*t+1) 1 t 3 = 3*t) ∧
    (3 ≤ Fintype.card A → R A (2*t+1) 1 t 3 = 2*t) := by
  have h : X A (2*t+1) 1 t 3 ≤ 3 :=
    X_le fun _ f hf => (chi_range f 1 t).trans (hyperplane ht hf)
  refine ⟨le_antisymm h (three_lower ht (by omega)),fun hq =>
    (binary_exact hq (by omega) ht le_rfl (by decide) (h.trans (by decide))).1,fun hq => ?_⟩
  simpa using exact_of_chi (by decide : 1 ≤ 1) (by omega) (by omega) (by decide) (h.trans hq)

end Rigidity

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
