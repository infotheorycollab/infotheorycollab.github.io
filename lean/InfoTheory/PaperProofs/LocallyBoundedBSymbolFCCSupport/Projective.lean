module
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Hamming
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Growth
public import InfoTheory.PaperProofs.LocallyBoundedBSymbolFCCSupport.Shift

/-! Plotkin counting, Hamming cliques, and the projective lower bound. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
open Finset
open scoped Classical

section Plotkin

variable {k r t b m l : ℕ} {A Y : Type}

variable {n : ℕ}

theorem four_symbols {V : Type} [Fintype V] [Fintype A] [DecidableEq A] (hv : Fintype.card V = 8)
    (hq : Fintype.card A = 4) (c : V → A) :
    ∑ x, ∑ y, (if c x ≠ c y then 1 else 0 : ℕ) ≤ 48 := by
  let F (a : A) := univ.filter fun i => c i = a
  have hmaps' : ((univ : Finset V) : Set V).MapsTo c ((univ : Finset A) : Set A) := by
    intro i _; exact mem_univ _
  have hcard : ∑ a, (F a).card = 8 := (card_eq_sum_card_fiberwise hmaps').symm.trans
    (card_univ.trans hv)
  have H (a : A) : (∑ x ∈ F a, ∑ y, (if c x ≠ c y then 1 else 0 : ℕ)) ≤
      4*(F a).card + 4 := by
    have e (x : V) (h : x ∈ F a) :
        (∑ y, (if c x ≠ c y then 1 else 0 : ℕ)) = 8-(F a).card := by
      rw [(mem_filter.mp h).2,← card_filter]
      have h1 := card_filter_add_card_filter_not (s := univ) (fun y => c y = a)
      rw [card_univ,hv] at h1
      unfold F
      rw [show (univ.filter fun y => a ≠ c y) = (univ.filter fun y => ¬c y = a) by
        ext; simp [ne_comm]]
      omega
    rw [sum_congr rfl e,sum_const,smul_eq_mul]
    have hle : (F a).card ≤ 8 := (card_le_univ _).trans_eq hv
    have h : (F a).card * 8 = (F a).card*(8-(F a).card) + (F a).card*(F a).card :=
      by rw [← Nat.mul_add,Nat.sub_add_cancel hle]
    have hs : 4*(F a).card ≤ (F a).card*(F a).card + 4 := by
      by_cases he : (F a).card ≤ 3
      · rcases (by omega : (F a).card = 0 ∨ (F a).card = 1 ∨ (F a).card = 2 ∨ (F a).card = 3) with h0|h0|h0|h0 <;> rw [h0] <;> decide
      exact (Nat.mul_le_mul_right _ (by omega : 4 ≤ (F a).card)).trans (Nat.le_add_right _ _)
    omega
  rw [← sum_fiberwise_of_maps_to hmaps']
  refine (sum_le_sum (fun a _ => H a)).trans ?_
  rw [sum_add_distrib,← mul_sum,hcard]
  simp [hq]

def readTwo (hn : 2 ≤ n) (u : Fin n → A) (i : ℕ) (a : Fin 2) :=
  u ⟨(i+a.val)%n,Nat.mod_lt _ (by omega)⟩

theorem pair_sum (hn : 2 ≤ n) (u v : Fin n → A) :
    dist 2 u v = ∑ i ∈ range n,
      (if readTwo hn u i ≠ readTwo hn v i then 1 else 0 : ℕ) := by
  unfold dist
  rw [← card_filter]
  congr 1
  ext i
  by_cases hi : i < n
  · rw [mem_filter,mem_range,and_iff_right hi]
    exact (read_iff u v ⟨i,hi⟩ hn).trans Function.ne_iff.symm
  · simp [mem_starts,hi]

theorem plotkin_length {V : Type} [Fintype V] [Fintype A] (hv : Fintype.card V = 8)
    (hq : Fintype.card A = 2) (hn : 2 ≤ n) (c : V → Fin n → A)
    (h : ∀ x y, x ≠ y → 7 ≤ dist 2 (c x) (c y)) : 9 ≤ n := by
  have h1 (x : V) : 49 ≤ ∑ y, dist 2 (c x) (c y) := by
    have hs := sum_le_sum (s := univ.erase x) (fun y hy => h x y (mem_erase.mp hy).1.symm)
    rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,hv] at hs
    rw [← add_sum_erase _ _ (mem_univ x)]
    exact le_trans hs (Nat.le_add_left _ _)
  have h2 : 392 ≤ ∑ x, ∑ y, dist 2 (c x) (c y) := by
    simpa [hv] using sum_le_sum (s := univ) (fun x _ => h1 x)
  simp_rw [pair_sum hn] at h2
  have e (x : V) :
      (∑ y, ∑ i ∈ range n,
        (if readTwo hn (c x) i ≠ readTwo hn (c y) i then 1 else 0 : ℕ)) =
      ∑ i ∈ range n, ∑ y,
        (if readTwo hn (c x) i ≠ readTwo hn (c y) i then 1 else 0 : ℕ) := sum_comm
  simp_rw [e] at h2
  rw [sum_comm] at h2
  have h3 := h2.trans (sum_le_sum fun i _ =>
    four_symbols (A := Fin 2 → A) hv (by simp [hq]) (fun x => readTwo hn (c x) i))
  rw [sum_const,card_range,smul_eq_mul] at h3
  omega

theorem eight_lower [Fintype A] (hq : Fintype.card A = 2) :
    6 ≤ R A 3 2 3 8 := by
  let f := (id : (Fin 3 → A) → (Fin 3 → A))
  have hc : Fintype.card (Fin 3 → A) = 8 := by simp [hq]
  refine le_trans ?_ (red_le_R (by decide) (local_of_card f 2 3 hc.le))
  obtain ⟨p,hp⟩ := red_attain (by decide : 1 ≤ 2) f 3
  have h := plotkin_length hc hq (by omega : 2 ≤ 3 + red f 2 3) (fun u => cat u (p u)) hp
  omega

end Plotkin

section Spheres

variable {k r t b m l : ℕ} {A Y : Type}

variable [Fintype A]

def sphere (u : Fin k → A) (i : ℕ) := univ.filter fun v => dist 1 u v = i

/- Adapt the support-fiber count of InfoTheory.Known.Coding to the cyclic metric
at width one and to arbitrary alphabets. -/
theorem sphere_count {n : ℕ} (x : Fin n → A) (i : ℕ) :
    (sphere x i).card = n.choose i * (Fintype.card A - 1) ^ i := by
  classical
  let D : (Fin n → A) → Finset (Fin n) := fun y => Finset.univ.filter (fun j => x j ≠ y j)
  have hmaps : ((sphere x i : Finset (Fin n → A)) : Set (Fin n → A)).MapsTo D
      (Finset.powersetCard i (Finset.univ : Finset (Fin n))) := by
    intro y hy
    simp only [sphere, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    rw [ham_card] at hy
    exact ⟨Finset.subset_univ _, hy⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfib : ∀ S ∈ Finset.powersetCard i (Finset.univ : Finset (Fin n)),
      ((sphere x i).filter (fun y => D y = S)).card = (Fintype.card A - 1) ^ i := by
    intro S hS
    rw [Finset.mem_powersetCard] at hS
    have heq : (sphere x i).filter (fun y => D y = S) =
        Fintype.piFinset (fun j => if j ∈ S then Finset.univ.erase (x j) else {x j}) := by
      ext y
      simp only [sphere, Finset.mem_filter, Finset.mem_univ, true_and,
        Fintype.mem_piFinset]
      constructor
      · rintro ⟨-, hD⟩ j
        have hj : j ∈ S ↔ x j ≠ y j := by rw [← hD]; simp [D]
        split_ifs with h
        · simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          exact fun e => (hj.mp h) e.symm
        · simp only [Finset.mem_singleton]
          by_contra e
          exact h (hj.mpr (Ne.symm e))
      · intro hy
        have hD : D y = S := by
          ext j
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and]
          have := hy j
          split_ifs at this with h
          · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at this
            exact ⟨fun _ => h, fun _ e => this e.symm⟩
          · simp only [Finset.mem_singleton] at this
            exact ⟨fun e => absurd this.symm e, fun e => absurd e h⟩
        refine ⟨?_, hD⟩
        rw [ham_card]
        show (D y).card = i
        rw [hD, hS.2]
    rw [heq, Fintype.card_piFinset]
    have hc : ∀ j, (if j ∈ S then Finset.univ.erase (x j) else ({x j} : Finset A)).card =
        if j ∈ S then Fintype.card A - 1 else 1 := by
      intro j
      split_ifs
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      · rfl
    simp_rw [hc]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const, hS.2]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **Ball size**: `|B(x,r)| = ∑_{i ≤ r} (n choose i)(q-1)^i`, independent of the centre. -/
theorem ball_count {n : ℕ} (x : Fin n → A) (r : ℕ) :
    (ball x 1 r).card = ∑ i ∈ Finset.range (r + 1), n.choose i * (Fintype.card A - 1) ^ i := by
  classical
  have hmaps : ((ball x 1 r : Finset (Fin n → A)) : Set (Fin n → A)).MapsTo
      (dist 1 x) (Finset.range (r + 1)) := by
    intro y hy
    simp only [ball, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and] at hy
    rw [Finset.mem_coe, Finset.mem_range]; omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← sphere_count x i]
  congr 1
  ext y
  simp only [ball, sphere, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_range] at hi ⊢
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by omega, h⟩

theorem radius_one (u : Fin k → A) :
    (ball u 1 1).card = 1 + (Fintype.card A-1)*k := by
  rw [ball_count]
  simp [sum_range_succ,mul_comm]

omit [Fintype A] in
theorem hamming_upper (b : ℕ) (u v : Fin k → A) :
    dist b u v ≤ dist 1 u v * b := by
  unfold dist
  rw [spacing,one_starts]
  calc
    _ ≤ ∑ _ ∈ supp k (neqAt u v), b := sum_le_sum (fun _ _ => min_le_right _ _)
    _ = _ := by simp

end Spheres

section Clique

variable {k r t b m l : ℕ} {A Y : Type}

variable [Fintype A]

theorem label_set {S : Finset (Fin k → A)} (hs : S.Nonempty)
    (hl : S.card ≤ l) (b t : ℕ) :
    ∃ (Y : Type) (f : (Fin k → A) → Y), Local f b t l ∧ Set.InjOn f ↑S := by
  obtain ⟨x,hx⟩ := hs
  let f (u : Fin k → A) : ↥S := if h : u ∈ S then ⟨u,h⟩ else ⟨x,hx⟩
  refine ⟨_,f,local_of_card f b t (by simpa),?_⟩
  intro u hu v hv e
  change u ∈ S at hu
  change v ∈ S at hv
  simpa [f,hu,hv] using e

theorem clique_lower [Nontrivial A] {S : Finset (Fin k → A)} (hb : 1 ≤ b)
    (hm : ∀ u ∈ S, ∀ v ∈ S, dist b u v ≤ 2*t)
    (hp : ∀ r (z : Fin r → A), ∀ u ∈ S, ∀ v ∈ S, dist b (cat u z) (cat v z) ≤ 2*t)
    (l : ℕ) : min l S.card ≤ X A k b t l ∧ min l S.card ≤ Fintype.card A^R A k b t l := by
  obtain ⟨T,hT,e⟩ := exists_subset_card_eq (min_le_right l S.card)
  by_cases h : T.Nonempty
  case neg => rw [← e,not_nonempty_iff_eq_empty.mp h,card_empty]; exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  obtain ⟨Y,f,hf,hi⟩ := label_set h (e.le.trans (min_le_left _ _)) b t
  rw [← e]
  constructor
  · obtain ⟨c,hc⟩ := chi_attain f b t
    refine le_trans ?_ (chi_le_X hf)
    have H : Set.InjOn c ↑T := by
      intro u hu v hv eq
      by_contra hn
      exact hc u v (mt (hi hu hv) hn) (hm u (hT hu) v (hT hv)) eq
    rw [← card_image_of_injOn H]
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  · obtain ⟨p,he⟩ := red_attain hb f t
    have H : Set.InjOn p ↑T := by
      intro u hu v hv eq
      by_contra hn
      have hd := he u v (mt (hi hu hv) hn)
      rw [eq] at hd
      exact (Nat.not_succ_le_self _) (hd.trans (hp _ _ u (hT hu) v (hT hv)))
    rw [← card_image_of_injOn H]
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_fun,Fintype.card_fin]
    exact Nat.pow_le_pow_right Fintype.card_pos (red_le_R hb hf)

omit [Fintype A] in
theorem near_pair {u v x : Fin k → A} (hu : dist 1 x u ≤ t/b) (hv : dist 1 x v ≤ t/b) :
    dist 1 u v * b ≤ 2*t := by
  have h := dist_triangle 1 u x v
  rw [dist_symm 1 u x] at h
  apply le_trans (Nat.mul_le_mul_right b (h.trans (Nat.add_le_add hu hv)))
  rw [Nat.add_mul]
  have := Nat.div_mul_le_self t b
  omega

variable [Nontrivial A]

theorem multi_burst (hb : 1 ≤ b) (k t l : ℕ) :
    let M := min l (∑ i ∈ range (t/b+1), k.choose i * (Fintype.card A - 1)^i)
    M ≤ X A k b t l ∧ M ≤ Fintype.card A^R A k b t l := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let x (_ : Fin k) := a
  dsimp only
  rw [← ball_count x]
  apply clique_lower hb
  · intro u hu v hv
    exact (hamming_upper b u v).trans (near_pair (mem_filter.mp hu).2 (mem_filter.mp hv).2)
  · intro r z u hu v hv
    refine (hamming_upper b _ _).trans ?_
    rw [hcat,refl_dist,add_zero]
    exact near_pair (mem_filter.mp hu).2 (mem_filter.mp hv).2

theorem multi_log (hb : 1 ≤ b) (k t l : ℕ) (hl : 2 ≤ l) :
    Real.logb (Fintype.card A) (min l (∑ i ∈ range (t/b+1), k.choose i *
      (Fintype.card A - 1)^i) : ℕ) ≤ R A k b t l := by
  have h := (multi_burst (A := A) hb k t l).2
  refine log_pow_nat Fintype.one_lt_card ?_ (Nat.cast_le.mpr h)
  apply Nat.cast_pos.mpr
  apply lt_min (by omega)
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,by simp,by simp⟩

end Clique

section Projective

variable {k r t b m l : ℕ} {A Y : Type}

variable {q n : ℕ}
def projectivePoints (q j : ℕ) := (q^j - 1)/(q-1)
def threshold (q t k : ℕ) := sInf {j | t+1 ≤ j ∧ k+j ≤ projectivePoints q j}

theorem projective_iff (hq : 2 ≤ q) :
    n ≤ projectivePoints q r ↔ 1+(q-1)*n ≤ q^r := by
  rw [projectivePoints,Nat.le_div_iff_mul_le (by omega : 0 < q-1),Nat.mul_comm]
  have : 0 < q^r := by positivity
  omega

theorem projective_mono (hq : 2 ≤ q) (h : k+r ≤ projectivePoints q r) (hn : r ≤ n) :
    k+n ≤ projectivePoints q n := by
  rw [projective_iff hq] at *
  induction n,hn using Nat.le_induction with
  | base => exact h
  | succ n _ ih =>
    rw [← Nat.add_assoc,Nat.mul_add,Nat.mul_one,pow_succ]
    have h1 : q^n * q = q^n + (q-1) * q^n := by
      conv => lhs; rhs; rw [show q = 1+(q-1) by omega]
      ring
    have h2 : q-1 ≤ (q-1)*q^n := Nat.le_mul_of_pos_right _ (by positivity)
    omega

variable [Fintype A]

theorem projective_count {x : Fin k → A} {f : (Fin k → A) → Y}
    {p : (Fin k → A) → Fin r → A} (hp : Code f t t p)
    (hi : Set.InjOn f ↑(ball x 1 1)) :
    1+(Fintype.card A-1)*(k+r) ≤ Fintype.card A^r := by
  let S := (ball x 1 1).erase x
  have hdist (u v) (hu : u ∈ ball x 1 1) (hv : v ∈ ball x 1 1)
      (hne : u ≠ v) : 2 < dist 1 u v + dist 1 (p u) (p v) := by
    have h := (hp u v (mt (hi hu hv) hne)).trans (hamming_upper t _ _)
    rw [hcat] at h
    by_contra! hle
    have := Nat.mul_le_mul_right t hle
    omega
  have hinj : Set.InjOn p ↑S := by
    intro u hu v hv e
    by_contra hne
    have h1 := (mem_erase.mp hu).2
    have h2 := (mem_erase.mp hv).2
    have h := hdist u v h1 h2 hne
    rw [e,refl_dist] at h
    have ha := dist_triangle 1 u x v
    rw [dist_symm 1 u x] at ha
    have := (mem_filter.mp h1).2
    have := (mem_filter.mp h2).2
    omega
  have hx : x ∈ ball x 1 1 := mem_filter.mpr ⟨mem_univ _,by simp [refl_dist]⟩
  have hd : Disjoint (S.image p) (ball (p x) 1 1) := by
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨hne,hu⟩ := mem_erase.mp hu
    have h := hdist x u hx hu hne.symm
    have := (mem_filter.mp hu).2
    have := (mem_filter.mp hz').2
    omega
  have h := card_le_univ (S.image p ∪ ball (p x) 1 1)
  rw [card_union_of_disjoint hd,card_image_of_injOn hinj,radius_one,Fintype.card_fun,Fintype.card_fin] at h
  unfold S at h
  rw [card_erase_of_mem hx,radius_one] at h
  rw [Nat.mul_add]
  omega

theorem projective_lower [Nontrivial A] (ht : 1 ≤ t) (hk : t ≤ k)
    (hl : 1+(Fintype.card A-1)*k ≤ l) :
    threshold (Fintype.card A) t k ≤ R A k t t l ∧
    k+R A k t t l ≤ projectivePoints (Fintype.card A) (R A k t t l) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty A)
  let x (_ : Fin k) := a
  have hx : x ∈ ball x 1 1 := mem_filter.mpr ⟨mem_univ _,by simp [refl_dist]⟩
  obtain ⟨Y,f,hf,hi⟩ := label_set ⟨x,hx⟩ ((radius_one x).le.trans hl) t t
  obtain ⟨p,hp⟩ := red_attain ht f t
  have hq : 2 ≤ Fintype.card A := Fintype.one_lt_card
  have h := projective_mono hq ((projective_iff hq).mpr (projective_count hp hi)) (red_le_R ht hf)
  have hl' : 2 ≤ l := by
    have := Nat.mul_le_mul (by omega : 1 ≤ Fintype.card A-1) (ht.trans hk)
    omega
  have h1 := universal_lower (A := A) ht hk hl' t
  exact ⟨Nat.sInf_le ⟨by omega,h⟩,h⟩

end Projective

end InfoTheory.PaperProofs.LocallyBoundedBSymbolFCC
