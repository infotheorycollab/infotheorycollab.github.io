module
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Limit

@[expose] public section
noncomputable section

/-!
# Binary endpoint circulations

We use the finite-graph and half-space projection infrastructure of
SymbolPairFCCSupport.Flow. Its colors are pairs. Only (b,false) is allowed
here, so the positive-mass letters are exactly the ordered pairs of bits.
Balance against every vertex test function is equivalent to pointwise balance
by SymbolPairFCC.flow_iff. The graph therefore has no extra usable edges.
The envelope argument below specializes that module's projection to the
three different support conditions and the cap on the thermometer mass.
-/

namespace InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
open InfoTheory.PaperProofs.SymbolPairFCC Finset
open scoped Classical

variable {H : ℕ} {α β C : ℝ}

inductive Mode | full | sep | bin deriving DecidableEq
def Therm {H : ℕ} (w : Windows H) : Prop := ∀ i a, w i a = (a,false)
def BinEdge {H : ℕ} (w : Windows H) : Prop := ∀ i, w i true = w i false
def Allowed {H : ℕ} (d : Mode) (w : Windows H) : Prop :=
  (∀ i a, (w i a).2 = false) ∧ (d = .full ∨ BinEdge w ∨ d = .sep ∧ Therm w)
def Restricted {H : ℕ} (d : Mode) (α : ℝ) (m : Flow H) :=
  FeasibleLP α m ∧ (∀ w, ¬Allowed d w → m w = 0) ∧
    value m (fun w => if d = .sep ∧ Therm w then 1 else 0) ≤ α
def Possible (d : Mode) (H : ℕ) (α C : ℝ) :=
  ∃ m : Flow H, Restricted d α m ∧ value m (fun _ => 1) ≤ C
def Cost (d : Mode) (H : ℕ) (α : ℝ) := sInf {C | Possible d H α C}

variable {d : Mode}

theorem lp_poly (d : Mode) (H : ℕ) : Poly (fun α C (m : Flow H) =>
    Restricted d α m ∧ value m (fun _ => 1) ≤ C) := by
  have hs : Poly (fun _ _ (m : Flow H) => ∀ w, ¬Allowed d w → m w = 0) := by
    apply poly_all
    intro w
    refine of_poly (poly_eq (fun v => if ¬Allowed d w ∧ w=v then 1 else 0) (fun _ => 0)) ?_
    intro α C m
    by_cases h : Allowed d w <;> simp [h, apply_ite]
  have ht : Poly (fun α _ (m : Flow H) =>
      value m (fun w => if d = .sep ∧ Therm w then 1 else 0) ≤ α) := by
    refine of_poly (one_form ⟨0,1,0,fun w => if d = .sep ∧ Therm w then -1 else 0⟩) ?_
    intro α C m
    have hh (w : Windows H) :
        ((if d = .sep ∧ Therm w then -1 else 0 : ℚ):ℝ)*m w =
        -(m w*(if d = .sep ∧ Therm w then 1 else 0)) := by
      split <;> simp
    simp only [Form.apply, hh, sum_neg_distrib, value]
    simp [← sub_eq_add_neg]
  refine of_poly (conjunction (poly_flow H) (conjunction hs ht)) ?_
  intro α C m
  unfold Restricted
  tauto

theorem pulse_mass (d : Mode) (H : ℕ) (hα : 0 ≤ α) : Possible d H α (2*(H+1)) := by
  have hp (i : ℕ) : pulse H (i+(H+1)) = pulse H i := by
    funext a
    simp [pulse]
  let m := orbit (pulse H) (H+1) H
  have hm := orbit_balanced (pulse H) (H+1) H hp
  have hs (g : Windows H → ℝ) :
      value (fun w => 2*m w) g = 2*(∑ i ∈ range (H+1), g (window (pulse H) i H)) := by
    rw [← eval_orbit]
    simp only [value, m, mul_sum, mul_assoc]
  refine ⟨fun w => 2*m w, ⟨⟨⟨fun w => mul_nonneg (by norm_num) (hm.1 w), ?_⟩,
    ?_⟩, ?_, ?_⟩, ?_⟩
  · intro g
    have h := hm.2 g
    rw [eval_orbit, eval_orbit] at h
    rw [hs,hs,h]
  · intro h hh ht a b
    rw [hs]
    have he : point (window (pulse H) 0 H) h a b = 1 := by
      simp [point, disagreement, window, pulse, Nat.min_eq_left ht, Nat.mod_eq_of_lt
        (by omega : h < H+1), Nat.ne_of_gt hh]
    have hx := single_le_sum (f := fun i => point (window (pulse H) i H) h a b)
      (fun _ _ => by unfold point disagreement; split <;> norm_num)
      (mem_range.mpr (by omega : 0 < H+1))
    rw [he] at hx
    linarith [mul_nonneg hα (lag_nonneg hh a b)]
  · intro w hw
    have hz (i : ℕ) : window (pulse H) i H ≠ w := by
      rintro rfl
      exact hw ⟨fun _ _ => rfl, Or.inr (Or.inl fun _ => rfl)⟩
    simp [m, orbit, hz]
  · have hn (i : ℕ) : ¬ Therm (window (pulse H) i H) := by
      intro ht
      have h := (ht 0 false).symm.trans (ht 0 true)
      contradiction
    rw [hs]
    simpa [hn] using hα
  · rw [hs]
    simp

theorem mass_relax (h : Possible d H α C) (h' : C ≤ β) : Possible d H α β := by
  obtain ⟨m,hm,he⟩ := h
  exact ⟨m,hm,he.trans h'⟩

theorem envelope (d : Mode) (H : ℕ) :
    ∃ L : Finset (ℚ × ℚ), L.Nonempty ∧ ∀ α ≥ (0:ℝ), ∀ C,
      Possible d H α C ↔ ∀ l ∈ L, (l.1:ℝ)+l.2*α ≤ C := by
  obtain ⟨S,hS⟩ := project_all (lp_poly d H)
  let line := fun f : Form (Windows H) => (-f.intercept / f.scale, -f.slope / f.scale)
  let B := S.filter (fun f => 0 < f.scale)
  have heq (f : Form (Windows H)) (hf : 0 < f.scale) (x z : ℝ) :
      ((line f).1:ℝ) + (line f).2*x ≤ z ↔
      0 ≤ (f.intercept:ℝ)+f.slope*x+f.scale*z := by
    have hp : (0:ℝ) < f.scale := by exact_mod_cast hf
    simp only [line,Rat.cast_div,Rat.cast_neg,div_mul_eq_mul_div,← add_div,div_le_iff₀ hp]
    constructor <;> intro h <;> linarith
  refine ⟨insert (0,0) (B.image line), insert_nonempty _ _, ?_⟩
  intro α hα C
  constructor
  · intro hp l hl
    rcases mem_insert.mp hl with rfl|hl
    · obtain ⟨m,hm,hc⟩ := hp
      simpa using (mass_nonneg m hm.1.1).trans hc
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hl
    obtain ⟨hf,hpos⟩ := mem_filter.mp hf
    exact (heq f hpos α C).mpr ((hS α C).mp hp f hf)
  intro h
  apply (hS α C).mpr
  intro f hf
  by_cases hp : 0 < f.scale
  · exact (heq f hp α C).mp (h _ (mem_insert_of_mem
      (mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,hp⟩,rfl⟩)))
  have hs : (f.scale:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt hp
  let D : ℝ := max (2*(H+1):ℝ) C
  have hd : Possible d H α D := mass_relax (pulse_mass d H hα) (le_max_left _ _)
  have hu := (hS α D).mp hd f hf
  have hc : C ≤ D := le_max_right _ _
  linarith [mul_le_mul_of_nonpos_left hc hs]

theorem cost_attained (d : Mode) (H : ℕ) (hα : 0 ≤ α) :
    ∃ m : Flow H, Restricted d α m ∧ value m (fun _ => 1) = Cost d H α := by
  obtain ⟨S,hs,he⟩ := envelope d H
  let v (l : ℚ × ℚ) := (l.1:ℝ) + l.2*α
  obtain ⟨l,hl,hmax⟩ := exists_max_image S v hs
  have hm := (he α hα (v l)).mpr hmax
  have hmin : IsLeast {C | Possible d H α C} (v l) :=
    ⟨hm,fun C h => (he α hα C).mp h l hl⟩
  obtain ⟨m,hp,hc⟩ := hm
  refine ⟨m,hp,?_⟩
  rw [Cost, hmin.csInf_eq]
  exact le_antisymm hc (hmin.2 (show Possible d H α _ from ⟨m,hp,le_rfl⟩))

theorem cost_le (h : Possible d H α C) : Cost d H α ≤ C := by
  apply csInf_le _ h
  refine ⟨0,?_⟩
  rintro _ ⟨m,hm,hc⟩
  exact (mass_nonneg _ hm.1.1).trans hc

theorem cost_nonneg (d : Mode) (H : ℕ) (hα : 0 ≤ α) : 0 ≤ Cost d H α := by
  obtain ⟨m,hp,he⟩ := cost_attained d H hα
  exact (mass_nonneg _ hp.1.1).trans he.le

theorem cost_convex (d : Mode) (H : ℕ) (hα : 0 ≤ α) (hβ : 0 ≤ β) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Cost d H (r*α+(1-r)*β) ≤ r*Cost d H α + (1-r)*Cost d H β := by
  obtain ⟨S,_,he⟩ := envelope d H
  apply cost_le
  have h1 : 0 ≤ 1-r := by linarith
  apply (he _ (add_nonneg (mul_nonneg hr hα) (mul_nonneg h1 hβ)) _).mpr
  intro l hl
  have hh (x : ℝ) (hx : 0 ≤ x) : (l.1:ℝ)+l.2*x ≤ Cost d H x := by
    obtain ⟨m,hp,hc⟩ := cost_attained d H hx
    exact (he x hx _).mp ⟨m,hp,hc.le⟩ l hl
  linarith only [mul_le_mul_of_nonneg_left (hh α hα) hr,
    mul_le_mul_of_nonneg_left (hh β hβ) h1]


/-- The possible supports form a finite family. Fix one positive orbit for
each realizable support, then bound all their periods simultaneously. -/
def Within (A : Finset (Windows H)) (N : ℕ) := ∃ s : Phase, 0 < N ∧
  (∀ i, s (i+N) = s i) ∧ ∀ i, window s i H ∈ A

theorem periods_bounded (H : ℕ) : ∃ K : ℕ, ∀ m : Flow H, Circulation m →
    (∃ w, 0 < m w) → ∃ N ≤ K, Within (support m) N := by
  let X := {A : Finset (Windows H) // ∃ N, Within A N}
  let len (x : X) := Nat.find x.2
  refine ⟨univ.sup len, fun m hm hp => ?_⟩
  obtain ⟨s,N,hN,hs,hp⟩ := phase_support m hm hp
  let x : X := ⟨support m,N,s,hN,hs,fun i => by simp [support,hp]⟩
  exact ⟨len x,le_sup (f := len) (mem_univ x),Nat.find_spec x.2⟩

def Supported (m : Flow H) (L : Atoms) :=
  ∀ p ∈ L, (∀ i, 0 < m (window p.1 i H)) ∧ ∃ N : ℕ, 0 < N ∧ ∀ i, p.1 (i+N) = p.1 i

theorem orbit_list (m : Flow H) {s : Phase} {N : ℕ}
    (hN : 0 < N) (h : ∀ i, s (i+N) = s i) (hp : ∀ i, 0 < m (window s i H))
    (d : ℝ) (hd : 0 ≤ d) :
    ∃ L : Atoms, Realizes L (fun w => d * orbit s N H w) ∧ Supported m L ∧
      L.length = N := by
  let L : Atoms := (List.range N).map fun k => (fun i => s (k+i),d)
  have he (k i : ℕ) : window (fun j => s (k+j)) i H = window s (k+i) H := by
    funext a
    simp [window, Nat.add_assoc]
  refine ⟨L, ⟨?_,?_⟩,?_,by simp [L]⟩
  · intro p hl
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
    exact hd
  · intro i g
    have hh := shift_sum (N := N) (fun k => g (window s k H))
      (fun k => by rw [window_period h]) i
    have hv : value (fun w => d * orbit s N H w) g = d * value (orbit s N H) g := by
      simp only [value, Finset.mul_sum, mul_assoc]
    rw [hv, eval_orbit, ← hh, Finset.mul_sum]
    simp only [payout,L,List.map_map,Function.comp_def,he]
    have ht : (List.range N).toFinset = range N := by ext; simp
    rw [← ht, List.sum_toFinset _ List.nodup_range]
  · intro p hl
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hl
    exact ⟨fun i => by simpa only [he] using hp (k+i),N,hN,fun i =>
      by simp only [← Nat.add_assoc, h]⟩

theorem uniformly_realized (H : ℕ) :
    ∃ K : ℕ, ∀ m : Flow H, Circulation m →
      ∃ L : Atoms, Realizes L m ∧ L.length ≤ K ∧ Supported m L := by
  obtain ⟨B,hB⟩ := periods_bounded H
  suffices ∀ r, ∀ m : Flow H, Circulation m → (support m).card ≤ r →
      ∃ L : Atoms, Realizes L m ∧ L.length ≤ B*r ∧ Supported m L from
    ⟨B * Fintype.card (Windows H), fun m hm => this _ m hm (card_le_univ _)⟩
  intro r
  induction r with
  | zero =>
    intro m hm hr
    have hz (w : Windows H) : m w = 0 := by
      apply le_antisymm _ (hm.1 w)
      by_contra! hp
      exact (not_lt_of_ge hr) (card_pos.mpr ⟨w,by simp [support,hp]⟩)
    exact ⟨[],⟨by simp,by simp [payout,value,hz]⟩,by simp,by simp [Supported]⟩
  | succ r ih =>
    intro m hm hr
    by_cases hl : (support m).card ≤ r
    · obtain ⟨L,hL,hk,hs⟩ := ih m hm hl
      exact ⟨L,hL,hk.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)),hs⟩
    have h : ∃ w, 0 < m w := by
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (support m).card by omega)
      exact ⟨w,(mem_filter.mp hw).2⟩
    obtain ⟨N,hNB,s,hN,hper,hpos⟩ := hB m hm h
    have hp' (i : ℕ) := (mem_filter.mp (hpos i)).2
    have hn := orbit_balanced s N H hper
    have hp : ∃ w, 0 < orbit s N H w := by
      refine ⟨window s 0 H, ?_⟩
      unfold orbit
      exact sum_pos' (fun _ _ => by split <;> norm_num)
        ⟨0,mem_range.mpr hN,by simp⟩
    have hsub (w : Windows H) (hw : 0 < orbit s N H w) : 0 < m w := by
      by_contra hh
      have hn' (i : ℕ) : window s i H ≠ w := fun e => hh (e ▸ hp' i)
      simp [orbit,hn'] at hw
    obtain ⟨d,hd,hc,hcard⟩ := peel m (orbit s N H) hm hn hp hsub
    obtain ⟨A,⟨hA,eA⟩,sA,nA⟩ := orbit_list m hN hper hp' d hd
    obtain ⟨D,⟨hD,eD⟩,nD,sD⟩ := ih _ hc (by omega)
    refine ⟨A++D, ⟨?_,?_⟩, ?_, ?_⟩
    · intro p hp0
      exact (List.mem_append.mp hp0).elim (hA p) (hD p)
    · intro i g
      have e : payout (A++D) (fun s => g (window s i H)) =
          payout A (fun s => g (window s i H)) + payout D (fun s => g (window s i H)) := by
        simp [payout]
      rw [e,eA,eD,eval_sub]
      simp only [value,mul_sum,mul_assoc]
      ring
    · rw [List.length_append,Nat.mul_succ]; omega
    · intro p hp0
      rcases List.mem_append.mp hp0 with ha|hb
      · exact sA p ha
      obtain ⟨hh,hper'⟩ := sD p hb
      exact ⟨fun i => lt_of_le_of_lt (mul_nonneg hd (hn.1 _)) (sub_pos.mp (hh i)),hper'⟩

end InfoTheory.PaperProofs.HammingWeightFccExactRedundancy
