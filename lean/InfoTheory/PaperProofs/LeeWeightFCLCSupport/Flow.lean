module
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Interval
public import InfoTheory.PaperProofs.SymbolPairFCCSupport.Flow
public import InfoTheory.PaperProofs.LeeWeightFCLCSupport.Transforms

/-! Endpoint circulations and nonlinear separable constraints. -/
@[expose] public section
noncomputable section

/-! ## Flow -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

/- The circulation arguments specialize the de Bruijn proof of SymbolPairFCC
to the Lee alphabet and use its rational half-space elimination directly. -/
open InfoTheory.PaperProofs.SymbolPairFCC (Form Poly poly_all poly_eq of_poly one_form conjunction)
abbrev Letter (q : ℕ) := Bool → ZMod q
abbrev Phase (q : ℕ) := ℕ → Letter q
abbrev Windows (q H : ℕ) := Fin (H+1) → Letter q
abbrev Flow (q H : ℕ) := Windows q H → ℝ
abbrev Atoms (q : ℕ) := List (Phase q × ℝ)
variable {H : ℕ}

def src (w : Windows q H) : Fin H → (Letter q) := fun a => w a.castSucc
def dst (w : Windows q H) : Fin H → (Letter q) := fun a => w a.succ
def window (s : (Phase q)) (i H : ℕ) : Windows q H := fun a => s (i+a.val)

def value (m : Flow q H) (g : Windows q H → ℝ) : ℝ := ∑ w, m w * g w
def Balanced (m : Flow q H) :=
  ∀ g : (Fin H → (Letter q)) → ℝ, value m (g ∘ src) = value m (g ∘ dst)
def Circulation (m : Flow q H) := (∀ w, 0 ≤ m w) ∧ Balanced m
def disagreement (a b : ZMod q) : ℝ := lee (a-b)
def point (w : Windows q H) (h : ℕ) (a b : Bool) :=
  disagreement (w 0 a) (w ⟨min h H, by omega⟩ b)
def FeasibleLP (α : ℝ) (m : Flow q H) :=
  Circulation m ∧ ∀ h, 1 ≤ h → h ≤ H → ∀ a b : Bool,
    2 - α*lag h a b ≤ value m (fun w => point w h a b)

def payout (L : (Atoms q)) (f : (Phase q) → ℝ) :=
  (L.map fun p => p.2 * f p.1).sum
def Realizes (L : (Atoms q)) (m : Flow q H) :=
  (∀ p ∈ L, 0 ≤ p.2) ∧
    ∀ i : ℕ, ∀ g : Windows q H → ℝ, payout L (fun s => g (window s i H)) = value m g

theorem flow_iff (m : Flow q H) :
    Balanced m ↔ ∀ v, (∑ w, if src w = v then m w else 0) =
      ∑ w, if dst w = v then m w else 0 := by
  constructor
  · intro h v
    simpa [value] using h (fun u => if u=v then 1 else 0)
  intro h g
  have group (f : Windows q H → Fin H → (Letter q)) :
      value m (g ∘ f) = ∑ v, (∑ w, if f w=v then m w else 0)*g v := by
    simp only [value, Function.comp_apply, Finset.sum_mul, ite_mul, zero_mul]
    rw [sum_comm (s := univ) (t := univ) (f := fun v w => if f w=v then m w*g v else 0)]
    simp
  rw [group src, group dst]
  simp only [h]

def orbit (s : (Phase q)) (N H : ℕ) : Flow q H :=
  fun w => ∑ a ∈ range N, if window s a H = w then 1 else 0

theorem eval_orbit (s : (Phase q)) (N : ℕ) (g : Windows q H → ℝ) :
    value (orbit s N H) g = ∑ a ∈ range N, g (window s a H) := by
  unfold value orbit
  simp only [Finset.sum_mul]
  rw [sum_comm]
  simp

omit [NeZero q] in
theorem window_period {s : (Phase q)} {N : ℕ} (h : ∀ i, s (i+N)=s i) (i H : ℕ) :
    window s (i+N) H = window s i H := by
  funext a
  unfold window
  rw [Nat.add_right_comm, h]

omit [NeZero q] in
theorem window_succ (s : (Phase q)) (i H : ℕ) :
    src (window s (i+1) H) = dst (window s i H) := by
  funext a
  simp only [src, dst, window, Fin.val_castSucc, Fin.val_succ]
  rw [show i+1+a.val = i+(a.val+1) by omega]

theorem orbit_balanced (s : (Phase q)) (N H : ℕ) (h : ∀ i, s (i+N)=s i) :
    Circulation (orbit s N H) := by
  constructor
  · intro w
    unfold orbit
    exact sum_nonneg fun _ _ => by split <;> norm_num
  intro g
  rw [eval_orbit, eval_orbit]
  have hh := shift_sum (N := N) (fun i => g (src (window s i H)))
    (fun i => by rw [window_period h]) 1
  simpa only [Function.comp_apply, window_succ] using hh.symm

theorem phase_support (m : Flow q H) (hm : Circulation m) (h : ∃ w, 0 < m w) :
    ∃ s : (Phase q), ∃ N : ℕ, 0 < N ∧ (∀ i, s (i+N)=s i) ∧
      ∀ i, 0 < m (window s i H) := by
  classical
  let E := {w : Windows q H // 0 < m w}
  have next (e : E) : ∃ d : E, src d.val = dst e.val := by
    by_contra hn
    have hz (w : Windows q H) : (if src w = dst e.val then m w else 0) = 0 := by
      split
      · exact le_antisymm (le_of_not_gt (fun hw => hn ⟨⟨w,hw⟩,by assumption⟩)) (hm.1 w)
      · rfl
    have he := (flow_iff m).mp hm.2 (dst e.val)
    simp only [hz, sum_const_zero] at he
    have hg := single_le_sum (f := fun w => if dst w=dst e.val then m w else 0)
      (fun w _ => by split; exact hm.1 w; exact le_rfl) (mem_univ e.val)
    rw [← he, ite_eq_left rfl] at hg
    exact e.property.not_ge hg
  choose step hs using next
  obtain ⟨w,hw⟩ := h
  let e (n : ℕ) : E := Nat.rec (motive := fun _ => E) ⟨w,hw⟩ (fun _ u => step u) n
  have succ (n : ℕ) : e (n+1) = step (e n) := rfl
  have recur : ∃ a b : ℕ, a < b ∧ e a = e b := by
    obtain ⟨a,b,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite e
    rcases lt_or_gt_of_ne hne with hab|hab
    · exact ⟨a,b,hab,he⟩
    · exact ⟨b,a,hab,he.symm⟩
  obtain ⟨a,b,hab,he⟩ := recur
  have hper (i : ℕ) : e (b+i) = e (a+i) := by
    induction i with
    | zero => exact he.symm
    | succ i ih => rw [Nat.add_succ, Nat.add_succ, succ, succ, ih]
  let s : (Phase q) := fun i => (e (a+i)).val 0
  refine ⟨s,b-a,by omega,?_,?_⟩
  · intro i
    unfold s
    rw [show a+(i+(b-a)) = b+i by omega, hper]
  intro i
  suffices window s i H = (e (a+i)).val by rw [this]; exact (e (a+i)).property
  funext j
  have hh (n d : ℕ) (hd : d ≤ H) :
      (e (n+d)).val 0 = (e n).val ⟨d,by omega⟩ := by
    induction d generalizing n with
    | zero => rfl
    | succ d ih =>
      have hv := congrFun (hs (e n)) ⟨d,by omega⟩
      rw [show n+(d+1) = n+1+d by omega, ih (n+1) (by omega), succ]
      exact hv
  unfold window s
  rw [← Nat.add_assoc]
  exact hh (a+i) j.val (by omega)

theorem eval_sub (m n : Flow q H) (d : ℝ) (g : Windows q H → ℝ) :
    value (fun w => m w-d*n w) g = value m g - d * value n g := by
  simp only [value, sub_mul, sum_sub_distrib, mul_sum, mul_assoc]

def support (m : Flow q H) := univ.filter (fun w => 0 < m w)

theorem peel (m n : Flow q H) (hm : Circulation m) (hn : Circulation n)
    (hp : ∃ w, 0 < n w) (hsub : ∀ w, 0 < n w → 0 < m w) :
    ∃ d : ℝ, 0 ≤ d ∧ Circulation (fun w => m w-d*n w) ∧
      (support (fun w => m w-d*n w)).card < (support m).card := by
  obtain ⟨w,hw⟩ := hp
  have hex : (support n).Nonempty := ⟨w, by simp [support, hw]⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image (support n) (fun w => m w / n w) hex
  have hu' : 0 < n u := (mem_filter.mp hu).2
  let d := m u / n u
  have hd : 0 ≤ d := div_nonneg (hm.1 _) hu'.le
  refine ⟨d, hd, ⟨?_,?_⟩, ?_⟩
  · intro v
    by_cases hv : 0 < n v
    · exact sub_nonneg.mpr ((le_div_iff₀ hv).mp (hmin v (by simp [support,hv])))
    · dsimp only
      rw [le_antisymm (not_lt.mp hv) (hn.1 _), mul_zero, sub_zero]
      exact hm.1 _
  · intro g
    rw [eval_sub, eval_sub, hm.2 g, hn.2 g]
  · apply Finset.card_lt_card
    refine ⟨?_, ?_⟩
    · intro v hv
      simp only [support, mem_filter, mem_univ, true_and] at *
      exact lt_of_le_of_lt (mul_nonneg hd (hn.1 v)) (sub_pos.mp hv)
    · intro hle
      have h := hle (show u ∈ support m by simp [support,hsub u hu'])
      simp [support,d,div_mul_cancel₀ _ hu'.ne'] at h

theorem poly_flow (H : ℕ) : Poly (fun α C (m : Flow q H) =>
    FeasibleLP α m ∧ value m (fun _ => 1) ≤ C) := by
  have hn : Poly (fun _ _ (m : Flow q H) => ∀ w, 0 ≤ m w) := by
    apply poly_all
    intro w
    refine of_poly (one_form ⟨0,0,0,fun v => if w=v then 1 else 0⟩) ?_
    intro α C m
    simp [Form.apply, apply_ite]
  have hb : Poly (fun _ _ (m : Flow q H) => Balanced m) := by
    refine of_poly (poly_all (J := Fin H → (Letter q)) (fun v =>
      poly_eq (fun w : Windows q H => if src w=v then 1 else 0)
        (fun w => if dst w=v then 1 else 0))) ?_
    intro α C m
    simp [flow_iff, apply_ite]
  have he : Poly (fun α _ (m : Flow q H) => ∀ i : Fin H, ∀ a b,
      2-α*lag (i.val+1) a b ≤ value m (fun w => point w (i.val+1) a b)) := by
    apply poly_all
    intro i
    apply poly_all
    intro a
    apply poly_all
    intro b
    let f : Form (Windows q H) :=
      ⟨-2, (i.val:ℚ)+1+bit b-bit a, 0, fun w =>
        lee (w 0 a-w ⟨min (i.val+1) H,by omega⟩ b)⟩
    refine of_poly (one_form f) ?_
    intro α C m
    have hw (w : Windows q H) : (f.weight w:ℝ)*m w = m w*point w (i.val+1) a b := by
      simp [f, point, disagreement, mul_comm]
    simp only [Form.apply,hw,value,lag]
    simp [f]
    constructor <;> intro h <;> linarith
  have hc : Poly (fun _ C (m : Flow q H) => value m (fun _ => 1) ≤ C) := by
    refine of_poly (one_form ⟨0,0,1,fun _ => -1⟩) ?_
    intro α C m
    simp [Form.apply, value]
  refine of_poly (conjunction (conjunction (conjunction hn hb) he) hc) ?_
  intro α C m
  dsimp only [FeasibleLP, Circulation]
  apply and_congr_left'
  apply and_congr_right'
  constructor
  · intro h n h1 h2 a b
    have h0 := h ⟨n-1,by omega⟩ a b
    simpa only [Nat.sub_add_cancel h1] using h0
  · exact fun h i => h _ (by omega) (by omega)

theorem mass_nonneg (m : Flow q H) (hm : Circulation m) :
    0 ≤ value m (fun _ => 1) := by
  exact sum_nonneg fun w _ => mul_nonneg (hm.1 w) zero_le_one


end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## LP -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]

/- Adapted from the binary endpoint circulation method.
A thermometer column has endpoints zero and h, so a mass λ represents
q_th = hλ. Bin edges carry the remaining mass. -/
open InfoTheory.PaperProofs.SymbolPairFCC (Form Poly poly_all poly_eq of_poly one_form conjunction project_all)
variable {H : ℕ} {α β C : ℝ} (hq : 2 ≤ q)
def pulse (q H : ℕ) : Phase q := fun i _ => if i%(H+1) = 0 then 1 else 0
def tap (q : ℕ) (a : Bool) : ZMod q := if a then half q else 0
include hq in
omit [NeZero q] in
theorem tap_ne : tap q false ≠ tap q true := by
  have hp : half q < q := by unfold half; omega
  intro h
  have hh := congrArg ZMod.val h
  simp [tap,ZMod.val_natCast_of_lt hp] at hh
  unfold half at hh; omega

def Therm {H : ℕ} (w : Windows q H) : Prop := ∀ i a, w i a = tap q a
def BinEdge {H : ℕ} (w : Windows q H) : Prop := ∀ i, w i true = w i false
def Allowed {H : ℕ} (d : Mode) (w : Windows q H) : Prop :=
  (d = .wt ∨ BinEdge w ∨ d = .sep ∧ Therm w)
def Restricted {H : ℕ} (d : Mode) (α : ℝ) (m : Flow q H) :=
  FeasibleLP α m ∧ (∀ w, ¬Allowed d w → m w = 0) ∧
    value m (fun w => if d = .sep ∧ Therm w then ↑(half q) else 0) ≤ α
def Possible (q : ℕ) [NeZero q] (d : Mode) (H : ℕ) (α C : ℝ) :=
  ∃ m : Flow q H, Restricted d α m ∧ value m (fun _ => 1) ≤ C
def Cost (q : ℕ) [NeZero q] (d : Mode) (H : ℕ) (α : ℝ) := sInf {C | Possible q d H α C}

variable {d : Mode}

theorem lp_poly (d : Mode) (H : ℕ) : Poly (fun α C (m : Flow q H) =>
    Restricted d α m ∧ value m (fun _ => 1) ≤ C) := by
  have hs : Poly (fun _ _ (m : Flow q H) => ∀ w, ¬Allowed d w → m w = 0) := by
    apply poly_all
    intro w
    refine of_poly (poly_eq (fun v => if ¬Allowed d w ∧ w=v then 1 else 0) (fun _ => 0)) ?_
    intro α C m
    by_cases h : Allowed d w <;> simp [h, apply_ite]
  have ht : Poly (fun α _ (m : Flow q H) =>
      value m (fun w => if d = .sep ∧ Therm w then ↑(half q) else 0) ≤ α) := by
    refine of_poly (one_form ⟨0,1,0,fun w => if d = .sep ∧ Therm w then -(half q : ℚ) else 0⟩) ?_
    intro α C m
    have hh (w : Windows q H) :
        ((if d = .sep ∧ Therm w then -(half q : ℚ) else 0 : ℚ):ℝ)*m w =
        -(m w*(if d = .sep ∧ Therm w then ↑(half q) else 0)) := by
      split <;> simp [mul_comm]
    simp only [Form.apply, hh, sum_neg_distrib, value]
    simp [← sub_eq_add_neg]
  refine of_poly (conjunction (poly_flow (q := q) H) (conjunction hs ht)) ?_
  intro α C m
  unfold Restricted
  tauto

include hq in
theorem pulse_mass (d : Mode) (H : ℕ) (hα : 0 ≤ α) : Possible q d H α (2*(H+1)) := by
  have hp (i : ℕ) : pulse q H (i+(H+1)) = pulse q H i := by
    funext a
    simp [pulse]
  let m := orbit (pulse q H) (H+1) H
  have hm := orbit_balanced (pulse q H) (H+1) H hp
  have hs (g : Windows q H → ℝ) :
      value (fun w => 2*m w) g = 2*(∑ i ∈ range (H+1), g (window (pulse q H) i H)) := by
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
    have he : point (window (pulse q H) 0 H) h a b = 1 := by
      simp [point, disagreement, window, pulse, Nat.min_eq_left ht, Nat.mod_eq_of_lt
        (by omega : h < H+1), Nat.ne_of_gt hh, lee, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < q)]
      omega
    have hx := single_le_sum (f := fun i => point (window (pulse q H) i H) h a b)
      (fun _ _ => by unfold point disagreement; positivity)
      (mem_range.mpr (by omega : 0 < H+1))
    rw [he] at hx
    linarith [mul_nonneg hα (lag_nonneg hh a b)]
  · intro w hw
    have hz (i : ℕ) : window (pulse q H) i H ≠ w := by
      rintro rfl
      exact hw (Or.inr (Or.inl fun _ => rfl))
    simp [m, orbit, hz]
  · have hn (i : ℕ) : ¬ Therm (window (pulse q H) i H) := by
      intro ht
      have h := (ht 0 false).symm.trans (ht 0 true)
      exact tap_ne hq h
    rw [hs]
    simpa [hn] using hα
  · rw [hs]
    simp

theorem mass_relax (h : Possible q d H α C) (h' : C ≤ β) : Possible q d H α β := by
  obtain ⟨m,hm,he⟩ := h
  exact ⟨m,hm,he.trans h'⟩

include hq in
theorem envelope (d : Mode) (H : ℕ) :
    ∃ L : Finset (ℚ × ℚ), L.Nonempty ∧ ∀ α ≥ (0:ℝ), ∀ C,
      Possible q d H α C ↔ ∀ l ∈ L, (l.1:ℝ)+l.2*α ≤ C := by
  obtain ⟨S,hS⟩ := project_all (lp_poly (q := q) d H)
  let line := fun f : Form (Windows q H) => (-f.intercept / f.scale, -f.slope / f.scale)
  let B := S.filter (fun f => 0 < f.scale)
  have heq (f : Form (Windows q H)) (hf : 0 < f.scale) (x z : ℝ) :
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
  have hd : Possible q d H α D := mass_relax (pulse_mass hq d H hα) (le_max_left _ _)
  have hu := (hS α D).mp hd f hf
  have hc : C ≤ D := le_max_right _ _
  linarith [mul_le_mul_of_nonpos_left hc hs]

include hq in
theorem cost_attained (d : Mode) (H : ℕ) (hα : 0 ≤ α) :
    ∃ m : Flow q H, Restricted d α m ∧ value m (fun _ => 1) = Cost q d H α := by
  obtain ⟨S,hs,he⟩ := envelope hq d H
  let v (l : ℚ × ℚ) := (l.1:ℝ) + l.2*α
  obtain ⟨l,hl,hmax⟩ := exists_max_image S v hs
  have hm := (he α hα (v l)).mpr hmax
  have hmin : IsLeast {C | Possible q d H α C} (v l) :=
    ⟨hm,fun C h => (he α hα C).mp h l hl⟩
  obtain ⟨m,hp,hc⟩ := hm
  refine ⟨m,hp,?_⟩
  rw [Cost, hmin.csInf_eq]
  exact le_antisymm hc (hmin.2 (show Possible q d H α _ from ⟨m,hp,le_rfl⟩))

theorem cost_le (h : Possible q d H α C) : Cost q d H α ≤ C := by
  apply csInf_le _ h
  refine ⟨0,?_⟩
  rintro _ ⟨m,hm,hc⟩
  exact (mass_nonneg _ hm.1.1).trans hc

include hq in
theorem cost_nonneg (d : Mode) (H : ℕ) (hα : 0 ≤ α) : 0 ≤ Cost q d H α := by
  obtain ⟨m,hp,he⟩ := cost_attained hq d H hα
  exact (mass_nonneg _ hp.1.1).trans he.le

include hq in
theorem cost_convex (d : Mode) (H : ℕ) (hα : 0 ≤ α) (hβ : 0 ≤ β) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1) :
    Cost q d H (r*α+(1-r)*β) ≤ r*Cost q d H α + (1-r)*Cost q d H β := by
  obtain ⟨S,_,he⟩ := envelope hq d H
  apply cost_le
  have h1 : 0 ≤ 1-r := by linarith
  apply (he _ (add_nonneg (mul_nonneg hr hα) (mul_nonneg h1 hβ)) _).mpr
  intro l hl
  have hh (x : ℝ) (hx : 0 ≤ x) : (l.1:ℝ)+l.2*x ≤ Cost q d H x := by
    obtain ⟨m,hp,hc⟩ := cost_attained hq d H hx
    exact (he x hx _).mp ⟨m,hp,hc.le⟩ l hl
  linarith only [mul_le_mul_of_nonneg_left (hh α hα) hr,
    mul_le_mul_of_nonneg_left (hh β hβ) h1]


/-- The possible supports form a finite family. Fix one positive orbit for
each realizable support, then bound all their periods simultaneously. -/
def Within (A : Finset (Windows q H)) (N : ℕ) := ∃ s : (Phase q), 0 < N ∧
  (∀ i, s (i+N) = s i) ∧ ∀ i, window s i H ∈ A

theorem periods_bounded (H : ℕ) : ∃ K : ℕ, ∀ m : Flow q H, Circulation m →
    (∃ w, 0 < m w) → ∃ N ≤ K, Within (support m) N := by
  let X := {A : Finset (Windows q H) // ∃ N, Within A N}
  let len (x : X) := Nat.find x.2
  refine ⟨univ.sup len, fun m hm hp => ?_⟩
  obtain ⟨s,N,hN,hs,hp⟩ := phase_support m hm hp
  let x : X := ⟨support m,N,s,hN,hs,fun i => by simp [support,hp]⟩
  exact ⟨len x,le_sup (f := len) (mem_univ x),Nat.find_spec x.2⟩

def Supported (m : Flow q H) (L : (Atoms q)) :=
  ∀ p ∈ L, (∀ i, 0 < m (window p.1 i H)) ∧ ∃ N : ℕ, 0 < N ∧ ∀ i, p.1 (i+N) = p.1 i

theorem orbit_list (m : Flow q H) {s : (Phase q)} {N : ℕ}
    (hN : 0 < N) (h : ∀ i, s (i+N) = s i) (hp : ∀ i, 0 < m (window s i H))
    (d : ℝ) (hd : 0 ≤ d) :
    ∃ L : (Atoms q), Realizes L (fun w => d * orbit s N H w) ∧ Supported m L ∧
      L.length = N := by
  let L : (Atoms q) := (List.range N).map fun k => (fun i => s (k+i),d)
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
    ∃ K : ℕ, ∀ m : Flow q H, Circulation m →
      ∃ L : (Atoms q), Realizes L m ∧ L.length ≤ K ∧ Supported m L := by
  obtain ⟨B,hB⟩ := periods_bounded (q := q) H
  suffices ∀ r, ∀ m : Flow q H, Circulation m → (support m).card ≤ r →
      ∃ L : (Atoms q), Realizes L m ∧ L.length ≤ B*r ∧ Supported m L from
    ⟨B * Fintype.card (Windows q H), fun m hm => this _ m hm (card_le_univ _)⟩
  intro r
  induction r with
  | zero =>
    intro m hm hr
    have hz (w : Windows q H) : m w = 0 := by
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
    have hsub (w : Windows q H) (hw : 0 < orbit s N H w) : 0 < m w := by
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


end InfoTheory.PaperProofs.LeeWeightFCLC.LP

/-! ## Endpoint -/
namespace InfoTheory.PaperProofs.LeeWeightFCLC.LP
open Finset
open scoped Classical
open InfoTheory.PaperProofs.SymbolPairFCC (bit lag lag_nonneg shift_sum)
variable {q : ℕ} [NeZero q]
def mismatch (s : (Phase q)) (i j : ℕ) (a b : Bool) :=
  disagreement (s i a) (s j b)

theorem orbit_closed (s : (Phase q)) (N H : ℕ) (h : ∀ i < H, s (N+i)=s i) :
    Circulation (orbit s N H) := by
  constructor
  · intro w
    unfold orbit
    exact sum_nonneg fun _ _ => by split <;> norm_num
  intro g
  rw [eval_orbit,eval_orbit]
  have he : src (window s N H) = src (window s 0 H) := by
    funext a
    simp only [src,window,Fin.val_castSucc,Nat.zero_add,h _ a.isLt]
  have hs := sum_range_succ' (fun i => g (src (window s i H))) N
  rw [sum_range_succ,he] at hs
  simp only [window_succ] at hs
  exact add_right_cancel hs

def states (q H R : ℕ) [NeZero q] := Fintype.card (Fin H → Fin R → (Letter q))

theorem return_time (H R : ℕ) (S : ℕ → (Phase q)) :
    ∃ u N, 0 < N ∧ u+N ≤ states q H R ∧
      ∀ j < R, ∀ i < H, S j (u+(N+i)) = S j (u+i) := by
  let f (x : Fin (states q H R + 1)) : Fin H → Fin R → (Letter q) :=
    fun i j => S j.val (x.val+i.val)
  have h : ∃ a b, a < b ∧ f a = f b := by
    obtain ⟨a,b,hn,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [states])
    rcases lt_or_gt_of_ne hn with hab|hab
    · exact ⟨a,b,hab,he⟩
    · exact ⟨b,a,hab,he.symm⟩
  obtain ⟨a,b,hab,he⟩ := h
  refine ⟨a.val,b.val-a.val,by omega,by omega,?_⟩
  intro j hj i hi
  rw [show a.val+(b.val-a.val+i)=b.val+i by omega]
  exact congrFun (congrFun he.symm ⟨i,hi⟩) ⟨j,hj⟩

variable {d : Mode} {H r T t u v : ℕ} {α : ℝ}

def indicator (d : Mode) (w : Windows q H) : ℝ :=
  if d = .sep ∧ Therm w then ↑(half q) else 0

def Observed (H : ℕ) (d : Mode) (α : ℝ) (t : ℕ) (S : Fin r → (Phase q)) (u : Fin r → ℝ) : Prop :=
  (∀ j, 0 ≤ u j) ∧
  (∀ j i, Allowed d (window (S j) i H)) ∧
  (∀ i, (∑ j, u j * indicator d (window (S j) i H)) ≤ α*t) ∧
    ∀ i h, 1 ≤ h → h ≤ H → ∀ a b,
    (2 - α * lag h a b) * t ≤ ∑ j, u j * mismatch (S j) i (i+h) a b

theorem obs_cost (ht : 0 < t) {S : Fin r → (Phase q)} {u : Fin r → ℝ} (hs : Observed H d α t S u) :
    Cost q d H α ≤ (∑ j, u j)/t := by
  obtain ⟨hu,hs⟩ := hs
  let S' (j : ℕ) := if hj : j < r then S ⟨j,hj⟩ else pulse q H
  obtain ⟨b₀,N,hN,_,hr⟩ := return_time H r S'
  let O (j : Fin r) := orbit (fun i => S j (b₀+i)) N H
  have ho (j : Fin r) : Circulation (O j) := by
    apply orbit_closed
    intro i hi
    simpa [S', j.isLt] using hr j j.isLt i hi
  let m : Flow q H := fun w => (∑ j, u j * O j w) / N / t
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have eval (g : Windows q H → ℝ) :
      value m g = (∑ j, u j * value (O j) g) / N / t := by
    simp only [value,m,div_mul_eq_mul_div,sum_div,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  have ev (g : Windows q H → ℝ) :
      value m g = (∑ i ∈ range N, ∑ j, u j * g (window (S j) (b₀+i) H)) / N / t := by
    have hw (j : Fin r) (i : ℕ) :
        window (fun a => S j (b₀+a)) i H = window (S j) (b₀+i) H := by
      funext a
      simp [window,Nat.add_assoc]
    simp only [eval, O, eval_orbit, hw,mul_sum]
    rw [sum_comm]
  refine cost_le ⟨m, ⟨⟨⟨?_,?_⟩,?_⟩,?_,?_⟩,?_⟩
  · exact fun w => div_nonneg (div_nonneg (sum_nonneg fun j _ => mul_nonneg (hu j) ((ho j).1 w)) hn.le) ht'.le
  · intro g
    rw [eval,eval]
    exact congrArg (fun x : ℝ => x / N / t) (sum_congr rfl fun j _ => congrArg (u j * ·) ((ho j).2 g))
  · intro h hh hh' a b
    rw [ev, le_div_iff₀ ht', le_div_iff₀ hn]
    calc
      _ = ∑ _i ∈ range N, (2-α*lag h a b)*t := by simp [mul_comm]
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        simpa only [point,window,Fin.val_zero,Nat.add_zero,Nat.min_eq_left hh',
          mismatch] using hs.2.2 (b₀+i) h hh hh' a b
  · intro w hw
    have hz (j : Fin r) (i : ℕ) :
        window (fun a => S j (b₀+a)) i H ≠ w := by
      have hx : window (fun a => S j (b₀+a)) i H = window (S j) (b₀+i) H := by
        funext a; simp [window,Nat.add_assoc]
      rw [hx]
      exact fun he => hw (he ▸ hs.1 j (b₀+i))
    simp [m,O,orbit,hz]
  · change value m (indicator d) ≤ α
    rw [ev,div_le_iff₀ ht',div_le_iff₀ hn]
    exact (sum_le_sum (s := range N) (fun i _ => hs.2.1 (b₀+i))).trans (by simp [mul_comm])
  · rw [ev]
    simp [mul_div_cancel_left₀ _ hn.ne']

def readBit (f : ℕ → Bool → Word q r) (j : Fin r) : (Phase q) :=
  fun i a => f i a j

omit [NeZero q] in
theorem read_sum (f : ℕ → Bool → Word q r) (i k : ℕ) (a b : Bool) :
    (∑ j, mismatch (readBit f j) i k a b) =
      (leeDist (f i a) (f k b) : ℝ) := by
  rw [leeDist, Nat.cast_sum]

  rfl

omit [NeZero q] in
theorem indicator_zero (hq : 2 ≤ q) (d : Mode) {w : Windows q H} (hb : BinEdge w) :
    indicator d w = 0 := by
  have hn : ¬Therm w := by
    intro h
    have := hb 0
    rw [h,h] at this
    exact tap_ne hq this.symm
  simp [indicator,hn]

def endpoint (T i : ℕ) (a : Bool) := T*i + bit a*(T-1)

theorem ep_div (hT : 0 < T) (i : ℕ) (a : Bool) : endpoint T i a / T = i := by
  unfold endpoint
  rw [Nat.mul_add_div hT,Nat.div_eq_of_lt (by cases a <;> simp [bit] <;> omega),add_zero]

theorem ep_res (hT : 0 < T) (i : ℕ) (a : Bool) :
    endpoint T i a % T = bit a*(T-1) := by
  unfold endpoint
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt (by cases a <;> simp [bit] <;> omega)]

theorem ep_gap (hT : 0 < T) {h : ℕ} (hh : 1 ≤ h) (i : ℕ) (a b : Bool) :
    gap (endpoint T i a) (endpoint T (i+h) b) ≤ T*(h+bit b-bit a)+1 := by
  have hx := Nat.mul_le_mul_left T hh
  unfold endpoint gap
  rw [Nat.mul_sub T,Nat.mul_add,Nat.mul_add]
  cases a <;> cases b <;> simp [bit] at * <;> omega

theorem lag_credit (ha : (T:ℝ) ≤ α*t) {h : ℕ} (hh : 1 ≤ h) (a b : Bool) {D : ℕ}
    (hg : 2*t ≤ T*(h+bit b-bit a)+D) :
    (2-α*lag h a b)*t ≤ (D:ℝ) := by
  have he : lag h a b = ((h+bit b-bit a : ℕ) : ℝ) := by
    unfold lag
    rw [Nat.cast_sub (by cases a <;> simp [bit]; omega), Nat.cast_add]
  rw [he]
  have hc : 2*(t:ℝ) ≤ T*((h+bit b-bit a : ℕ):ℝ)+D := by exact_mod_cast hg
  linarith only [hc,mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) (h+bit b-bit a))]

theorem chain_cost (H : ℕ) (ht : 0 < t) (hT : 0 < T) (ha : (T:ℝ) ≤ α*t)
    (hd : d = .wt ∨ d = .bin) (p : ℕ → Word q r) (hp : Chain T t p)
    (hb : d = .bin → ∀ x y, x/T = y/T → p x = p y) :
    Cost q d H α ≤ (r:ℝ) / t := by
  let f (i : ℕ) (a : Bool) := p (endpoint T i a)
  have hn : d ≠ .sep := by rcases hd with rfl|rfl <;> simp
  have e : (r:ℝ) = ∑ _ : Fin r, (1:ℝ) := by simp
  rw [e]
  apply obs_cost ht (S := readBit f)
  refine ⟨by simp,?_,?_,?_⟩
  · intro j i
    refine hd.imp_right (fun h => Or.inl ?_)
    intro k
    simp only [window,readBit,f]
    rw [hb h (endpoint T (i+k.val) true) (endpoint T (i+k.val) false) (by rw [ep_div hT,ep_div hT])]
  · intro i
    have hx : 0 ≤ α*t := (Nat.cast_nonneg _).trans ha
    simpa [indicator,hn] using hx
  · intro i h hh _ a b
    simp only [one_mul,read_sum]
    have hx := hp (endpoint T i a) (endpoint T (i+h) b) (by rw [ep_div hT,ep_div hT]; omega)
    apply lag_credit ha hh
    unfold f
    have := ep_gap hT hh i a b
    omega


theorem tap_gap (a b : Bool) :
    lee (tap q a - tap q b) = if a=b then 0 else half q := by
  have h := lee_nat (q := q) (x := 0) (y := half q) (by omega) le_rfl
  simp [gap] at h
  have g := lee_nat (q := q) (x := half q) (y := 0) le_rfl (by omega)
  simp [gap] at g
  have l : lee (0 : ZMod q) = 0 := by simp [lee]
  cases a <;> cases b <;> simp [tap, h, g, l]

theorem sep_cost (hq : 2 ≤ q) (H : ℕ) (ht : 0 < t) (ha : (T:ℝ) ≤ α*t)
    (p : ℕ → Word q v) (hp : SepBound T t u p) :
    Cost q .sep H α ≤ ((u+v:ℕ):ℝ)/t := by
  let n := min (u*half q) (T-1)
  let f (i : ℕ) (_ : Bool) := p i
  let S : Fin (v+1) → Phase q := Fin.cons (fun _ => tap q) (readBit f)
  let W : Fin (v+1) → ℝ := Fin.cons ((n : ℝ)/half q) (fun _ => 1)
  have hhq : (0:ℝ) < half q := by exact_mod_cast (show 0 < half q by unfold half; omega)
  have obs : Observed H .sep α t S W := by
    refine ⟨?_,?_,?_,?_⟩
    · intro j
      refine Fin.cases ?_ (fun k => ?_) j <;> simp [W]; positivity
    · intro j i
      refine Fin.cases ?_ (fun k => ?_) j
      · simp only [S,Fin.cons_zero]
        exact Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)
      · simp only [S,Fin.cons_succ]
        exact Or.inr (Or.inl fun _ => rfl)
    · intro i
      have hb (j : Fin v) : BinEdge (window (readBit f j) i H) := fun _ => rfl
      have hx : indicator .sep (window (fun _ => tap q) i H) = half q := by
        have : Therm (window (fun _ => tap q) i H) := fun _ _ => rfl
        simp [indicator,this]
      rw [Fin.sum_univ_succ]
      simp only [S,W,Fin.cons_zero,Fin.cons_succ,hx,indicator_zero hq _ (hb _),
        div_mul_cancel₀ _ hhq.ne',mul_zero,sum_const_zero,add_zero]
      exact (show (n:ℝ) ≤ T by exact_mod_cast (show n ≤ T by unfold n; omega)).trans ha
    · intro i h hh _ a b
      rw [Fin.sum_univ_succ]
      simp only [S,W,Fin.cons_zero,Fin.cons_succ,one_mul,read_sum]
      have hw : ((n:ℝ)/half q) * mismatch (fun _ => tap q) i (i+h) a b =
          ((if a=b then 0 else n : ℕ):ℝ) := by
        unfold mismatch disagreement
        rw [tap_gap]
        split <;> simp [div_mul_cancel₀ _ hhq.ne']
      rw [hw,← Nat.cast_add]
      apply lag_credit ha hh
      have hg := hp i (i+h) (by omega)
      rw [Nat.add_sub_cancel_left] at hg
      rw [Nat.mul_sub T,Nat.mul_add T]
      unfold f n
      cases a <;> cases b <;> simp [bit] <;> omega
  refine (obs_cost ht obs).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  rw [Fin.sum_univ_succ]
  simp only [W,Fin.cons_zero,Fin.cons_succ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,Nat.cast_add]
  exact add_le_add_left ((div_le_iff₀ hhq).mpr (by exact_mod_cast (min_le_left (u*half q) (T-1)))) _

theorem code_lower (hq : 2 ≤ q) (d : Mode) (H : ℕ) (ht : 0 < t) (hT : 0 < T)
    (ha : (T:ℝ) ≤ α*t) : (t:ℝ)*Cost q d H α ≤ red d q T t := by
  rw [mul_comm, ← le_div_iff₀ (Nat.cast_pos.mpr ht)]
  generalize he : red d q T t = r
  have hf : Feasible d q T t r := he ▸ (red_spec hq hT).1
  cases d with
  | wt =>
    obtain ⟨p,_,hp⟩ := hf
    exact chain_cost H ht hT ha (.inl rfl) p hp (by simp)
  | bin =>
    obtain ⟨_,⟨p,rfl⟩,hp⟩ := hf
    exact chain_cost H ht hT ha (.inr rfl) _ hp (fun _ _ _ h => congrArg p h)
  | sep =>
    obtain ⟨u,v,rfl,p,hp⟩ := (sep_iff hT).mp hf
    exact sep_cost hq H ht ha p hp

end InfoTheory.PaperProofs.LeeWeightFCLC.LP
