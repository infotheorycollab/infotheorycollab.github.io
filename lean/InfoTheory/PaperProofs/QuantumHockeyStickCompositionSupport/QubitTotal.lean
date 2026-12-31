module
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.QubitCost
public import InfoTheory.PaperProofs.QuantumHockeyStickCompositionSupport.QubitPrivacy

@[expose] public section
/-! Structural certificate for a qubit experiment, retaining a positive pure component when present. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {X Y : Experiment Bit} {g t d δ : ℝ}

/-- The Boolean marks a guaranteed positive-weight pure branch of cost below one. -/
inductive Mixture (g : ℝ) : Experiment Bit → ℝ → Bool → Prop
  | rr : ∀ {X : Experiment Bit}, Admissible X g 0 → Mixture g X 0 false
  | pair : ∀ {X : Experiment Bit} {d : ℝ}, 0 ≤ d → d ≤ 1 → Rays X (overlap g d) →
      Mixture g X d (decide (d < 1))
  | blend : ∀ {X Y : Experiment Bit} {x y a : ℝ} {i j k : Bool}, Mixture g X x i → Mixture g Y y j → 0 < a → a ≤ 1 →
      (k = true → i = true ∨ (a < 1 ∧ j = true)) →
      Mixture g (mixPair X Y a) (a*x+(1-a)*y) k

def stretch (g δ : ℝ) := (g+δ)/(1-δ)

def Certificate (g δ : ℝ) (X : Experiment Bit) :=
  ∃ d i, Mixture g X d i ∧ d ≤ δ ∧
    (i=true ∨ d<δ ∨ δ=0 ∨ Admissible X (stretch g δ) 0)

theorem Mixture.bounds {i : Bool} (h : Mixture g X d i) : 0 ≤ d ∧ d ≤ 1 := by
  induction h with
  | rr _ => exact ⟨le_rfl,zero_le_one⟩
  | pair h1 h2 _ => exact ⟨h1,h2⟩
  | @blend _ _ x y a _ _ _ _ _ ha hu _ h1 h2 =>
    have hx := mul_le_mul_of_nonneg_left h1.2 ha.le
    have hy := mul_le_mul_of_nonneg_left h2.2 (sub_nonneg.mpr hu)
    exact ⟨add_nonneg (mul_nonneg ha.le h1.1) (mul_nonneg (sub_nonneg.mpr hu) h2.1),by linarith⟩

theorem Mixture.flip {i : Bool} (h : Mixture g X d i) : Mixture g X.swap d i := by
  induction h with
  | rr h => exact .rr (swap_valid h)
  | pair ha hb hr => exact .pair ha hb hr.flip
  | blend _ _ ha hu hk h1 h2 => exact .blend h1 h2 ha hu hk

theorem Certificate.flip (h : Certificate g δ X) : Certificate g δ X.swap := by
  obtain ⟨d,i,hm,hd,hh⟩ := h
  exact ⟨d,i,hm.flip,hd,hh.imp_right (Or.imp_right (Or.imp_right swap_valid))⟩

theorem Certificate.zero (h : Admissible X g 0) (hd : 0 ≤ δ) : Certificate g δ X := by
  refine ⟨0,false,.rr h,hd,?_⟩
  rcases hd.eq_or_lt with he|hl
  · exact .inr (.inr (.inl he.symm))
  exact .inr (.inl hl)

theorem Certificate.pure_pair (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ)
    (hu : δ < 1) (hr : detR X.r=0) (hs : detR X.s=0) : Certificate g δ X := by
  obtain ⟨d,h1,h2,h3⟩ := pure_cost h hg hd hr hs
  exact ⟨_,_,.pair h1 (h2.trans hu.le) h3,h2,.inl (decide_eq_true (h2.trans_lt hu))⟩

theorem stretch_ge (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1) : 1 ≤ stretch g δ :=
  (le_div_iff₀ (sub_pos.mpr hu)).mpr (by linarith)

theorem Certificate.equal (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ)
    (hu : δ < 1) (he : detR X.r=detR X.s) : Certificate g δ X := by
  rcases equal_purity h.1 he with hsame|⟨Y,t,ht,ht',hv,hr,hs,hX⟩
  · have hp : Private X.r X.r g 0 := by
      intro T hT
      rw [mul_sub,mul_smul_comm,trace_sub,trace_smul,smul_eq_mul,Complex.sub_re,
        Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
      exact sub_nonpos.mpr (le_mul_of_one_le_left (test_bounds hT h.1.1).1 hg)
    exact Certificate.zero ⟨h.1,by rw [← hsame];exact hp,by rw [← hsame];exact hp⟩ hd
  subst X
  obtain ⟨d,h0,h1,r⟩ := pure_cost (full_budget hv hg) hg zero_le_one hr hs
  rcases le_or_gt (rawCost g t d) 0 with hc|hc
  · exact Certificate.zero (radial_zero hv hr hs r hg ht.le ht' h0 hc) hd
  obtain ⟨W,a,hw,ha,hau,hc',he'⟩ := radial_split hv hr hs r hg ht.le ht' h0 hc
  have hle := cost_le hv hr hs r hg hd h
  have hm := Mixture.blend (Mixture.pair h0 h1 r) (Mixture.rr hw) ha hau
    (k := decide (d<1)) (fun hh => Or.inl hh)
  rw [mul_zero,add_zero,hc',← he'] at hm
  refine ⟨_,_,hm,hle,?_⟩
  rcases h1.eq_or_lt with he|hl
  · subst d
    have r' : Rays Y (overlap (stretch g δ) 1) := by simpa [overlap] using r
    have hz : rawCost (stretch g δ) t 1 ≤ 0 := by
      have hδ := sub_pos.mpr hu
      unfold rawCost stretch
      unfold rawCost at hle
      field_simp
      linarith
    exact .inr (.inr (.inr (radial_zero hv hr hs r' (stretch_ge hg hd hu) ht.le ht'
      zero_le_one hz)))
  exact .inl (decide_eq_true hl)
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.Certificate.equal, ``Qubit.Certificate.pure_pair] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Every locally private qubit pair has a finite certificate. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {X Y : Experiment Bit} {g δ a : ℝ}

theorem mix_private {A B C D : Mat} (h1 : Private A B g δ) (h2 : Private C D g δ)
    (ha : 0 < a) (hu : a < 1) :
    Private (blend A C a) (blend B D a) g δ := by
  intro T ht
  have he : blend A C a - (g : ℂ) • blend B D a =
      blend (A-(g : ℂ) • B) (C-(g : ℂ) • D) a := by unfold blend;module
  rw [he,blend_test]
  linarith [mul_le_mul_of_nonneg_left (h1 T ht) ha.le,
    mul_le_mul_of_nonneg_left (h2 T ht) (sub_pos.mpr hu).le]

theorem mix_admissible (h : Admissible X g δ) (j : Admissible Y g δ)
    (ha : 0 < a) (hu : a < 1) : Admissible (mixPair X Y a) g δ :=
  ⟨⟨blend_state h.1.1 j.1.1 ha.le hu.le,blend_state h.1.2 j.1.2 ha.le hu.le⟩,
    mix_private h.2.1 j.2.1 ha hu,mix_private h.2.2 j.2.2 ha hu⟩

theorem Certificate.mix (h : Certificate g δ X) (j : Certificate g δ Y)
    (ha : 0 < a) (hu : a < 1) : Certificate g δ (mixPair X Y a) := by
  obtain ⟨x,i,h1,hx,hx'⟩ := h
  obtain ⟨y,k,h2,hy,hy'⟩ := j
  have hm := Mixture.blend h1 h2 ha hu.le (k := i || k) (by
    intro h
    rcases Bool.or_eq_true_iff.mp h with h|h
    · exact .inl h
    exact .inr ⟨hu,h⟩)
  have hle := mul_le_mul_of_nonneg_left hx ha.le
  have hle' := mul_le_mul_of_nonneg_left hy (sub_pos.mpr hu).le
  refine ⟨_,_,hm,by linarith,?_⟩
  rcases hx' with hi|hl|hz|hh
  · simp [hi]
  · exact .inr (.inl (by linarith [mul_lt_mul_of_pos_left hl ha]))
  · exact .inr (.inr (.inl hz))
  rcases hy' with hi|hl|hz|hj
  · simp [hi]
  · exact .inr (.inl (by linarith [mul_lt_mul_of_pos_left hl (sub_pos.mpr hu)]))
  · exact .inr (.inr (.inl hz))
  exact .inr (.inr (.inr (mix_admissible hh hj ha hu)))

theorem Certificate.first (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ)
    (hu : δ < 1) (hr : detR X.r=0) : Certificate g δ X := by
  rcases (det_nn h.1.2.1).eq_or_lt with hs|hs
  · exact Certificate.pure_pair h hg hd hu hr hs.symm
  obtain ⟨Y,Z,x,y,r,hx,hx',hy,hy',hr,hr',hle,hY,hZ,hX⟩ := pure_mixed h hg hd hu hr hs
  rw [hX]
  exact ⟨_,true,.blend (.pair hx hx'.le hY) (.pair hy.le hy' hZ) hr hr'.le
    (fun _ => .inl (decide_eq_true hx')),hle,.inl rfl⟩

theorem edge_certificate (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1) (h : edge g δ X) :
    Certificate g δ X := by
  rcases h.2 with he|hr|hs
  · exact Certificate.equal h.1 hg hd hu he
  · exact Certificate.first h.1 hg hd hu hr
  · exact (Certificate.first (swap_valid h.1) hg hd hu hs).flip

theorem ordered_certificate (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ)
    (hu : δ < 1) (he : detR X.s < detR X.r) : Certificate g δ X := by
  rcases (det_nn h.1.2.1).eq_or_lt with hs|hs
  · exact (Certificate.first (swap_valid h) hg hd hu hs.symm).flip
  obtain ⟨A,B,r,hr,hu',hA,hB,hX⟩ := travel_split h hg hd he hs
  rw [hX]
  exact (edge_certificate hg hd hu hA).mix (edge_certificate hg hd hu hB) hr hu'

theorem certificate (h : Admissible X g δ) (hg : 1 ≤ g) (hd : 0 ≤ δ) (hu : δ < 1) :
    Certificate g δ X := by
  rcases lt_trichotomy (detR X.s) (detR X.r) with hl|he|hr
  · exact ordered_certificate h hg hd hu hl
  · exact Certificate.equal h hg hd hu he.symm
  · exact (ordered_certificate (swap_valid h) hg hd hu hr).flip
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.certificate] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Weighted canonical curves and their two-factor comparison. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {g u a b x y z t : ℝ}

def responseCurve (g a b : ℝ) :=
  max (a*high g-b*low g) 0 + max (a*low g-b*high g) 0

def curve (g x a b : ℝ) := a*x+(1-x)*responseCurve g a b

def twoCurves (g x u y a b : ℝ) :=
  a*y+(1-y)*(curve g x (a*high u) (b*low u)+curve g x (a*low u) (b*high u))

theorem prob (hg : 1 ≤ g) : 0 ≤ high g ∧ 0 ≤ low g ∧ high g+low g=1 := by
  have hg0 : 0 < g := by linarith
  unfold high low
  exact ⟨by positivity,by positivity,by field_simp⟩

theorem curve_exact (hg : 1 ≤ g) (hx : 0 ≤ x) (hu : x ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : classical g x a b = curve g x a b := by
  let c := (1-x)/(1+g)
  have hg0 : 0 < g := by linarith
  have h1 : g*c=(1-x)*high g := by unfold c high;field_simp;ring
  have h2 : c=(1-x)*low g := by unfold c low;field_simp;ring
  rw [classical,Fin.sum_univ_four]
  change max (a*x-b*0) 0 + max (a*(g*c)-b*c) 0 +
    max (a*c-b*(g*c)) 0 + max (a*0-b*x) 0 = _
  rw [mul_zero,sub_zero,max_eq_left (mul_nonneg ha hx),h1,h2,mul_zero,zero_sub,
    max_eq_right (neg_nonpos.mpr (mul_nonneg hb hx)),add_zero,curve,responseCurve,
    mul_add,mul_max_of_nonneg _ _ (sub_nonneg.mpr hu),mul_max_of_nonneg _ _ (sub_nonneg.mpr hu)]
  simp only [mul_zero,mul_sub,mul_left_comm (1-x),add_assoc]

theorem response_bound (hg : 1 ≤ g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    responseCurve g a b ≤ a := by
  obtain ⟨hh,hl,he⟩ := prob hg
  unfold responseCurve
  have h1 := max_le (sub_le_self (a*high g) (mul_nonneg hb hl)) (mul_nonneg ha hh)
  have h2 := max_le (sub_le_self (a*low g) (mul_nonneg hb hh)) (mul_nonneg ha hl)
  exact (add_le_add h1 h2).trans (by rw [← mul_add,he,mul_one])

theorem curve_bound (hg : 1 ≤ g) (hx : x ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    curve g x a b ≤ a := by
  unfold curve
  linarith [mul_le_mul_of_nonneg_left (response_bound hg ha hb) (sub_nonneg.mpr hx)]

theorem curve_edge (hg : 1 ≤ g) (_hx : x ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    curve g x a 0 = a ∧ curve g x 0 b = 0 := by
  obtain ⟨hh,hl,he⟩ := prob hg
  simp only [curve,responseCurve,zero_mul,sub_zero,zero_sub,max_eq_left (mul_nonneg ha hh),
    max_eq_left (mul_nonneg ha hl),max_eq_right (neg_nonpos.mpr (mul_nonneg hb hl)),
    max_eq_right (neg_nonpos.mpr (mul_nonneg hb hh)),← mul_add,he]
  constructor <;> ring

theorem curve_scale (g x a b : ℝ) (ht : 0 ≤ t) :
    curve g x (t*a) (t*b) = t*curve g x a b := by
  have he (r s : ℝ) : max (t*a*r-t*b*s) 0=t*max (a*r-b*s) 0 := by
    rw [mul_max_of_nonneg _ _ ht,mul_zero,mul_sub,mul_assoc,mul_assoc t b]
  rw [curve,curve,responseCurve,responseCurve,he,he]
  ring

theorem step_exact (hg : 1 ≤ g) (hx : x ≤ 1) (hu : 1 ≤ u)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∑ i, curve g x (a*canon u y i) (b*canon u y i.rev) = twoCurves g x u y a b := by
  let c := (1-y)/(1+u)
  have hu0 : 0 < u := by linarith
  have h1 : u*c=(1-y)*high u := by unfold c high;field_simp;ring
  have h2 : c=(1-y)*low u := by unfold c low;field_simp;ring
  rw [Fin.sum_univ_four]
  change curve g x (a*y) (b*0)+curve g x (a*(u*c)) (b*c)+
    curve g x (a*c) (b*(u*c))+curve g x (a*0) (b*y)=_
  obtain ⟨he,hf⟩ := curve_edge hg hx (mul_nonneg ha hy) (mul_nonneg hb hy)
  rw [mul_zero,mul_zero,he,hf,h1,h2,mul_left_comm a,mul_left_comm b,mul_left_comm a,
    mul_left_comm b,curve_scale _ _ _ _ (sub_nonneg.mpr hy'),
    curve_scale _ _ _ _ (sub_nonneg.mpr hy'),twoCurves]
  ring

theorem two_mono (hg : 1 ≤ g) (hu : 1 ≤ u) (hx : x ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hy : y ≤ z) : twoCurves g x u y a b ≤ twoCurves g x u z a b := by
  obtain ⟨hh,hl,he⟩ := prob hu
  have h1 := curve_bound hg hx (mul_nonneg ha hh) (mul_nonneg hb hl)
  have h2 := curve_bound hg hx (mul_nonneg ha hl) (mul_nonneg hb hh)
  unfold twoCurves
  have h := add_le_add h1 h2
  rw [← mul_add,he,mul_one] at h
  linarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr h)]

theorem response_basic (hg : 1 ≤ g) (a b : ℝ) : max (a-b) 0 ≤ responseCurve g a b := by
  have he := (prob hg).2.2
  unfold responseCurve
  apply max_le
  · have h1 := le_max_left (a*high g-b*low g) 0
    have h2 := le_max_left (a*low g-b*high g) 0
    linarith [congrArg (a*·) he,congrArg (b*·) he]
  exact add_nonneg (le_max_right _ _) (le_max_right _ _)

theorem response_subadd (g a b p q : ℝ) :
    responseCurve g (a+p) (b+q) ≤ responseCurve g a b + responseCurve g p q := by
  have hm (r s : ℝ) : max ((a+p)*r-(b+q)*s) 0 ≤ max (a*r-b*s) 0+max (p*r-q*s) 0 :=
    max_le (by linarith [le_max_left (a*r-b*s) 0,le_max_left (p*r-q*s) 0])
      (add_nonneg (le_max_right _ _) (le_max_right _ _))
  unfold responseCurve
  linarith [hm (high g) (low g),hm (low g) (high g)]

def unionCost (x y : ℝ) := 1-(1-x)*(1-y)

theorem merge (hg : 1 ≤ g) (hu : 1 ≤ u) (hx : x ≤ 1) (hy : y ≤ 1) (a b : ℝ) :
    curve (max g u) (unionCost x y) a b ≤ twoCurves g x u y a b := by
  have he := (prob hu).2.2
  have h1 : responseCurve (max g u) a b ≤
      responseCurve g (a*high u) (b*low u) + responseCurve g (a*low u) (b*high u) := by
    rcases le_total g u with h|h
    · rw [max_eq_right h]
      exact add_le_add (response_basic hg _ _) (response_basic hg _ _)
    rw [max_eq_left h]
    have hh := response_subadd g (a*high u) (b*low u) (a*low u) (b*high u)
    rwa [← mul_add,← mul_add,he,add_comm (low u),he,mul_one,mul_one] at hh
  unfold twoCurves curve unionCost
  linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.mpr hx)
    (sub_nonneg.mpr hy)),congrArg (a*x*(1-y)*·) he]
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.curve_exact, ``Qubit.step_exact, ``Qubit.merge] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end

/-! Conditioning a heterogeneous classical product on one more canonical letter. -/

noncomputable section
namespace InfoTheory.PaperProofs.QuantumHockeyStickComposition
open Matrix Experiment Finset
open scoped Matrix MatrixOrder ComplexOrder Kronecker

namespace Qubit
variable {g u a b x y z t : ℝ} {k : ℕ}

def prior (G D : Fin k → ℝ) (a : ℝ) (v : Fin k → Fin 4) :=
  a * ∏ i, canon (G i) (D i) (v i)

def revPrior (G D : Fin k → ℝ) (b : ℝ) (v : Fin k → Fin 4) :=
  b * ∏ i, canon (G i) (D i) (v i).rev

def total (G D : Fin k → ℝ) (g x a b : ℝ) :=
  ∑ v, curve g x (prior G D a v) (revPrior G D b v)

def bridge (G D : Fin k → ℝ) (g x u y a b : ℝ) :=
  ∑ v, twoCurves g x u y (prior G D a v) (revPrior G D b v)

def Legal (G D : Fin k → ℝ) :=
  ∀ i, 1 ≤ G i ∧ 0 ≤ D i ∧ D i < 1

def tail (G : Fin (k+1) → ℝ) (i : Fin k) := G i.succ

theorem Legal.nonneg {G D : Fin k → ℝ} (h : Legal G D) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (v : Fin k → Fin 4) : 0 ≤ prior G D a v ∧ 0 ≤ revPrior G D b v := by
  have hc (i : Fin k) (j : Fin 4) : 0 ≤ canon (G i) (D i) j := by
    have hg := (h i).1
    have hd := (h i).2.1
    have hs := sub_pos.mpr (h i).2.2
    have hg0 : 0 < G i := by linarith
    fin_cases j <;> simp [canon] <;> positivity
  exact ⟨mul_nonneg ha (prod_nonneg fun i _ => hc i _),
    mul_nonneg hb (prod_nonneg fun i _ => hc i _)⟩

theorem total_succ {G D : Fin (k+1) → ℝ} (h : Legal G D) (hg : 1 ≤ g) (hx : x ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    total G D g x a b = bridge (tail G) (tail D) g x (G 0) (D 0) a b := by
  rw [total,← Equiv.sum_comp (Fin.consEquiv (fun _ => Fin 4)),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro v _
  have h' : Legal (tail G) (tail D) := fun i => h i.succ
  obtain ⟨h1,h2⟩ := h'.nonneg ha hb v
  refine Eq.trans ?_ (step_exact hg hx (h 0).1 (h 0).2.1 (h 0).2.2.le h1 h2)
  apply sum_congr rfl
  intro j _
  simp [prior,revPrior,Fin.consEquiv_apply,Fin.prod_univ_succ,tail,mul_left_comm,
    mul_comm]

theorem bridge_merge (G D : Fin k → ℝ) (hg : 1 ≤ g) (hu : 1 ≤ u) (hx : x ≤ 1)
    (hy : y ≤ 1) (a b : ℝ) :
    total G D (max g u) (unionCost x y) a b ≤ bridge G D g x u y a b :=
  sum_le_sum fun _ _ => merge hg hu hx hy _ _

theorem bridge_mono {G D : Fin k → ℝ} (h : Legal G D) (hg : 1 ≤ g) (hu : 1 ≤ u)
    (hx : x ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : y ≤ z) :
    bridge G D g x u y a b ≤ bridge G D g x u z a b :=
  sum_le_sum fun v _ => two_mono hg hu hx (h.nonneg ha hb v).1 (h.nonneg ha hb v).2 hy

theorem bridge_affine (G D : Fin k → ℝ) (g x u y z t a b : ℝ) :
    bridge G D g x u (t*y+(1-t)*z) a b =
      t*bridge G D g x u y a b+(1-t)*bridge G D g x u z a b := by
  simp only [bridge,Finset.mul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro v _
  unfold twoCurves
  ring

theorem bridge_zero (G D : Fin k → ℝ) (g x u a b : ℝ) :
    bridge G D g x u 0 a b =
      total G D g x (a*high u) (b*low u)+total G D g x (a*low u) (b*high u) := by
  rw [bridge,total,total,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro v _
  simp [twoCurves,prior,revPrior,mul_comm,mul_left_comm,mul_assoc]
end Qubit

open Lean in
run_cmd do
  for n in #[``Qubit.total_succ, ``Qubit.bridge_affine, ``Qubit.bridge_zero] do
    for ax in ← collectAxioms n do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax}"
end InfoTheory.PaperProofs.QuantumHockeyStickComposition
end
