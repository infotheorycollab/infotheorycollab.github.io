module
public import InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriersSupport.Trace

/-! Transitions of the discounted and true prefix masses from one
decoder step to the next. Averaging operators are compared by commuting
translations, avoiding ratios of sizes of arbitrary finite types. -/
@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code
open MeasureTheory
open scoped Classical

variable {n : ℕ} {A : Set (Fin n)} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable (d : Code A) (W : WordChannel μ (Fin n))
variable {i j : Fin n}

def trueMass (i : Fin n) (b : Info A) (y : Ω) :=
  ∑ c ∈ fiber i b, W.density (d.fill c) y

def disc (i : Fin n) (b : Info A) := (translations A W).avg i (d.trueMass W i b)

theorem disc_score (i : Fin n) (b : Info A) (y : Ω) :
    d.disc W i b y = d.score W i y b / 2 ^ Fintype.card {k : Fin n // k ∉ A ∧ i < k} := by
  rw [← d.discounted]
  unfold disc scores Translation.avg trueMass
  rw [Finset.sum_comm,Finset.sum_div]

theorem tm_nn (i : Fin n) (b : Info A) (y : Ω) : 0 ≤ d.trueMass W i b y :=
  Finset.sum_nonneg fun _ _ => W.nonneg _ _

theorem tm_int (i : Fin n) (b : Info A) : Integrable (d.trueMass W i b) μ :=
  integrable_finsetSum _ (f := fun c => W.density (d.fill c)) fun _ _ => W.integrable _

def tags (A : Set (Fin n)) (i : Fin n) := (Finset.univ : Finset (Info A)).image (truncInfo i)

theorem mem_tags (c : Info A) : c ∈ tags A i ↔ ∀ k : A, i < k.val → c k = 0 := by
  constructor
  · intro h k hk
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
    simp [truncInfo,not_le_of_gt hk]
  intro h
  refine Finset.mem_image.mpr ⟨c,Finset.mem_univ _,?_⟩
  funext k
  unfold truncInfo
  split
  · rfl
  exact (h k (lt_of_not_ge (by assumption))).symm

theorem tm_tags (i : Fin n) (f : Info A → ℝ) (y : Ω) :
    ∑ b ∈ tags A i, d.trueMass W i b y * f b =
      ∑ c, W.density (d.fill c) y * f (truncInfo i c) := by
  unfold tags trueMass fiber
  rw [← Finset.sum_fiberwise_of_maps_to (g := truncInfo i)
    (s := Finset.univ) (t := Finset.univ.image (truncInfo i))
    (fun c hc => Finset.mem_image_of_mem _ hc)]
  apply Finset.sum_congr rfl
  intro b hb
  have e := (mem_tags (i:=i) b).mp hb
  have eb : truncInfo i b = b := by
    funext k
    by_cases h : k.val ≤ i
    · simp [truncInfo,h]
    simp [truncInfo,h,e k (lt_of_not_ge h)]
  rw [Finset.sum_mul]
  have eq (c : Info A) : same i c b ↔ truncInfo i c = b := by rw [← trunc_same,eb]
  simp_rw [eq]
  apply Finset.sum_congr rfl
  intro c hc
  rw [(Finset.mem_filter.mp hc).2]

theorem avg_const (i : Fin n) (f : Ω → ℝ)
    (h : ∀ r y, f ((translations A W).shift i r y) = f y) :
    (translations A W).avg i f = f := by
  funext y
  simp only [Translation.avg,h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem avg_comm (A : Set (Fin n)) (i j : Fin n) (f : Ω → ℝ) :
    (translations A W).avg i ((translations A W).avg j f) =
      (translations A W).avg j ((translations A W).avg i f) := by
  funext y
  simp only [Translation.avg,translations, W.add,← Finset.sum_div]
  rw [Finset.sum_comm,div_right_comm]
  simp only [add_comm (lift j _)]

theorem avg_reduce (h : i ≤ j) (f : Ω → ℝ) :
    (translations A W).avg i ((translations A W).avg j f) =
      (translations A W).avg i f := by
  rw [avg_comm]
  apply avg_const
  intro r y
  change (translations A W).avg i f (W.shift (lift j r) y) = _
  rw [← lift_extend h]
  exact (translations A W).avg_shift i f _ _

def pulse (j : Fin n) (k : Fin n) : ZMod 2 := if k = j then 1 else 0

def delta (A : Set (Fin n)) (i j : Fin n) : Future A i := fun k => pulse j k.val

theorem pulse_lift (h : i < j) (hj : j ∉ A) : lift i (delta A i j) = pulse j := by
  funext k
  by_cases hk : k = j
  · subst k; simp [lift,delta,pulse,h,hj]
  simp [lift,delta,pulse,hk]

theorem pulse_twice (j : Fin n) (y : Ω) : W.shift (pulse j) (W.shift (pulse j) y) = y := by
  rw [W.add,show pulse j + pulse j = 0 from ?_,W.zero]
  funext k
  simp [pulse]
  split <;> decide

theorem adjacent_lift (h : i.val+1=j.val) (r : Future A i) :
    lift i r = (fun k => if k = j then lift i r j else 0) +
      lift j (fun k => lift i r k.val : Future A j) := by
  funext k
  rw [Pi.add_apply]
  by_cases e : k = j
  · subst k; simp [lift]
  by_cases g : j < k
  · by_cases hk : k ∈ A <;> simp [e,lift,hk,g]
  have ne : ¬ i < k := by omega
  simp [e,lift,ne,g]

theorem bit_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem shift_pulse (A : Set (Fin n)) (i j : Fin n) (r : Future A i) (y : Ω) :
    W.shift (pulse j) ((translations A W).shift i r y) =
      (translations A W).shift i r (W.shift (pulse j) y) := by
  simp [translations,W.add,add_comm]

theorem info_avg (h : i.val+1=j.val) (hj : j ∈ A) (f : Ω → ℝ) :
    (translations A W).avg i f = (translations A W).avg j f := by
  rw [← avg_reduce W (by omega : i ≤ j)]
  apply avg_const
  intro r y
  have e := adjacent_lift h r
  have ez : lift i r j = 0 := by simp [lift,hj]
  simp only [ez,ite_self,show (fun _ : Fin n => (0:ZMod 2)) = 0 from rfl,zero_add] at e
  change (translations A W).avg j f (W.shift (lift i r) y) = _
  rw [e]
  exact (translations A W).avg_shift j f _ _

theorem frozen_avg (h : i.val+1=j.val) (hj : j ∉ A) (f : Ω → ℝ) (y : Ω) :
    (translations A W).avg i f y =
    ((translations A W).avg j f y + (translations A W).avg j f (W.shift (pulse j) y))/2 := by
  let v := (translations A W).avg j f
  let z (y : Ω) := (v y + v (W.shift (pulse j) y))/2
  have p (y : Ω) : z (W.shift (pulse j) y) = z y := by
    simp [z,pulse_twice,add_comm]
  have s (r : Future A j) (y : Ω) : z (W.shift (lift j r) y) = z y := by
    change z ((translations A W).shift j r y) = _
    simp only [z,v,shift_pulse,Translation.avg_shift]
  have a : (translations A W).avg i z = z := by
    apply avg_const
    intro r y
    change z (W.shift (lift i r) y) = _
    rw [adjacent_lift h r,← W.add]
    rcases bit_cases (lift i r j) with e|e
    · simp only [e,ite_self,show (fun _ : Fin n => (0:ZMod 2)) = 0 from rfl,W.zero,s]
    rw [e]; exact (p _).trans (s _ _)
  have b (y : Ω) : (translations A W).avg i v (W.shift (pulse j) y) =
      (translations A W).avg i v y := by
    rw [← pulse_lift (by omega : i < j) hj]
    exact (translations A W).avg_shift i v _ _
  have e : (translations A W).avg i z y =
      ((translations A W).avg i v y + (translations A W).avg i v (W.shift (pulse j) y))/2 := by
    unfold Translation.avg z
    simp only [shift_pulse,← Finset.sum_div,Finset.sum_add_distrib]
    ring
  rw [a,b,add_self_div_two] at e
  exact (congrFun (avg_reduce W (by omega : i ≤ j) f) y).symm.trans e.symm

theorem frozen_transition (h : i.val+1=j.val) (hj : j ∉ A) (b : Info A) :
    tags A i = tags A j ∧ d.trueMass W i b = d.trueMass W j b ∧
    ∀ y, d.disc W i b y = (d.disc W j b y + d.disc W j b (W.shift (pulse j) y))/2 := by
  have ne (k : A) : j ≠ k.val := fun e => hj (e.symm ▸ k.property)
  have eq : truncInfo i = (truncInfo j : Info A → _) := by
    funext c k
    have e := ne k
    simp only [truncInfo,show k.val ≤ i ↔ k.val ≤ j by omega]
  have e : fiber i b = fiber j b := by simp only [fiber,← trunc_same, eq]
  have tm : d.trueMass W i b = d.trueMass W j b := by funext y; simp [trueMass,e]
  refine ⟨by simp [tags,eq],tm,?_⟩
  intro y
  rw [disc,tm]
  exact frozen_avg W h hj _ _

def setOne (_hj : j ∈ A) (b : Info A) : Info A :=
  fun k => if k.val = j then 1 else b k

theorem one_same (h : i.val+1=j.val) (hj : j ∈ A) (b : Info A) :
    same i (setOne hj b) b := by
  intro k hk
  simp [setOne,show k.val ≠ j by omega]

theorem one_at (hj : j ∈ A) (b : Info A) : setOne hj b ⟨j,hj⟩ = 1 := by simp [setOne]

theorem branch_split (h : i.val+1=j.val) (hj : j ∈ A) {b : Info A}
    (hb : b ∈ tags A i) (c : Info A) :
    same i c b ↔ same j c b ∨ same j c (setOne hj b) := by
  have hi : i < j := by omega
  have hz := (mem_tags b).mp hb ⟨j,hj⟩ hi
  constructor
  · intro he
    rcases bit_cases (c ⟨j,hj⟩) with e|e
    · left
      intro k hk
      by_cases g : k.val = j
      · rw [show k = ⟨j,hj⟩ from Subtype.ext g,e,hz]
      exact he k (by omega)
    right
    intro k hk
    by_cases g : k.val = j
    · rw [show k = ⟨j,hj⟩ from Subtype.ext g,e,one_at]
    exact (he k (by omega)).trans (one_same h hj b k (by omega)).symm
  rintro (he|he) k hk
  · exact he k (hk.trans hi.le)
  exact (he k (hk.trans hi.le)).trans (one_same h hj b k hk)

theorem child_disjoint (h : i.val+1=j.val) (hj : j ∈ A) {b : Info A}
    (hb : b ∈ tags A i) (c : Info A) (e : same j c b) (f : same j c (setOne hj b)) : False := by
  have z := (e ⟨j,hj⟩ le_rfl).symm.trans (f ⟨j,hj⟩ le_rfl)
  rw [one_at,(mem_tags b).mp hb ⟨j,hj⟩ (by change i < j; omega)] at z
  exact zero_ne_one z

theorem info_transition (h : i.val+1=j.val) (hj : j ∈ A) {b : Info A} (hb : b ∈ tags A i) :
    (∀ y, d.trueMass W i b y = d.trueMass W j b y + d.trueMass W j (setOne hj b) y) ∧
    (∀ y, d.disc W i b y = d.disc W j b y + d.disc W j (setOne hj b) y) := by
  have he : fiber i b = fiber j b ∪ fiber j (setOne hj b) := by
    ext c
    simp [fiber,branch_split h hj hb]
  have hd : Disjoint (fiber j b) (fiber j (setOne hj b)) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    exact child_disjoint h hj hb c (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hc').2
  have tm (y : Ω) : d.trueMass W i b y =
      d.trueMass W j b y + d.trueMass W j (setOne hj b) y := by
    rw [trueMass,he,Finset.sum_union hd]; rfl
  refine ⟨tm,?_⟩
  intro y
  rw [disc,info_avg W h hj]
  simp only [disc,Translation.avg,tm,Finset.sum_add_distrib,add_div]

theorem tags_sum (h : i.val+1=j.val) (hj : j ∈ A) (f : Info A → ℝ) :
    (∑ b ∈ tags A j, f b) = ∑ b ∈ tags A i, (f b + f (setOne hj b)) := by
  have hi : i < j := by omega
  have inj : Set.InjOn (setOne hj) (tags A i) := by
    intro a ha b hb e
    funext k
    by_cases g : k.val = j
    · rw [(mem_tags a).mp ha k (by omega),(mem_tags b).mp hb k (by omega)]
    simpa [setOne,g] using congrFun e k
  have hd : Disjoint (tags A i) ((tags A i).image (setOne hj)) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hc'
    have e := (mem_tags _).mp hc ⟨j,hj⟩ hi
    rw [one_at] at e
    exact one_ne_zero e
  have he : tags A j = tags A i ∪ (tags A i).image (setOne hj) := by
    ext c
    rw [Finset.mem_union,Finset.mem_image]
    constructor
    · intro hc
      let b := truncInfo i c
      have hb : b ∈ tags A i := Finset.mem_image_of_mem _ (Finset.mem_univ c)
      have eq : same i c b := fun k hk => by simp [b,truncInfo,hk]
      have good (d : Info A) (hd : d ∈ tags A j) (hs : same j c d) : d = c := by
        funext k
        by_cases e : k.val ≤ j
        · exact (hs k e).symm
        rw [(mem_tags _).mp hd k (lt_of_not_ge e),(mem_tags _).mp hc k (lt_of_not_ge e)]
      have hb' : b ∈ tags A j := (mem_tags _).mpr fun k hk =>
        (mem_tags _).mp hb k (lt_trans hi hk)
      rcases (branch_split h hj hb c).mp eq with e|e
      · left; rwa [← good _ hb' e]
      right
      refine ⟨b,hb, good _ ((mem_tags _).mpr ?_) e⟩
      intro k hk
      simp [setOne,hk.ne',(mem_tags _).mp hb' k hk]
    rintro (hc|⟨b,hb,rfl⟩)
    · exact (mem_tags _).mpr fun k hk => (mem_tags _).mp hc k (lt_trans hi hk)
    apply (mem_tags _).mpr
    intro k hk
    simp [setOne,hk.ne',(mem_tags _).mp hb k (lt_trans hi hk)]
  rw [he,Finset.sum_union hd,Finset.sum_image inj,Finset.sum_add_distrib]

end InfoTheory.PaperProofs.SoSclCalibrationMismatchBarriers.Prefix.Code
