module
public import InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriersSupport.Cyclic

@[expose] public section
noncomputable section

/-! Odd-order singularity of centralizer commutators. -/
namespace InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Small
open Module Submodule

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {A B X Y : Module.End F V}

def diff (X : Module.End F V) (S : Form F V) : Form F V where
  toFun x := S (X x) - (S x).comp X
  map_add' x y := by ext v; simp;abel
  map_smul' c x := by ext v; simp [mul_sub]

omit [FiniteDimensional F V] in
theorem diff_apply (X : Module.End F V) (S : Form F V) (x y : V) :
    diff X S x y = S (X x) y - S x (X y) := rfl

def delta (D : Submodule F (Form F V)) (X : Module.End F V) : D →ₗ[F] Form F V where
  toFun S := diff X S.val
  map_add' S T := by ext x y; simp [diff_apply]; abel
  map_smul' c S := by ext x y; simp [diff_apply,mul_sub]

omit [FiniteDimensional F V] in
theorem diff_mem (h : Commute X A) {S : Form F V} (hs : S ∈ symA A) :
    diff X S ∈ altA A := by
  obtain ⟨hs,hb⟩ := hs
  constructor
  · intro T v
    rw [diff_apply,hs, balance_adjoin A hb T,
      show T.val (X v) = X (T.val v) from LinearMap.congr_fun
        (Algebra.commute_of_mem_adjoin_singleton_of_commute T.property h).symm.eq v,
      sub_self]
  · intro v w
    rw [diff_apply,diff_apply,show X (A v) = A (X v) from LinearMap.congr_fun h.eq v,
      hb,hb,show X (A w) = A (X w) from LinearMap.congr_fun h.eq w]

theorem impose (h : Commute X A) (D : Submodule F (Form F V)) (hd : D ≤ symA A) :
    finrank F D ≤ finrank F (altA A) + finrank F ↥(D ⊓ balanced X) := by
  have he : LinearMap.range (delta D X) ≤ altA A := by
    rintro _ ⟨S,rfl⟩
    exact diff_mem h (hd S.property)
  have hk : (LinearMap.ker (delta D X)).map D.subtype ≤ D ⊓ balanced X := by
    rintro _ ⟨S,hs,rfl⟩
    refine ⟨S.property,fun v w => sub_eq_zero.mp ?_⟩
    exact LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.mem_ker.mp hs) v) w
  have hl := Submodule.finrank_mono hk
  rw [← (Submodule.equivMapOfInjective _ D.subtype_injective _).finrank_eq] at hl
  let _ : AddCommGroup (Form F V) := Module.addCommMonoidToAddCommGroup F
  let _ : AddCommGroup D := Module.addCommMonoidToAddCommGroup F
  have hr := (delta D X).finrank_range_add_finrank_ker
  rw [← hr]
  exact Nat.add_le_add (Submodule.finrank_mono he) hl

theorem intertwine [IsAlgClosed F] (ho : Odd (finrank F V)) (ha : multTwo A) (hb : multTwo B)
    (hab : Commute A B) (hx : Commute X A) (hy : Commute Y B) :
    ∃ S : Form F V, S ≠ 0 ∧ S ∈ symmetric F V ∧ S ∈ balanced A ∧ S ∈ balanced B ∧
      S ∈ balanced X ∧ S ∈ balanced Y := by
  have p := form_bounds A ha
  have q := form_bounds B hb
  let D := symA A ⊓ balanced B
  let E := D ⊓ balanced X
  let G := E ⊓ balanced Y
  have h1 : finrank F (symA A) ≤ finrank F (altA A) + finrank F D :=
    impose hab.symm _ le_rfl
  have h2 : finrank F D ≤ finrank F (altA A) + finrank F E :=
    impose hx _ inf_le_left
  have h3 : finrank F E ≤ finrank F (altA B) + finrank F G :=
    impose hy _ (fun _ h => ⟨h.1.1.1,h.1.2⟩)
  obtain ⟨n,hn⟩ := ho
  have hp : 0 < finrank F G := by omega
  obtain ⟨S,hs,he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (show G ≠ ⊥ from fun h => by rw [h,finrank_bot] at hp;omega)
  exact ⟨S,he,hs.1.1.1.1,hs.1.1.1.2,hs.1.1.2,hs.1.2,hs.2⟩

def restrict (S : Form F V) (W : Submodule F V) : Form F W where
  toFun x := (S x.val).comp W.subtype
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

omit [FiniteDimensional F V] in
theorem skew (S : Form F V) (h : ∀ x, S x x = 0) (v w : V) : S v w + S w v = 0 := by
  have he := h (v+w)
  rw [map_add S,LinearMap.add_apply,map_add,map_add,h v,h w,zero_add,add_zero] at he
  exact he

theorem even_range_aux (S : Form F V) (h : ∀ x, S x x = 0) (x y : V) (hn : S x y ≠ 0) :
    ∃ (W : Submodule F V), finrank F W + 2 = finrank F V ∧
      finrank F (LinearMap.range (restrict S W)) + 2 = finrank F (LinearMap.range S) := by
  let d := (S x).prod (S y)
  let W := LinearMap.ker d
  have h' : S y x ≠ 0 := by
    intro hz
    have he := skew S h x y
    rw [hz,add_zero] at he
    exact hn he
  let g : F × F → V := fun z => (z.1/S x y) • y + (z.2/S y x) • x
  have hg (z : F × F) : d (g z) = z := by
    apply Prod.ext <;> simp [d,g,h,hn,h']
  have hW : finrank F W + 2 = finrank F V := by
    have he := d.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (fun z => ⟨g z,hg z⟩),finrank_top,finrank_prod,
      finrank_self] at he
    unfold W
    omega
  have hk : (LinearMap.ker (restrict S W)).map W.subtype = LinearMap.ker S := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      have hw : S x u.val = 0 ∧ S y u.val = 0 :=
        ⟨congrArg Prod.fst (LinearMap.mem_ker.mp u.property),
          congrArg Prod.snd (LinearMap.mem_ker.mp u.property)⟩
      have hx := skew S h u.val x
      have hy := skew S h u.val y
      rw [hw.1,add_zero] at hx
      rw [hw.2,add_zero] at hy
      apply LinearMap.mem_ker.mpr
      apply LinearMap.ext
      intro w
      have hz : w-g (d w) ∈ W := LinearMap.mem_ker.mpr (by rw [map_sub,hg,sub_self])
      have he : S u.val (w-g (d w)) = 0 := LinearMap.congr_fun
        (LinearMap.mem_ker.mp hu) ⟨_,hz⟩
      simpa [g,hx,hy] using he
    · intro hv
      have hz (z : V) : S z v = 0 := by
        have e := skew S h z v
        rwa [LinearMap.mem_ker.mp hv, LinearMap.zero_apply,add_zero] at e
      have hw : v ∈ W := LinearMap.mem_ker.mpr (Prod.ext (hz x) (hz y))
      refine ⟨⟨v,hw⟩,LinearMap.mem_ker.mpr (LinearMap.ext fun w => ?_),rfl⟩
      exact LinearMap.congr_fun (LinearMap.mem_ker.mp hv) w.val
  refine ⟨W,hW,?_⟩
  have he := S.finrank_range_add_finrank_ker
  rw [← hk,← (Submodule.equivMapOfInjective _ W.subtype_injective _).finrank_eq] at he
  have hq := (restrict S W).finrank_range_add_finrank_ker
  omega

theorem even_range (S : Form F V) (h : ∀ x, S x x = 0) :
    Even (finrank F (LinearMap.range S)) := by
  generalize hdim : finrank F V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases he : ∀ x y, S x y = 0
    · have hz : S = 0 := LinearMap.ext fun x => LinearMap.ext fun y => he x y
      rw [hz,LinearMap.range_zero,finrank_bot]
      exact ⟨0,rfl⟩
    push Not at he
    obtain ⟨x,y,hxy⟩ := he
    obtain ⟨W,hw,hr⟩ := even_range_aux S h x y hxy
    rw [← hr]
    exact (ih (finrank F W) (by omega) (restrict S W) (fun x => h x.val) rfl).add (show Even 2 from ⟨1,rfl⟩)

omit [FiniteDimensional F V] in
theorem stable_ker {S : Form F V} (h : S ∈ balanced A) :
    ∀ v ∈ LinearMap.ker S, A v ∈ LinearMap.ker S := by
  intro v hv
  refine LinearMap.mem_ker.mpr (LinearMap.ext fun w => ?_)
  rw [h, LinearMap.mem_ker.mp hv]
  rfl

omit [FiniteDimensional F V] in
theorem commute_restrict (h : Commute A B) (W : Submodule F V)
    (ha : ∀ x ∈ W, A x ∈ W) (hb : ∀ x ∈ W, B x ∈ W) :
    Commute (A.restrict ha : Module.End F W) (B.restrict hb) :=
  LinearMap.ext fun v => Subtype.ext (LinearMap.congr_fun h.eq v.val)

theorem mult_restrict (hm : multTwo A) (W : Submodule F V) (ha : ∀ x ∈ W, A x ∈ W) :
    multTwo (A.restrict ha) := by
  intro a
  have he : (Module.End.eigenspace (A.restrict ha) a).map W.subtype ≤ A.eigenspace a := by
    rintro _ ⟨x,hx,rfl⟩
    exact Module.End.mem_eigenspace_iff.mpr
      (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hx))
  exact (Submodule.equivMapOfInjective _ W.subtype_injective _).finrank_eq.trans_le
    ((Submodule.finrank_mono he).trans (hm a))

abbrev bracket (X Y : Module.End F V) := X*Y - Y*X

/-- Odd-order singularity with geometric multiplicities at most two, with
no restriction on the characteristic or on the odd order. -/
theorem singular [IsAlgClosed F] (ho : Odd (finrank F V)) (ha : multTwo A) (hb : multTwo B)
    (hab : Commute A B) (hx : Commute X A) (hy : Commute Y B) :
    ¬ Function.Injective (bracket X Y) := by
  generalize hdim : finrank F V = n at ho
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    intro hinj
    obtain ⟨S,hs,hs',ha',hb',hx',hy'⟩ := intertwine (hdim.symm ▸ ho) ha hb hab hx hy
    let Q := S.comp (bracket X Y)
    have hq (v : V) : Q v v = 0 := by
      change S (X (Y v) - Y (X v)) v = 0
      rw [map_sub,LinearMap.sub_apply,hx' (Y v) v,hy' (X v) v,hs' (Y v) (X v),sub_self]
    have he : LinearMap.range Q = LinearMap.range S := by
      unfold Q
      rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr
        (LinearMap.injective_iff_surjective.mp hinj),Submodule.map_top]
    obtain ⟨d,hd⟩ := even_range Q hq
    rw [he] at hd
    let W := LinearMap.ker S
    have hre := S.finrank_range_add_finrank_ker
    have hw : finrank F W < n := by
      rw [← hdim]
      simpa only [finrank_top] using (Submodule.finrank_lt_finrank_of_lt
        (lt_top_iff_ne_top.mpr (show W ≠ ⊤ from fun e => hs (LinearMap.ker_eq_top.mp e))))
    have hodd : Odd (finrank F W) := by
      obtain ⟨m,hm⟩ := ho
      unfold W
      exact ⟨m-d,by omega⟩
    have hA := stable_ker ha'
    have hB := stable_ker hb'
    have hX := stable_ker hx'
    have hY := stable_ker hy'
    apply ih _ hw (mult_restrict ha W hA) (mult_restrict hb W hB)
      (commute_restrict hab W hA hB) (commute_restrict hx W hX hA)
      (commute_restrict hy W hY hB) rfl hodd
    exact fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))

end InfoTheory.PaperProofs.MsrSubpacketizationAlgebraicBarriers.Small
