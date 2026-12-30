module

public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

section
namespace Reservoir
abbrev Word := List ℕ
def high (L : Word) (x : ℕ) := ∃ y ∈ L, x < y
open scoped Classical
noncomputable section
def wet (L : Word) (x : ℕ) (R : Word) : Bool := decide (high L x ∧ high R x)
def flags (L : Word) : Word → Word → List Bool
  | [], _ => []
  | x :: X, R => wet L x (X ++ R) :: flags (L ++ [x]) X R
def water (X : Word) := flags [] X []
def runs (prev : Bool) : List Bool → ℕ
  | [] => 0
  | x :: xs => (if prev = false ∧ x = true then 1 else 0) + runs x xs
def count (X : Word) := runs false (water X)

lemma splitFlags (L X Y R : Word) :
    flags L (X ++ Y) R = flags L X (Y ++ R) ++ flags (L ++ X) Y R := by
  induction X generalizing L with
  | nil => simp [flags]
  | cons x X ih => simp [flags,ih]

lemma flagsRev (L X R : Word) :
    flags R.reverse X.reverse L.reverse = (flags L X R).reverse := by
  induction X generalizing L with
  | nil => simp [flags]
  | cons x X ih =>
    rw [List.reverse_cons,splitFlags]
    have e := ih (L ++ [x])
    simp only [List.reverse_append,List.reverse_singleton] at e
    rw [e]
    simp [flags,wet,high,and_comm,or_comm]

lemma runsAppend (p x : Bool) (X : List Bool) :
    runs p (X ++ [x]) =
      runs p X + (if (X.getLast?.getD p) = false ∧ x = true then 1 else 0) := by
  induction X generalizing p with
  | nil => cases p <;> cases x <;> simp [runs]
  | cons y X ih =>
    cases X with
    | nil => cases x <;> cases y <;> simp [runs]
    | cons z Z =>
      simp only [List.cons_append,runs] at *
      rw [ih y]; simp [add_assoc,List.getLast?_cons]

lemma revRuns (X : List Bool) :
    runs false X.reverse = runs false X := by
  induction X with
  | nil => rfl
  | cons x X ih =>
    rw [List.reverse_cons]
    have h := runsAppend false x X.reverse
    simp only [List.getLast?_reverse,ih] at h
    rw [h]
    cases X with
    | nil => cases x <;> simp [runs]
    | cons y Y => cases x <;> cases y <;> simp [runs] ; omega
lemma reverseCount (X : Word) : count X.reverse = count X := by
  unfold count water
  rw [← revRuns (flags [] X []),← flagsRev]; rfl

lemma highEq {A B : Word} (h : ∀ x, high A x ↔ high B x) (Y : Word) (x : ℕ) :
    high (A ++ Y) x ↔ high (B ++ Y) x := by
  have split : ∀ Z, high (Z ++ Y) x ↔ high Z x ∨ high Y x := by
    intro Z; simp only [high,List.mem_append,or_and_right,exists_or]
  rw [split,split,h]
lemma context (L L' X R R' : Word) (hl : ∀ x, high L x ↔ high L' x)
    (hr : ∀ x, high R x ↔ high R' x) : flags L X R = flags L' X R' := by
  induction X generalizing L L' with
  | nil => rfl
  | cons x X ih =>
    have e : high (X ++ R) x ↔ high (X ++ R') x := by
      simp only [high,List.mem_append,or_and_right,exists_or]
      exact or_congr Iff.rfl (hr x)
    simp only [flags,wet,hl,e,ih _ _ (highEq hl [x])]

lemma dryPair (L R : Word) (a b : ℕ) (ab : a < b) (low : ∀ y ∈ L, y < a) :
    count (L ++ a :: b :: R) = count (L ++ b :: R) := by
  have rh : ∀ x, high (a::b::R) x ↔ high (b::R) x := by
    intro x
    simp only [high,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    exact ⟨fun h => h.elim (fun t => Or.inl (t.trans ab)) id, Or.inr⟩
  have lh : ∀ x, high (L ++ [a,b]) x ↔ high (L ++ [b]) x := by
    intro x
    simp only [high,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_and_right,exists_or,exists_eq_left]
    exact or_congr Iff.rfl ⟨fun h => h.elim (fun t => t.trans ab) id, Or.inr⟩
  have d1 : ¬ high L a := by rintro ⟨y,m,e⟩; exact (low y m).not_ge e.le
  have d2 : ¬ high L b := by rintro ⟨y,m,e⟩; exact ((low y m).trans ab).not_ge e.le
  have d3 : ¬ high (L ++ [a]) b := by
    rintro ⟨y,m,e⟩
    simp at m
    rcases m with m|rfl
    · exact d2 ⟨_,m,e⟩
    · omega
  have dupe : ∀ (P Q : List Bool) p,
      runs p (P ++ false :: false :: Q) = runs p (P ++ false :: Q) := by
    intro P Q
    induction P with
    | nil => intro p; simp [runs]
    | cons x P ih => intro p; simp [runs,ih]
  unfold count water
  rw [splitFlags,splitFlags [] L (b::R)]
  simp only [List.append_nil,List.nil_append,flags, List.append_assoc,List.cons_append]
  rw [context [] [] L _ _ (fun _ => Iff.rfl) rh,context _ _ R [] [] lh (fun _ => Iff.rfl)]
  simp only [wet,d1,d2,d3,false_and,decide_false]
  exact dupe _ _ _
end
end Reservoir
end

section
namespace Reservoir
noncomputable section
def Perm (n : ℕ) (X : Word) := X.Nodup ∧ ∀ x, x ∈ X ↔ x < n
abbrev Perms (n : ℕ) := {X : Word // Perm n X}
def rise (q x : ℕ) := if x < q then x else x + 1
def dropRank (q x : ℕ) := if x < q then x else x - 1
lemma strict (q : ℕ) : StrictMono (rise q) := by
  intro x y h; unfold rise; split <;> split <;> omega
lemma undo (q x : ℕ) : dropRank q (rise q x) = x := by
  unfold dropRank rise; split_ifs <;> omega
lemma restore (q x : ℕ) (h : x ≠ q) : rise q (dropRank q x) = x := by
  unfold dropRank rise; split_ifs <;> omega
lemma cancelList (q : ℕ) (X : Word) : (X.map (rise q)).map (dropRank q) = X := by
  simp [List.map_map,Function.comp_def,undo]
lemma restoreList (q : ℕ) (X : Word) (h : q ∉ X) :
    (X.map (dropRank q)).map (rise q) = X := by
  rw [List.map_map]
  exact (List.map_congr_left (g := id) (fun x hx =>
    restore q x (by rintro rfl; contradiction))).trans (List.map_id _)

lemma permRise {n q : ℕ} (h : q < n) (L R : Word) :
    Perm (n+1) (L.map (rise q) ++ q :: R.map (rise q)) ↔ Perm n (L ++ R) := by
  have nq : q ∉ (L ++ R).map (rise q) := by
    rintro m
    obtain ⟨x,_,e⟩ := List.mem_map.mp m
    unfold rise at e; split at e <;> omega
  have e := List.perm_middle (a := q) (l₁ := L.map (rise q)) (l₂ := R.map (rise q))
  unfold Perm
  simp only [e.nodup_iff,e.mem_iff,← List.map_append,List.nodup_cons,nq,not_false_eq_true,
    true_and,List.nodup_map_iff (strict q).injective,List.mem_cons,List.mem_map]
  apply and_congr_right
  intro _
  constructor
  · intro f x
    have u := f (rise q x)
    constructor
    · intro m
      have z := u.mp (Or.inr ⟨x,m,rfl⟩)
      unfold rise at z; split at z <;> omega
    · intro lt
      rcases u.mpr (by unfold rise; split <;> omega) with z|⟨y,m,z⟩
      · unfold rise at z; split at z <;> omega
      · exact (strict q).injective z ▸ m
  · intro f x
    constructor
    · rintro (rfl|⟨y,m,rfl⟩)
      · omega
      · have := (f y).mp m
        unfold rise; split <;> omega
    · intro lt
      by_cases xq : x = q
      · exact Or.inl xq
      · exact Or.inr ⟨dropRank q x,(f _).mpr (by unfold dropRank;split <;> omega),restore _ _ xq⟩

lemma riseCount (q : ℕ) (X : Word) : count (X.map (rise q)) = count X := by
  have up : ∀ L x, high (L.map (rise q)) (rise q x) ↔ high L x := by
    intro L x
    simp [high,(strict q).lt_iff_lt]
  have aux : ∀ (Y L R : Word),
      flags (L.map (rise q)) (Y.map (rise q)) (R.map (rise q)) = flags L Y R := by
    intro Y
    induction Y with
    | nil => intros; rfl
    | cons x Y ih =>
      intro L R
      have e := ih (L++[x]) R
      simp only [List.map_append,List.map_cons,List.map_nil] at e
      simp only [List.map_cons,flags,wet,e]
      rw [← List.map_append,up,up]
  exact congrArg (runs false) (aux X [] [])

structure Asc (n : ℕ) where
  L : Word
  q : ℕ
  b : ℕ
  R : Word
  perm : Perm (n+1) (L ++ q::b::R)
  lt : q < b
  low : ∀ y ∈ L, y < q
variable {n : ℕ}
def Asc.word (a : Asc n) := a.L ++ a.q :: a.b :: a.R
lemma Asc.bound (a : Asc n) : a.q < n := by
  have h := (a.perm.2 a.b).mp (by simp)
  have := a.lt
  omega
lemma Asc.absent (a : Asc n) : a.q ∉ a.L ++ a.b :: a.R :=
  (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp a.perm.1)).1

def short (a : Asc n) := (a.L ++ a.b :: a.R).map (dropRank a.q)
lemma shortPerm (a : Asc n) : Perm n (short a) := by
  have h := a.absent
  rw [List.mem_append,not_or] at h
  unfold short
  rw [List.map_append,← permRise a.bound,restoreList _ _ h.1,restoreList _ _ h.2]
  exact a.perm
def del (a : Asc n) : Perms n × Fin n := (⟨short a,shortPerm a⟩,⟨a.q,a.bound⟩)
lemma preserve (a : Asc n) : count a.word = count (del a).1.val := by
  unfold Asc.word
  rw [dryPair _ _ _ _ a.lt a.low]
  change _ = count (short a)
  rw [← riseCount a.q (short a)]
  unfold short; rw [restoreList _ _ a.absent]

lemma locate {L R : Word} {b q : ℕ} (h : ∀ y ∈ L, y < q) (l : q ≤ b) :
    (L ++ b::R).takeWhile (fun x => decide (x < q)) = L := by
  rw [List.takeWhile_append_of_pos (fun y m => by simpa using h y m)]
  simp [List.takeWhile,l.not_gt]

lemma delInj : Function.Injective (@del n) := by
  intro a c e
  have eq : a.q = c.q := congrArg (fun x => x.2.val) e
  have ex : short a = short c := congrArg (fun x => x.1.val) e
  have same := congrArg (List.map (rise a.q)) ex
  unfold short at same
  rw [restoreList _ _ a.absent,eq,restoreList _ _ c.absent] at same
  have l := locate (R := a.R) a.low a.lt.le
  rw [eq,same,locate c.low c.lt.le] at l
  rw [l] at same
  have br := List.append_cancel_left same
  cases a; cases c
  simp_all

lemma first (X : Word) (q : ℕ) (h : q ∈ X) :
    ∃ L b R, X = L ++ b :: R ∧ (∀ y ∈ L, y < q) ∧ q ≤ b := by
  induction X with
  | nil => simp at h
  | cons x X ih =>
    by_cases qx : q ≤ x
    · exact ⟨[],x,X,rfl,by simp,qx⟩
    have m : q ∈ X := (List.mem_cons.mp h).resolve_left (by omega)
    obtain ⟨L,b,R,rfl,low,l⟩ := ih m
    refine ⟨x::L,b,R,rfl,?_,l⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · omega
    · exact low y m

lemma delSurj : Function.Surjective (@del n) := by
  rintro ⟨⟨X,p⟩,⟨q,hq⟩⟩
  obtain ⟨L,b,R,rfl,low,le⟩ := first X q ((p.2 q).mpr hq)
  have h := (permRise hq L (b::R)).mpr p
  let a : Asc n := ⟨L.map (rise q),q,rise q b,R.map (rise q),h,
    by unfold rise;split <;> omega,by
      intro y m
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
      simp [rise,low z mz]⟩
  refine ⟨a,Prod.ext (Subtype.ext ?_) rfl⟩
  change ((L.map (rise q) ++ (b::R).map (rise q)).map (dropRank q)) = _
  rw [← List.map_append,cancelList]

def ascEquiv (n : ℕ) : Asc n ≃ Perms n × Fin n :=
  Equiv.ofBijective del ⟨delInj,delSurj⟩

def dry (L : Word) (x y : ℕ) (R : Word) :=
  wet L x (y::R) = false ∧ wet (L++[x]) y R = false
lemma dryAsc {L R : Word} {x y : ℕ} (p : Perm (n+1) (L ++ x::y::R)) (lt : x < y) :
    dry L x y R ↔ ∀ z ∈ L, z < x := by
  constructor
  · intro h z m
    have ne := (List.nodup_append.mp p.1).2.2 z m x (by simp)
    by_contra! e
    have hh : high L x ∧ high (y::R) x := ⟨⟨z,m,by omega⟩,⟨y,by simp,lt⟩⟩
    have w := h.1
    simp [wet,hh] at w
  · intro low
    have h : ¬high L x := by rintro ⟨z,m,e⟩; have := low z m; omega
    have h' : ¬high (L++[x]) y := by
      rintro ⟨z,m,e⟩
      simp at m
      rcases m with m|rfl
      · have := low z m; omega
      · omega
    simp [dry,wet,h,h']
lemma dryRev (L R : Word) (x y : ℕ) : dry R.reverse y x L.reverse ↔ dry L x y R := by
  classical
  have tr : ∀ A B C D : Prop, (A ↔ C) → (B ↔ D) → (A ∧ B ↔ D ∧ C) := by grind
  have e : ∀ (P Q : Prop) [Decidable P] [Decidable Q], (P ↔ Q) → (decide P = false ↔ decide Q = false) := by
    intro P Q _ _ eq; simp [eq]
  unfold dry wet
  apply tr <;> apply e <;> apply tr <;> simp [high,or_comm]
lemma permRev (X : Word) : Perm n X.reverse ↔ Perm n X := by simp [Perm]
lemma revWord (L R : Word) (x y : ℕ) :
    (L ++ x::y::R).reverse = R.reverse ++ y::x::L.reverse := by simp [List.reverse_cons]

structure Gap (n : ℕ) where
  L : Word
  x : ℕ
  y : ℕ
  R : Word
  perm : Perm (n+1) (L ++ x::y::R)
  mark : dry L x y R
def Gap.word (g : Gap n) := g.L ++ g.x :: g.y :: g.R
def Gap.rev (g : Gap n) : Gap n :=
  ⟨g.R.reverse,g.y,g.x,g.L.reverse,by rw [← revWord,permRev];exact g.perm,
    (dryRev _ _ _ _).mpr g.mark⟩
lemma revRev (g : Gap n) : g.rev.rev = g := by cases g; simp [Gap.rev]
def asGap (a : Asc n) : Gap n :=
  ⟨a.L,a.q,a.b,a.R,a.perm,(dryAsc a.perm a.lt).mpr a.low⟩
def orient : Bool × Asc n → Gap n
  | (false,a) => asGap a
  | (true,a) => (asGap a).rev
lemma orientInj : Function.Injective (@orient n) := by
  have inj : Function.Injective (@asGap n) := by
    rintro ⟨L,q,b,R,p,h,l⟩ ⟨L',q',b',R',p',h',l'⟩ eq
    simp [asGap] at eq
    obtain ⟨rfl,rfl,rfl,rfl⟩ := eq
    rfl
  have ne : ∀ a b : Asc n, asGap a ≠ (asGap b).rev := by
    intro a b eq
    have e : a.q = b.b := congrArg Gap.x eq
    have f : a.b = b.q := congrArg Gap.y eq
    have := a.lt
    have := b.lt
    omega
  rintro ⟨s,a⟩ ⟨t,b⟩ eq
  cases s <;> cases t
  · rw [inj (show asGap a = asGap b from eq)]
  · exact (ne a b eq).elim
  · exact (ne b a eq.symm).elim
  · have e := congrArg Gap.rev (show (asGap a).rev = (asGap b).rev from eq)
    rw [revRev,revRev] at e
    rw [inj e]
lemma orientSurj : Function.Surjective (@orient n) := by
  have asc : ∀ g : Gap n, g.x < g.y → ∃ a : Asc n, asGap a = g :=
    fun g lt => ⟨⟨g.L,g.x,g.y,g.R,g.perm,lt,(dryAsc g.perm lt).mp g.mark⟩,rfl⟩
  intro g
  have ne : g.x ≠ g.y := by
    have h := (List.nodup_cons.mp (List.nodup_append.mp g.perm.1).2.1).1
    simp at h; exact h.1
  rcases ne.lt_or_gt with lt|lt
  · obtain ⟨a,e⟩ := asc g lt
    exact ⟨(false,a),e⟩
  · obtain ⟨a,e⟩ := asc g.rev lt
    exact ⟨(true,a),by rw [orient,e,revRev]⟩

def marked (n : ℕ) : Gap n ≃ Bool × (Perms n × Fin n) :=
  (Equiv.ofBijective orient ⟨orientInj,orientSurj⟩).symm.trans
    ((Equiv.refl Bool).prodCongr (ascEquiv n))

theorem markedPreserves (g : Gap n) :
    count g.word = count (marked n g).2.1.val := by
  obtain ⟨⟨s,a⟩,rfl⟩ := orientSurj g
  have e : marked n (orient (s,a)) = (s,del a) := by
    let o : Bool × Asc n ≃ Gap n := Equiv.ofBijective orient ⟨orientInj,orientSurj⟩
    change ((Equiv.refl Bool).prodCongr (ascEquiv n)) (o.symm (o (s,a))) = _
    rw [o.symm_apply_apply]; rfl
  rw [e]
  cases s with
  | false => exact preserve a
  | true =>
    change count (a.R.reverse ++ a.b :: a.q :: a.L.reverse) = _
    rw [← revWord,reverseCount]
    exact preserve a
end
end Reservoir
end

section
open Finset
open scoped Classical
noncomputable section
namespace Reservoir
instance permFinite (n : ℕ) : Finite (Perms n) := by
  let V := (List.range n).permutations.toFinset
  have m : ∀ a : Perms n, a.val ∈ V := by
    intro a
    apply List.mem_toFinset.mpr
    apply List.mem_permutations.mpr
    rw [List.perm_ext_iff_of_nodup a.property.1 List.nodup_range]
    exact fun x => (a.property.2 x).trans List.mem_range.symm
  exact Finite.of_injective (fun a : Perms n => (⟨a.val,m a⟩ : V))
    (fun _ _ h => Subtype.ext (congrArg (fun z : V => z.val) h))

noncomputable instance (n : ℕ) : Fintype (Perms n) := Fintype.ofFinite _
noncomputable instance (n : ℕ) : Fintype (Gap n) := Fintype.ofEquiv _ (marked n).symm

theorem weighted (n : ℕ) {M : Type} [AddCommMonoid M] (w : ℕ → M) :
    (∑ g : Gap n, w (count g.word)) = (2*n) • ∑ x : Perms n, w (count x.val) := by
  rw [Fintype.sum_equiv (marked n) _ (fun z => w (count z.2.1.val))
    (fun g => congrArg w (markedPreserves g))]
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,sum_nsmul,
    mul_smul,two_smul]

lemma zeroFlag (L R : Word) :
    water (L ++ 0 :: R) = flags [] L R ++ wet L 0 R :: flags L R [] := by
  unfold water
  rw [splitFlags]
  simp only [List.append_nil,List.nil_append,flags]
  have hr : ∀ x, high (0 :: R) x ↔ high R x := by
    intro x; simp [high,or_and_right,exists_or]
  have hl : ∀ x, high (L ++ [0]) x ↔ high L x := by
    intro x; simp [high,or_and_right,exists_or]
  rw [context [] [] L _ _ (fun _ => Iff.rfl) hr,context _ _ R [] [] hl (fun _ => Iff.rfl)]

lemma addWet (P Q : List Bool) (x y p : Bool) :
    runs p (P ++ x::true::y::Q) = runs p (P ++ x::y::Q) +
      (if x=false ∧ y=false then 1 else 0) := by
  induction P generalizing p with
  | nil => cases x <;> cases y <;> cases p <;> simp [runs] <;> omega
  | cons z P ih => simp [runs,ih,add_assoc]

lemma interior (L R : Word) (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
    count (L ++ x::0::y::R) = count (L ++ x::y::R) +
      (if dry L x y R then 1 else 0) := by
  have w : wet (L++[x]) 0 (y::R) = true := by
    have h : high (L++[x]) 0 ∧ high (y::R) 0 :=
      ⟨⟨x,by simp,hx⟩,⟨y,by simp,hy⟩⟩
    simp [wet,h]
  have e := zeroFlag (L++[x]) (y::R)
  rw [w,splitFlags [] L [x]] at e
  simp only [List.append_assoc,List.cons_append,List.nil_append,flags,List.append_nil] at e
  unfold count
  rw [e]
  unfold water
  rw [splitFlags [] L (x::y::R)]
  simp only [List.append_nil,List.nil_append,flags,dry,List.append_assoc,List.cons_append]
  rw [addWet]; congr 2

lemma edge (X : Word) : count (0::X) = count X ∧ count (X++[0]) = count X := by
  have l : ∀ Y : Word, count (0::Y) = count Y := by
    intro Y
    have h := zeroFlag [] Y
    simp [flags,wet,high] at h
    unfold count water at *
    simp [h,runs]
  refine ⟨l X,?_⟩
  rw [← reverseCount, List.reverse_append,List.reverse_singleton,List.singleton_append,l,reverseCount]
end Reservoir
end
end

section
open Finset
open scoped Classical
noncomputable section
namespace Reservoir
variable {n : ℕ}
structure Slot (n : ℕ) where
  L : Word
  R : Word
  perm : Perm (n+1) (L ++ R)
lemma len {X : Word} (h : Perm n X) : X.length = n := by
  have p := (List.perm_ext_iff_of_nodup h.1 List.nodup_range).mpr
    (fun x => (h.2 x).trans List.mem_range.symm)
  exact p.length_eq.trans List.length_range
def base (s : Slot n) : Perms (n+1) × Fin (n+2) :=
  (⟨s.L ++ s.R,s.perm⟩,⟨s.L.length,by have h := len s.perm; rw [List.length_append] at h;omega⟩)
lemma baseBij : Function.Bijective (@base n) := by
  constructor
  · rintro ⟨L,R,p⟩ ⟨M,S,t⟩ e
    have q : L ++ R = M ++ S := congrArg (fun z => z.1.val) e
    have h : L.length = M.length := congrArg (fun z => z.2.val) e
    obtain ⟨rfl,rfl⟩ := List.append_inj q h
    rfl
  · rintro ⟨⟨X,p⟩,⟨i,h⟩⟩
    refine ⟨⟨X.take i,X.drop i,by rwa [List.take_append_drop]⟩,Prod.ext (Subtype.ext
      (List.take_append_drop _ _)) (Fin.ext ?_)⟩
    change (X.take i).length = i
    rw [List.length_take,len p,min_eq_left (by omega)]
def raised (s : Slot n) : Perms (n+2) :=
  ⟨s.L.map (rise 0) ++ 0 :: s.R.map (rise 0),(permRise (Nat.zero_lt_succ n) _ _).mpr s.perm⟩
lemma raisedBij : Function.Bijective (@raised n) := by
  constructor
  · rintro ⟨L,R,p⟩ ⟨M,S,t⟩ e
    have q : L.map (rise 0) ++ 0 :: R.map (rise 0) =
        M.map (rise 0) ++ 0 :: S.map (rise 0) := congrArg Subtype.val e
    have takePos : ∀ X Y : Word, (X.map (rise 0) ++ 0 :: Y).takeWhile (fun x => decide (0 < x)) =
        X.map (rise 0) := by
      intro X Y
      rw [List.takeWhile_append_of_pos (by
        intro x m
        obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
        simp [rise])]
      simp [List.takeWhile]
    have eq := takePos L (R.map (rise 0))
    rw [q,takePos] at eq
    have inj := List.map_injective_iff.mpr (strict 0).injective
    obtain rfl := inj eq
    obtain rfl := inj (List.cons.inj (List.append_cancel_left q)).2
    rfl
  · rintro ⟨X,p⟩
    obtain ⟨L,R,rfl⟩ := List.append_of_mem ((p.2 0).mpr (by omega))
    have no := (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp p.1)).1
    rw [List.mem_append,not_or] at no
    have h : Perm (n+1) (L.map (dropRank 0) ++ R.map (dropRank 0)) := by
      rw [← permRise (Nat.zero_lt_succ n),restoreList _ _ no.1,restoreList _ _ no.2]
      exact p
    refine ⟨⟨_,_,h⟩,Subtype.ext ?_⟩
    simp only [raised,restoreList _ _ no.1,restoreList _ _ no.2]

instance : Fintype (Slot n) := Fintype.ofEquiv _ (Equiv.ofBijective base baseBij).symm
def place (g : Gap n) : Slot n := ⟨g.L ++ [g.x],g.y::g.R,by simpa using g.perm⟩
lemma placeInj : Function.Injective (@place n) := by
  rintro ⟨L,x,y,R,p,m⟩ ⟨M,z,t,S,u,v⟩ e
  have a : L ++ [x] = M ++ [z] := congrArg Slot.L e
  have b : y::R = t::S := congrArg Slot.R e
  obtain ⟨rfl,rfl⟩ := List.cons.inj b
  have le : L.length = M.length := by simpa using congrArg List.length a
  obtain ⟨rfl,c⟩ := List.append_inj a le
  obtain rfl := (List.cons.inj c).1
  rfl
lemma dryRise (L R : Word) (x y : ℕ) :
    dry (L.map (rise 0)) (rise 0 x) (rise 0 y) (R.map (rise 0)) ↔ dry L x y R := by
  have up : ∀ X z, high (X.map (rise 0)) (rise 0 z) ↔ high X z := by
    intro X z; simp [high,(strict 0).lt_iff_lt]
  have w : ∀ X Y z, wet (X.map (rise 0)) (rise 0 z) (Y.map (rise 0)) = wet X z Y := by
    intro X Y z; simp only [wet,up]
  have a := w L (y::R) x
  have b := w (L++[x]) R y
  simp only [List.map_append,List.map_cons,List.map_nil] at a b
  unfold dry;rw [a,b]
lemma insertInterior (L R : Word) (x y : ℕ) :
    count ((L++[x]).map (rise 0) ++ 0 :: (y::R).map (rise 0)) =
      count (L ++ x::y::R) + if dry L x y R then 1 else 0 := by
  have z : ∀ x, 0 < rise 0 x := by simp [rise]
  have e := riseCount 0 (L ++ x::y::R)
  simp only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append] at *
  rw [interior _ _ _ _ (z x) (z y),e,dryRise]

lemma placed (g : Gap n) :
    count (raised (place g)).val = count g.word + 1 ∧ (base (place g)).1.val = g.word := by
  constructor
  · exact (insertInterior _ _ _ _).trans (by rw [ite_eq_left g.mark]; rfl)
  · simp [base,place,Gap.word]

lemma unplaced (s : Slot n) (no : s ∉ univ.image place) :
    count (raised s).val = count (base s).1.val := by
  rcases s with ⟨L,R,p⟩
  change count (L.map (rise 0) ++ 0 :: R.map (rise 0)) = count (L++R)
  cases L using List.reverseRecOn with
  | nil => exact (edge _).1.trans (riseCount 0 R)
  | append_singleton L x _ =>
    cases R with
    | nil =>
      rw [List.append_nil]
      exact (edge _).2.trans (riseCount 0 _)
    | cons y R =>
      have nd : ¬dry L x y R := by
        intro h
        exact no (mem_image.mpr ⟨⟨L,x,y,R,by simpa using p,h⟩,mem_univ _,rfl⟩)
      rw [insertInterior,ite_eq_right nd,Nat.add_zero,List.append_assoc,List.singleton_append]

def total (n : ℕ) {M : Type} [AddCommGroup M] (w : ℕ → M) := ∑ x : Perms n, w (count x.val)

theorem recurrence (n : ℕ) {M : Type} [AddCommGroup M] (w : ℕ → M) :
    total (n+2) w = (n+2) • total (n+1) w + (2*n) • total n (fun r => w (r+1) - w r) := by
  let f := fun s : Slot n => w (count (raised s).val)
  let g := fun s : Slot n => w (count (base s).1.val)
  have a : ∑ s, f s = total (n+2) w :=
    Equiv.sum_comp (Equiv.ofBijective raised raisedBij) (fun x => w (count x.val))
  have b : ∑ s, g s = (n+2) • total (n+1) w := by
    have e := Equiv.sum_comp (Equiv.ofBijective (@base n) baseBij)
      (fun x => w (count x.1.val))
    unfold g
    change ∑ s, w (count ((Equiv.ofBijective (@base n) baseBij) s).1.val) = _
    rw [e,Fintype.sum_prod_type]
    simp [total,sum_nsmul]
  have c : ∑ s, (f s - g s) = (2*n) • total n (fun r => w (r+1) - w r) := by
    rw [← sum_subset (subset_univ (univ.image (@place n))) (fun s _ ns =>
      sub_eq_zero.mpr (congrArg w (unplaced s ns))),sum_image placeInj.injOn]
    unfold total
    rw [← weighted n (fun r => w (r+1) - w r)]
    apply sum_congr rfl
    intro x _
    rw [(placed x).1,(placed x).2]
  rw [sum_sub_distrib,a,b] at c
  rw [← c,add_comm ((n+2) • total (n+1) w),sub_add_cancel]

theorem pgf (n : ℕ) {K : Type} [CommRing K] (t : K) :
    total (n+2) (fun r => t^r) =
      (n+2 : K) * total (n+1) (fun r => t^r) +
      (2*n : K) * (t-1) * total n (fun r => t^r) := by
  rw [recurrence]
  have h : ∀ r : ℕ, t^(r+1) - t^r = (t-1)*t^r := by
    intro r; rw [pow_succ,mul_comm,sub_mul,one_mul]
  simp only [h,total,← mul_sum,nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_assoc]
end Reservoir
end
end

section
open Finset Filter Topology
noncomputable section
namespace Reservoir
def a (n : ℕ) : ℝ := 2*n/((n+2)*(n+1))
lemma a0 : a 0 = 0 := by simp [a]
lemma anon (n : ℕ) : 0 ≤ a n := by unfold a; positivity
lemma ale (n : ℕ) : a n ≤ 2/(n+1) := by
  unfold a; field_simp; linarith
lemma small (n : ℕ) : a n ≤ 1 := by
  unfold a; field_simp; nlinarith
lemma dec (n : ℕ) : a (n+1) ≤ 2/((n:ℝ)+2) := by
  convert ale (n+1) using 1
  push_cast;ring
def room (n : ℕ) : ℝ := 1-1/((n:ℝ)+1)
lemma roomStep (n : ℕ) :
    a (n+1)^2 + 2*a (n+1)*a n ≤ 12 * (room (n+1) - room n) := by
  have p := anon n
  have q := anon (n+1)
  have e : a (n+1) ≤ 2/((n:ℝ)+1) := (dec n).trans
    (by field_simp;linarith)
  have h := mul_le_mul (dec n) e q (by positivity)
  have k := mul_le_mul (dec n) (ale n) p (by positivity)
  calc
    _ ≤ 3 * (2/((n:ℝ)+2)*(2/(n+1))) := by linarith
    _ = _ := by unfold room;push_cast;field_simp;ring

variable {K : Type} [Field K] [CharZero K]
def avg (n : ℕ) (w : ℕ → K) := total (n+1) w / ((n+1).factorial : K)
@[instance_reducible] def uniqueOne : Unique (Perms 1) := by
  let z : Perms 1 := ⟨[0],by simp [Perm]⟩
  refine ⟨⟨z⟩,?_⟩
  rintro ⟨l,h⟩
  have e := len h
  have m := (h.2 0).mpr (by decide)
  cases l with
  | nil => simp at e
  | cons x l =>
    simp at e;subst l
    simp at m;subst x;rfl
omit [CharZero K] in
lemma avgZero (w : ℕ → K) : avg 0 w = w 0 := by
  let _ := uniqueOne
  have e : ∀ x : Perms 1, count x.val = 0 := by
    intro x;rw [uniqueOne.uniq x]
    change count [0] = 0
    simp [count,water,flags,runs,wet,high]
  simp [avg,total,e]
lemma avgOne (w : ℕ → K) : avg 1 w = w 0 := by
  have e := avgZero w
  simp [avg] at e
  unfold avg
  rw [show 1+1=0+2 from rfl,recurrence]
  simp [e,Nat.factorial]

lemma avgRec (n : ℕ) (w : ℕ → K) :
    avg (n+2) w = avg (n+1) w + (2*((n:K)+1)/((n+3)*(n+2))) *
      avg n (fun r => w (r+1)-w r) := by
  unfold avg
  rw [show n+2+1 = n+1+2 by omega,recurrence (n+1),nsmul_eq_mul,nsmul_eq_mul,
    Nat.factorial_succ (n+1+1),Nat.factorial_succ (n+1)]
  push_cast
  have hn : ((n+1).factorial:K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have x : (n:K)+1+1 ≠ 0 := by exact_mod_cast (show n+1+1 ≠ 0 by omega)
  have y : (n:K)+1+1+1 ≠ 0 := by exact_mod_cast (show n+1+1+1 ≠ 0 by omega)
  rw [show (n:K)+3=n+1+1+1 by ring,show (n:K)+2=n+1+1 by ring]
  field_simp;ring

lemma avgConst (n : ℕ) (c : K) : avg n (fun _ => c) = c := by
  induction n using Nat.twoStepInduction with
  | zero => exact avgZero _
  | one => exact avgOne _
  | more n h j =>
    rw [avgRec,j];simp [avg,total]

lemma realRec (n : ℕ) (w : ℕ → ℝ) :
    avg (n+2) w = avg (n+1) w + a (n+1) * avg n (fun r => w (r+1)-w r) := by
  rw [avgRec];unfold a;push_cast;ring

def mu (n : ℕ) := avg n (fun r => (r:ℝ))
def fac (n : ℕ) := avg n (fun r => (r:ℝ)*(r-1:ℝ))
def V (n : ℕ) := fac n + mu n - mu n^2
lemma muStep (n : ℕ) : mu (n+1) = mu n + a n := by
  cases n with
  | zero => simp [mu,avgZero,avgOne,a0]
  | succ n =>
    unfold mu
    rw [realRec]
    simp [avgConst]
lemma facStep (n : ℕ) : fac (n+2) = fac (n+1) + 2*a (n+1)*mu n := by
  unfold fac mu
  rw [realRec]
  have e : ∀ r : ℕ, ((↑(r+1 : ℕ):ℝ)*((↑(r+1 : ℕ):ℝ)-1) - r*(r-1:ℝ)) = 2*r := by
    intro r;push_cast;ring
  simp only [e,avg,total,← mul_sum];ring
lemma Vstep (n : ℕ) : mu (n+2)-V (n+2) = mu (n+1)-V (n+1) + a (n+1)^2 + 2*a (n+1)*a n := by
  unfold V;rw [facStep,muStep (n+1),muStep n];ring
lemma boundV (n : ℕ) : 0 ≤ mu (n+1) - V (n+1) ∧ mu (n+1) - V (n+1) ≤ 12*room n := by
  induction n with
  | zero => norm_num [mu,V,fac,avgOne,room]
  | succ n ih =>
    rw [Vstep]
    exact ⟨by have := anon n; have := anon (n+1); have := ih.1; positivity,
      by linarith [ih.2,roomStep n]⟩
lemma defect (n : ℕ) : |mu n - V n| ≤ 12 := by
  cases n with
  | zero => norm_num [mu,V,fac,avgZero]
  | succ n =>
    rw [abs_of_nonneg (boundV n).1]
    exact (boundV n).2.trans (by unfold room;have : 0 ≤ 1 / ((n:ℝ)+1) := (by positivity);linarith)

lemma muGrow : Tendsto mu atTop atTop := by
  have cmp (n : ℕ) : (∑ i ∈ range n, (1:ℝ)/(i+1)) - 2 ≤ mu n := by
    induction n with
    | zero => norm_num [mu,avgZero]
    | succ n ih =>
      rw [sum_range_succ,muStep]
      by_cases v : 2 ≤ n
      · have : (1:ℝ)/(n+1) ≤ a n := by
          unfold a;field_simp; exact_mod_cast (show n+2 ≤ n*2 by omega)
        linarith
      · have : n=0 ∨ n=1 := by omega
        rcases this with rfl|rfl <;> norm_num [sum_range_succ,mu,avgZero,avgOne,a]
  apply tendsto_atTop.2
  intro l
  filter_upwards [Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually (eventually_ge_atTop (l+2))] with n hn
  linarith [cmp n]

lemma varGrow : Tendsto V atTop atTop := by
  apply tendsto_atTop.2
  intro l
  filter_upwards [muGrow.eventually (eventually_ge_atTop (l+12))] with n hn
  linarith [(abs_le.mp (defect n)).2]

lemma cardPerm (n : ℕ) : Fintype.card (Perms (n+1)) = (n+1).factorial := by
  have h := avgConst n (1:ℝ)
  unfold avg total at h
  have nz : ((n+1).factorial:ℝ) ≠ 0 := by positivity
  rw [div_eq_iff nz] at h
  simp at h
  exact_mod_cast h

lemma variance (n : ℕ) : V n = avg n (fun r => ((r:ℝ)-mu n)^2) := by
  have s (r : ℕ) : ((r:ℝ)-mu n)^2 = (r:ℝ)*(r-1:ℝ)+(1-2*mu n)*r + (mu n)^2 := by ring
  simp only [s,avg,total,sum_add_distrib,← mul_sum,add_div, mul_div_assoc]
  have z := avgConst n ((mu n)^2)
  unfold avg total at z
  rw [z]
  change V n = fac n + (1-2*mu n)*mu n + mu n^2
  unfold V;ring
end Reservoir
end
end

section
open Complex Finset
noncomputable section
namespace Reservoir
def poly (n : ℕ) (z : ℂ) := avg n (fun r => z^r)
lemma polyRec (n : ℕ) (z : ℂ) :
    poly (n+2) z = poly (n+1) z + (a (n+1) * (z-1)) * poly n z := by
  unfold poly;rw [avgRec]
  have e : ∀ i : ℕ, z^(i+1)-z^i = (z-1)*z^i := by intro i;ring
  simp only [e,avg,total,← mul_sum,a]
  push_cast;ring

variable {z : ℂ}
lemma polyBd (n : ℕ) (unit : ‖z‖ = 1) : ‖poly n z‖ ≤ 1 := by
  unfold poly avg total
  rw [norm_div,Complex.norm_natCast,div_le_one (by positivity)]
  apply (norm_sum_le _ _).trans
  simp [norm_pow,unit,cardPerm]

lemma jump (n : ℕ) (unit : ‖z‖ = 1) :
    ‖poly (n+1) z - poly n z‖ ≤ a n * ‖z-1‖ := by
  cases n with
  | zero => simp [poly,avgOne,avgZero,a0]
  | succ n =>
    rw [polyRec,add_sub_cancel_left,norm_mul,norm_mul,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (anon _)]
    exact mul_le_of_le_one_right (mul_nonneg (anon _) (norm_nonneg _)) (polyBd n unit)

lemma oneStep (n : ℕ) (unit : ‖z‖ = 1) (near : ‖z-1‖ ≤ 1) :
    ‖poly (n+2) z - cexp (a (n+1) * (z-1)) * poly (n+1) z‖ ≤
      12 * (room (n+1) - room n) * ‖z-1‖^2 := by
  let w : ℂ := a (n+1) * (z-1)
  have ew : ‖w‖ = a (n+1) * ‖z-1‖ := by
    rw [show w = _ from rfl,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (anon _)]
  have wn : ‖w‖ ≤ 1 := by rw [ew]; exact (mul_le_of_le_one_left (norm_nonneg _) (small _)).trans near
  have ep := norm_exp_sub_one_sub_id_le wn
  have j := jump n unit
  rw [norm_sub_rev] at j
  rw [polyRec]
  change ‖poly (n+1) z + w * poly n z - cexp w * poly (n+1) z‖ ≤ _
  rw [show poly (n+1) z + w * poly n z - cexp w * poly (n+1) z =
    w * (poly n z-poly (n+1) z) - (cexp w-1-w)*poly (n+1) z by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul w,norm_mul (cexp w-1-w)]
  have p := mul_le_mul ep (polyBd (n+1) unit) (norm_nonneg _) (sq_nonneg _)
  apply (add_le_add (mul_le_mul_of_nonneg_left j (norm_nonneg _)) p).trans
  rw [ew]
  have h := roomStep n
  have u := mul_nonneg (anon (n+1)) (anon n)
  have v := mul_le_mul_of_nonneg_right
    (show a (n+1)^2+a (n+1)*a n ≤ 12*(room (n+1)-room n) by linarith) (sq_nonneg ‖z-1‖)
  linarith

lemma approx (n : ℕ) (unit : ‖z‖ = 1) (near : ‖z-1‖ ≤ 1) :
    ‖poly (n+1) z - cexp (mu (n+1) * (z-1))‖ ≤ 12 * room n * ‖z-1‖^2 := by
  induction n with
  | zero => simp [poly,mu,avgOne,room]
  | succ n ih =>
    let e := cexp (a (n+1) * (z-1))
    have bd : ‖e‖ ≤ 1 := by
      unfold e
      rw [norm_exp,Real.exp_le_one_iff,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,sub_re,one_re]
      exact mul_nonpos_of_nonneg_of_nonpos (anon _) (sub_nonpos.mpr ((re_le_norm z).trans unit.le))
    have ed : cexp (mu (n+1+1)*(z-1)) = e * cexp (mu (n+1)*(z-1)) := by
      rw [muStep (n+1),ofReal_add,add_mul,exp_add,mul_comm]
    rw [ed]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (e*poly (n+1) z) _).trans
    rw [← mul_sub,norm_mul]
    have b := (mul_le_of_le_one_left (norm_nonneg _) bd).trans ih
    exact (add_le_add (oneStep n unit near) b).trans (by apply le_of_eq;ring)

lemma uniformApprox (n : ℕ) (unit : ‖z‖ = 1) (near : ‖z-1‖ ≤ 1) :
    ‖poly n z - cexp (mu n * (z-1))‖ ≤ 12 * ‖z-1‖^2 := by
  cases n with
  | zero => simp [poly,mu,avgZero]
  | succ n =>
    apply (approx n unit near).trans
    have r : room n ≤ 1 := sub_le_self _ (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) r) (sq_nonneg _)
end Reservoir
end
end

section
open Complex Finset Filter Topology
noncomputable section
namespace Reservoir
def u (t : ℝ) (n : ℕ) : ℂ := ↑(t / Real.sqrt (V n)) * I
lemma u0 (t : ℝ) : Tendsto (u t) atTop (𝓝 0) := by
  have h := (((tendsto_const_nhds (x := t)).div_atTop
    (Real.tendsto_sqrt_atTop.comp varGrow)).ofReal).mul_const I
  rw [ofReal_zero,zero_mul] at h
  exact h

lemma scale (t : ℝ) (n : ℕ) (h : 0 < V n) : (V n : ℂ) * u t n ^ 2 = -(t:ℂ)^2 := by
  have z : ((V n):ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [u,mul_pow,I_sq,ofReal_div,div_pow,← ofReal_pow (Real.sqrt _),Real.sq_sqrt h.le]
  field_simp

lemma taylor (z : ℂ) :
    ‖cexp z - 1 - z - z^2/2‖ ≤ ‖z‖^3 * Real.exp ‖z‖ := by
  have h := norm_exp_sub_sum_le_norm_mul_exp z 3
  norm_num [sum_range_succ,Nat.factorial] at h
  convert h using 2;ring

lemma gaussianExponent (t : ℝ) :
    Tendsto (fun n => (V n:ℂ)*(cexp (u t n)-1-u t n)) atTop (𝓝 (-(t:ℂ)^2/2)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z := (u0 t).norm
  rw [norm_zero] at z
  have h := (z.const_mul ‖-(t:ℂ)^2‖).mul z.rexp
  simp only [mul_zero,zero_mul] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ h
  filter_upwards [varGrow.eventually (eventually_gt_atTop 0)] with n hn
  have e := scale t n hn
  rw [← e,mul_div_assoc,← mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_left (taylor _) (norm_nonneg _)).trans
  rw [norm_mul,norm_pow]
  exact le_of_eq (by ring)

lemma exponent (t : ℝ) :
    Tendsto (fun n => (mu n:ℂ)*(cexp (u t n)-1-u t n)) atTop (𝓝 (-(t:ℂ)^2/2)) := by
  have h := (((u0 t).cexp.sub_const 1).sub (u0 t)).norm
  simp only [exp_zero,sub_self,norm_zero] at h
  have l : Tendsto (fun n => ((mu n:ℂ)-(V n:ℂ))*(cexp (u t n)-1-u t n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have z := h.const_mul 12
    rw [mul_zero] at z
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
    exact Eventually.of_forall (fun n => by
      rw [norm_mul,← ofReal_sub,norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (defect n) (norm_nonneg _))
  have p := l.add (gaussianExponent t)
  rw [zero_add] at p
  apply p.congr'
  exact Eventually.of_forall (fun _ => by ring)

def centered (t : ℝ) (n : ℕ) := cexp (-(mu n:ℂ)*u t n) * poly n (cexp (u t n))
lemma charLimit (t : ℝ) :
    Tendsto (centered t) atTop (𝓝 (cexp (-(t:ℂ)^2/2))) := by
  have near := ((u0 t).cexp.sub_const 1).norm
  simp only [exp_zero,sub_self,norm_zero] at near
  have err : Tendsto (fun n => centered t n - cexp ((mu n:ℂ)*(cexp (u t n)-1-u t n)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have z := (near.pow 2).const_mul 12
    norm_num at z
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
    filter_upwards [near.eventually_lt_const zero_lt_one] with n hn
    have e : (mu n:ℂ)*(cexp (u t n)-1-u t n) =
        -(mu n:ℂ)*u t n + (mu n:ℂ)*(cexp (u t n)-1) := by ring
    have w : ‖cexp (-(mu n:ℂ)*u t n)‖ = 1 := by
      rw [u,← mul_assoc,← ofReal_neg,← ofReal_mul,norm_exp_ofReal_mul_I]
    rw [centered,e,exp_add,← mul_sub,norm_mul,w,one_mul]
    exact uniformApprox n (norm_exp_ofReal_mul_I _) hn.le
  have h := err.add (exponent t).cexp
  rw [zero_add] at h
  exact h.congr' (Eventually.of_forall fun _ => sub_add_cancel _ _)
end Reservoir
end
end

section
open Complex Finset Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Reservoir
lemma third (n : ℕ) : a n ≤ 1/3 := by
  cases n with
  | zero => rw [a0];norm_num
  | succ n =>
    unfold a;push_cast;field_simp
    by_cases h : n = 0
    · subst n;norm_num
    · have h' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
      nlinarith
lemma varPositive (n : ℕ) : 0 < V (n+2) := by
  induction n with
  | zero =>
    have e := Vstep 0
    rw [muStep 1] at e
    have z : V 1 = 0 := by simp [V,mu,fac,avgOne]
    norm_num [a,z] at e
    linarith
  | succ n ih =>
    have e := Vstep (n+1)
    rw [muStep (n+1+1)] at e
    have p : 0 ≤ a (n+2)*(1-a (n+2)-2*a (n+1)) :=
      mul_nonneg (anon _) (by linarith [third (n+2),third (n+1)])
    linarith

def standardized (n : ℕ) (s : Perms (n+1)) :=
  ((count s.val:ℝ) - mu n) / Real.sqrt (V n)
def law (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨((↑(n+1).factorial : ENNReal)⁻¹) •
    ∑ s : Perms (n+1), Measure.dirac (standardized n s), by
    rw [isProbabilityMeasure_iff,smul_apply,sum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),sum_const,card_univ,cardPerm,
      nsmul_eq_mul,mul_one,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩

lemma lawChar (t : ℝ) (n : ℕ) : charFun (law n : Measure ℝ) t = centered t n := by
  rw [charFun_apply_real,law,ProbabilityMeasure.coe_mk,integral_smul_measure,
    integral_finsetSum_measure (by intros;exact integrable_dirac (by finiteness))]
  simp only [integral_dirac,ENNReal.toReal_inv,ENNReal.toReal_natCast,real_smul,
    ofReal_inv,ofReal_natCast]
  unfold centered poly avg total
  rw [div_eq_mul_inv,← mul_assoc,mul_comm _ (↑(n+1).factorial : ℂ)⁻¹]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  dsimp only
  rw [← exp_natCast_mul,← exp_add]
  unfold standardized u
  push_cast
  congr 1
  ring

def normal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

theorem reservoirCLT : Tendsto law atTop (𝓝 normal) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  simp only [lawChar,normal,ProbabilityMeasure.coe_mk,charFun_gaussianReal]
  have e : cexp ((t:ℂ) * ↑(0:ℝ) * I - ↑((↑(1:NNReal)):ℝ) * (t:ℂ)^2/2) =
      cexp (-(t:ℂ)^2/2) := by simp [neg_div]
  rw [e];exact charLimit t

def standardLaw (m : ℕ) := law (m-1)

theorem atLength (n : ℕ) : (standardLaw (n+1) : Measure ℝ) =
    ((↑(n+1).factorial : ENNReal)⁻¹) • ∑ s : Perms (n+1), Measure.dirac
    (((count s.val:ℝ)-mu n) / Real.sqrt (avg n (fun r => ((r:ℝ)-mu n)^2))) := by
  rw [← variance];rfl

theorem conjecture : Tendsto standardLaw atTop (𝓝 normal) :=
  reservoirCLT.comp (tendsto_sub_atTop_nat 1)
end Reservoir
end
end

#print axioms Reservoir.conjecture
#print axioms Reservoir.atLength
#print axioms Reservoir.cardPerm
#print axioms Reservoir.varPositive
