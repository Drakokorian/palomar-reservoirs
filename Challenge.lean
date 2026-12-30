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

namespace Reservoir
open Complex Finset Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
noncomputable section

/-- A row of column heights. -/
abbrev Word := List ℕ

/-- The list contains a column higher than x. -/
def high (L : Word) (x : ℕ) := ∃ y ∈ L, x < y

/-- The column has a higher column on either side. -/
def wet (L : Word) (x : ℕ) (R : Word) : Bool := decide (high L x ∧ high R x)

/-- Wet columns in the middle list, taking both exterior lists into account. -/
def flags (L : Word) : Word → Word → List Bool
  | [], _ => []
  | x :: X, R => wet L x (X ++ R) :: flags (L ++ [x]) X R

/-- All wet columns of an isolated row. -/
def water (X : Word) := flags [] X []

/-- Count transitions from dry to wet, starting with the given preceding flag. -/
def runs (prev : Bool) : List Bool → ℕ
  | [] => 0
  | x :: xs => (if prev = false ∧ x = true then 1 else 0) + runs x xs

/-- The number of maximal runs of wet columns. -/
def count (X : Word) := runs false (water X)

/-- Each height from zero through n minus one occurs exactly once. -/
def Perm (n : ℕ) (X : Word) := X.Nodup ∧ ∀ x, x ∈ X ↔ x < n

/-- The finite sample space of permutations of length n. -/
abbrev Perms (n : ℕ) := {X : Word // Perm n X}

/-- There are finitely many permutations, by inclusion in the list of all rearrangements. -/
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

/-- Enumeration used for uniform finite sums. -/
noncomputable instance (n : ℕ) : Fintype (Perms n) := Fintype.ofFinite _

/-- Sum of the given weight over the permutation sample space. -/
def total (n : ℕ) {M : Type} [AddCommGroup M] (w : ℕ → M) := ∑ x : Perms n, w (count x.val)

variable {K : Type} [Field K] [CharZero K]
/-- Uniform average over permutations of length n + 1. -/
def avg (n : ℕ) (w : ℕ → K) := total (n+1) w / ((n+1).factorial : K)

/-- Expected number of reservoirs. -/
def mu (n : ℕ) := avg n (fun r => (r:ℝ))

/-- Second factorial moment of the count. -/
def fac (n : ℕ) := avg n (fun r => (r:ℝ)*(r-1:ℝ))

/-- Variance computed from the first two factorial moments. -/
def V (n : ℕ) := fac n + mu n - mu n^2

/-- Normalization of the finite uniform distribution. -/
lemma cardPerm (n : ℕ) : Fintype.card (Perms (n+1)) = (n+1).factorial := by sorry

/-- The standard deviation is nonzero at every length at least three. -/
lemma varPositive (n : ℕ) : 0 < V (n+2) := by sorry

/-- Count centered at its mean and divided by its standard deviation. -/
def standardized (n : ℕ) (s : Perms (n+1)) :=
  ((count s.val:ℝ) - mu n) / Real.sqrt (V n)

/-- Uniform mixture of point masses of the standardized counts for length n + 1. -/
def law (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨((↑(n+1).factorial : ENNReal)⁻¹) •
    ∑ s : Perms (n+1), Measure.dirac (standardized n s), by
    rw [isProbabilityMeasure_iff,smul_apply,sum_apply]
    simp only [Measure.dirac_apply_of_mem (Set.mem_univ _),sum_const,card_univ,cardPerm,
      nsmul_eq_mul,mul_one,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩

/-- The centered Gaussian probability measure of variance one. -/
def normal : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1,inferInstance⟩

/-- The standardized law indexed by length. At length zero we use the length-one law. -/
def standardLaw (m : ℕ) := law (m-1)

/-- The same measure with variance expressed as the average squared deviation. -/
theorem atLength (n : ℕ) : (standardLaw (n+1) : Measure ℝ) =
    ((↑(n+1).factorial : ENNReal)⁻¹) • ∑ s : Perms (n+1), Measure.dirac
    (((count s.val:ℝ)-mu n) / Real.sqrt (avg n (fun r => ((r:ℝ)-mu n)^2))) := by sorry

/-- Weak convergence of the standardized reservoir count to the standard normal law. -/
theorem conjecture : Tendsto standardLaw atTop (𝓝 normal) := by sorry
end
end Reservoir
