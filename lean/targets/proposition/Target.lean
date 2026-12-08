import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-- The increasing sequences partition the positive integers and satisfy the equation in §5. -/
structure KimberlingMosesConjecture19.ComplementarySolution (a b : ℕ → ℕ) : Prop where
  a_strict : StrictMono a
  b_strict : StrictMono b
  a_pos : ∀ n, 0 < a n
  b_pos : ∀ n, 0 < b n
  disjoint : ∀ i j, a i ≠ b j
  covers : ∀ x, 0 < x → x ∈ Set.range a ∪ Set.range b
  b_zero : b 0 = 1
  equation : ∀ n, a n = b n + b (2 * n)

/-- The proportion of the first `N` terms of `s i = b (3 * i + 1)` in the lower branch. -/
noncomputable def KimberlingMosesConjecture19.lowerProportion (b : ℕ → ℕ) (N : ℕ) : ℝ :=
  ((Finset.range N).filter (fun i => b (3 * i + 1) = 4 * i + 2)).card / (N : ℝ)

/-- Kimberling and Moses, §5, Conjecture 19. -/
def wishpool_target_prop : Prop :=
  ∀ a b : ℕ → ℕ, KimberlingMosesConjecture19.ComplementarySolution a b →
    Filter.Tendsto (KimberlingMosesConjecture19.lowerProportion b)
      Filter.atTop (nhds (2 / 5 : ℝ))
