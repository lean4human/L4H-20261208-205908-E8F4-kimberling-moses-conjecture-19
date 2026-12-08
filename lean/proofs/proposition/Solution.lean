import Target
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic


open Filter Finset

/-- The lower branch is a zero-one sequence with a recursion on smaller indices. -/
private def branch (n : ℕ) : Bool :=
  if n % 3 = 0 then false
  else if n % 3 = 1 then !(branch (n / 3))
  else !(branch (2 * (n / 3) + 1))
termination_by n
decreasing_by all_goals omega

private theorem branch_zero (i : ℕ) : branch (3 * i) = false := by
  rw [branch]
  simp

private theorem branch_one (i : ℕ) : branch (3 * i + 1) = !branch i := by
  rw [branch]
  have hm : (3 * i + 1) % 3 = 1 := by omega
  have hd : (3 * i + 1) / 3 = i := by omega
  simp [hm, hd]

private theorem branch_two (i : ℕ) : branch (3 * i + 2) = !branch (2 * i + 1) := by
  rw [branch]
  have hm : (3 * i + 2) % 3 = 2 := by omega
  have hd : (3 * i + 2) / 3 = i := by omega
  simp [hm, hd]

private def modelA (i : ℕ) : ℕ := if branch i then 4 * i + 3 else 4 * i + 2

private def modelB (n : ℕ) : ℕ :=
  if n % 3 = 0 then 4 * (n / 3) + 1
  else if n % 3 = 2 then 4 * (n / 3) + 4
  else if branch (n / 3) then 4 * (n / 3) + 2 else 4 * (n / 3) + 3

private theorem modelA_bounds (i : ℕ) : 4 * i + 2 ≤ modelA i ∧ modelA i ≤ 4 * i + 3 := by
  unfold modelA
  split <;> omega

private theorem modelB_zero (i : ℕ) : modelB (3 * i) = 4 * i + 1 := by
  have hm : (3 * i) % 3 = 0 := by omega
  have hd : (3 * i) / 3 = i := by omega
  simp [modelB, hm, hd]

private theorem modelB_one (i : ℕ) :
    modelB (3 * i + 1) = if branch i then 4 * i + 2 else 4 * i + 3 := by
  have hm : (3 * i + 1) % 3 = 1 := by omega
  have hd : (3 * i + 1) / 3 = i := by omega
  simp [modelB, hm, hd]

private theorem modelB_two (i : ℕ) : modelB (3 * i + 2) = 4 * i + 4 := by
  have hm : (3 * i + 2) % 3 = 2 := by omega
  have hd : (3 * i + 2) / 3 = i := by omega
  simp [modelB, hm, hd]

private theorem modelB_bounds (n : ℕ) : 4 * (n / 3) + 1 ≤ modelB n ∧ modelB n ≤ 4 * (n / 3) + 4 := by
  unfold modelB
  split
  · omega
  split
  · omega
  split <;> omega

private theorem modelB_strict : StrictMono modelB := by
  apply strictMono_nat_of_lt_succ
  intro n
  let i := n / 3
  have hn : n = 3 * i ∨ n = 3 * i + 1 ∨ n = 3 * i + 2 := by dsimp [i]; omega
  rcases hn with hn | hn | hn
  · rw [hn, modelB_zero, modelB_one]
    split <;> omega
  · rw [hn, show 3 * i + 1 + 1 = 3 * i + 2 by omega, modelB_one, modelB_two]
    split <;> omega
  · rw [hn, show 3 * i + 2 + 1 = 3 * (i + 1) by omega, modelB_two, modelB_zero]
    omega

private theorem model_disjoint (i j : ℕ) : modelA i ≠ modelB j := by
  intro heq
  obtain ⟨ha₁, ha₂⟩ := modelA_bounds i
  obtain ⟨hb₁, hb₂⟩ := modelB_bounds j
  have hblock : j / 3 = i := by omega
  have hj : j = 3 * i ∨ j = 3 * i + 1 ∨ j = 3 * i + 2 := by omega
  rcases hj with hj | hj | hj
  · rw [hj, modelB_zero] at heq
    omega
  · rw [hj, modelB_one] at heq
    cases h : branch i <;> simp [modelA, h] at heq
  · rw [hj, modelB_two] at heq
    omega

private theorem model_covers (x : ℕ) (hx : 0 < x) : x ∈ Set.range modelA ∪ Set.range modelB := by
  let i := (x - 1) / 4
  have hx' : x = 4 * i + 1 ∨ x = 4 * i + 2 ∨ x = 4 * i + 3 ∨ x = 4 * i + 4 := by
    dsimp [i]
    omega
  rcases hx' with hx' | hx' | hx' | hx'
  · exact Or.inr ⟨3 * i, (modelB_zero i).trans hx'.symm⟩
  · cases h : branch i
    · exact Or.inl ⟨i, by simp [modelA, h, hx']⟩
    · exact Or.inr ⟨3 * i + 1, by simp [modelB_one, h, hx']⟩
  · cases h : branch i
    · exact Or.inr ⟨3 * i + 1, by simp [modelB_one, h, hx']⟩
    · exact Or.inl ⟨i, by simp [modelA, h, hx']⟩
  · exact Or.inr ⟨3 * i + 2, (modelB_two i).trans hx'.symm⟩

private theorem model_equation (n : ℕ) : modelA n = modelB n + modelB (2 * n) := by
  let i := n / 3
  have hn : n = 3 * i ∨ n = 3 * i + 1 ∨ n = 3 * i + 2 := by dsimp [i]; omega
  rcases hn with hn | hn | hn
  · rw [hn, show 2 * (3 * i) = 3 * (2 * i) by omega, modelB_zero, modelB_zero]
    simp [modelA, branch_zero]
    omega
  · rw [hn, show 2 * (3 * i + 1) = 3 * (2 * i) + 2 by omega, modelB_one, modelB_two]
    cases h : branch i <;> simp [modelA, branch_one, h] <;> omega
  · rw [hn, show 2 * (3 * i + 2) = 3 * (2 * i + 1) + 1 by omega, modelB_two, modelB_one]
    cases h : branch (2 * i + 1) <;> simp [modelA, branch_two, h] <;> omega

private theorem model_solution : KimberlingMosesConjecture19.ComplementarySolution modelA modelB where
  a_strict := by
    intro i j hij
    have ha := modelA_bounds i
    have hb := modelA_bounds j
    omega
  b_strict := modelB_strict
  a_pos := fun i => by have h := modelA_bounds i; omega
  b_pos := fun j => by have h := modelB_bounds j; omega
  disjoint := model_disjoint
  covers := model_covers
  b_zero := by simpa using modelB_zero 0
  equation := model_equation

/-- Any smaller missing term of one list of `b` values would be a value of its `a` sequence.
Both `b` indices defining that value must precede the first difference. -/
private theorem b_le_of_agree {a b a' b' : ℕ → ℕ}
    (h : KimberlingMosesConjecture19.ComplementarySolution a b)
    (h' : KimberlingMosesConjecture19.ComplementarySolution a' b')
    (k : ℕ) (agree : ∀ j < k, b j = b' j) : b k ≤ b' k := by
  by_contra! hlt
  rcases h.covers (b' k) (h'.b_pos k) with ⟨i, hi⟩ | ⟨j, hj⟩
  · have hinputs : b (2 * i) < b k := by rw [h.equation] at hi; omega
    have h2i : 2 * i < k := (h.b_strict.lt_iff_lt).mp hinputs
    have hieq := agree i (by omega)
    have h2ieq := agree (2 * i) h2i
    have haeq : a' i = b' k := by rw [h'.equation, ← hieq, ← h2ieq, ← h.equation, hi]
    exact h'.disjoint i k haeq
  · have hjk : j < k := h.b_strict.lt_iff_lt.mp (hj ▸ hlt)
    exact (h'.b_strict hjk).ne ((agree j hjk).symm.trans hj)

private theorem b_eq_model {a b : ℕ → ℕ}
    (h : KimberlingMosesConjecture19.ComplementarySolution a b) : b = modelB := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    exact le_antisymm (b_le_of_agree h model_solution k ih)
      (b_le_of_agree model_solution h k (fun j hj => (ih j hj).symm))

private noncomputable def centered (i : ℕ) : ℝ := (if branch i then 1 else 0) - 2 / 5

private theorem centered_zero (i : ℕ) : centered (3 * i) = -(2 / 5) := by
  simp [centered, branch_zero]

private theorem centered_one (i : ℕ) : centered (3 * i + 1) = 1 / 5 - centered i := by
  cases h : branch i <;> norm_num [centered, branch_one, h]

private theorem centered_two (i : ℕ) : centered (3 * i + 2) = 1 / 5 - centered (2 * i + 1) := by
  cases h : branch (2 * i + 1) <;> norm_num [centered, branch_two, h]

private theorem abs_centered_le (i : ℕ) : |centered i| ≤ 1 := by
  cases h : branch i <;> norm_num [centered, h]

private theorem sum_three_residues (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range (3 * n), f i) =
      (∑ i ∈ range n, f (3 * i)) + (∑ i ∈ range n, f (3 * i + 1)) +
        (∑ i ∈ range n, f (3 * i + 2)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 3 * (n + 1) = ((3 * n + 1) + 1) + 1 by omega]
    simp only [sum_range_succ, ih]
    ring

private noncomputable def residueMean (r : ℕ) : ℝ := if r = 0 then -(2 / 5) else 1 / 5

private noncomputable def residueWeight (r : ℕ) : ℝ := if r = 0 then 0 else 1

private theorem residue_totals (d c : ℕ) (hd : d % 3 ≠ 0) :
    residueMean (c % 3) + residueMean ((d + c) % 3) + residueMean ((2 * d + c) % 3) = 0 ∧
    residueWeight (c % 3) + residueWeight ((d + c) % 3) +
      residueWeight ((2 * d + c) % 3) = 2 := by
  rw [Nat.add_mod d c, Nat.add_mod (2 * d) c, Nat.mul_mod 2 d]
  have hc := Nat.mod_lt c (by decide : 0 < 3)
  have hd' := Nat.mod_lt d (by decide : 0 < 3)
  interval_cases h₁ : c % 3 <;> interval_cases h₂ : d % 3 <;>
    norm_num [residueMean, residueWeight, h₁, h₂] at *

private theorem sum_progression_error (k : ℕ) :
    ∀ d c : ℕ, d % 3 ≠ 0 →
      |∑ i ∈ range (3 ^ k), centered (d * i + c)| ≤ 2 ^ k := by
  induction k with
  | zero =>
    intro d c _
    simpa using abs_centered_le c
  | succ k ih =>
    intro d c hd
    let N : ℕ := 3 ^ k
    have hres (p : ℕ) :
        |(∑ i ∈ range N, centered (d * (3 * i) + p)) -
            (N : ℝ) * residueMean (p % 3)| ≤ residueWeight (p % 3) * 2 ^ k := by
      let q := p / 3
      have hr : p = 3 * q + p % 3 := by dsimp [q]; omega
      have hp : p % 3 < 3 := Nat.mod_lt p (by decide)
      interval_cases h : p % 3
      · have he (i : ℕ) : d * (3 * i) + p = 3 * (d * i + q) := by
          rw [hr]
          ring
        simp [he, centered_zero, residueMean, residueWeight, mul_neg]
      · have he (i : ℕ) : d * (3 * i) + p = 3 * (d * i + q) + 1 := by
          rw [hr]
          ring
        simpa [he, centered_one, residueMean, residueWeight, Finset.sum_sub_distrib,
          sub_sub_cancel_left, abs_neg] using ih d q hd
      · have he (i : ℕ) : d * (3 * i) + p = 3 * (d * i + q) + 2 := by
          rw [hr]
          ring
        have harg (i : ℕ) : 2 * (d * i + q) + 1 = (2 * d) * i + (2 * q + 1) := by ring
        have hstep : (2 * d) % 3 ≠ 0 := by
          rw [Nat.mul_mod]
          have hd' := Nat.mod_lt d (by decide : 0 < 3)
          omega
        simpa [he, centered_two, harg, residueMean, residueWeight, Finset.sum_sub_distrib,
          sub_sub_cancel_left, abs_neg] using ih (2 * d) (2 * q + 1) hstep
    have hsplit : (∑ i ∈ range (3 ^ (k + 1)), centered (d * i + c)) =
        (∑ i ∈ range N, centered (d * (3 * i) + c)) +
        (∑ i ∈ range N, centered (d * (3 * i) + (d + c))) +
        (∑ i ∈ range N, centered (d * (3 * i) + (2 * d + c))) := by
      rw [show 3 ^ (k + 1) = 3 * N by simp [N, pow_succ, mul_comm], sum_three_residues]
      congr 1
      · congr 1
        apply sum_congr rfl
        intro i _
        congr 1
        ring
      · apply sum_congr rfl
        intro i _
        congr 1
        ring
    obtain ⟨hmean, hweight⟩ := residue_totals d c hd
    let err (p : ℕ) :=
      (∑ i ∈ range N, centered (d * (3 * i) + p)) - (N : ℝ) * residueMean (p % 3)
    have herr : (∑ i ∈ range (3 ^ (k + 1)), centered (d * i + c)) =
        err c + err (d + c) + err (2 * d + c) := by
      rw [hsplit]
      dsimp [err]
      linear_combination (N : ℝ) * hmean
    rw [herr]
    calc
      _ ≤ |err c| + |err (d + c)| + |err (2 * d + c)| :=
        (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
      _ ≤ residueWeight (c % 3) * 2 ^ k + residueWeight ((d + c) % 3) * 2 ^ k +
          residueWeight ((2 * d + c) % 3) * 2 ^ k :=
        add_le_add (add_le_add (hres c) (hres (d + c))) (hres (2 * d + c))
      _ = 2 ^ (k + 1) := by rw [pow_succ, ← add_mul, ← add_mul, hweight, mul_comm]

private theorem prefix_multiple_error (k q : ℕ) :
    |∑ i ∈ range (q * 3 ^ k), centered i| ≤ (q : ℝ) * 2 ^ k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, sum_range_add]
    have hblock := sum_progression_error k 1 (q * 3 ^ k) (by decide)
    simp only [one_mul] at hblock
    rw [show (fun x : ℕ => centered (x + q * 3 ^ k)) =
      (fun x : ℕ => centered (q * 3 ^ k + x)) from funext (fun x => by rw [Nat.add_comm x])] at hblock
    calc
      _ ≤ |∑ i ∈ range (q * 3 ^ k), centered i| +
            |∑ i ∈ range (3 ^ k), centered (q * 3 ^ k + i)| := abs_add_le ..
      _ ≤ (q : ℝ) * 2 ^ k + 2 ^ k := add_le_add ih hblock
      _ = ((q + 1 : ℕ) : ℝ) * 2 ^ k := by push_cast; ring

private theorem prefix_error (k n : ℕ) :
    |∑ i ∈ range n, centered i| ≤ (n : ℝ) * (2 / 3) ^ k + (3 : ℝ) ^ k := by
  let m : ℕ := 3 ^ k
  let q := n / m
  let r := n % m
  have hm : 0 < m := pow_pos (by decide) _
  have hr : r < m := Nat.mod_lt n hm
  have hn : q * m + r = n := by
    dsimp [q, r]
    rw [Nat.mul_comm]
    exact Nat.div_add_mod n m
  have hmultiple := prefix_multiple_error k q
  have htail : |∑ i ∈ range r, centered (q * m + i)| ≤ (r : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    simpa using (sum_le_sum fun i (_ : i ∈ range r) => abs_centered_le (q * m + i))
  have hq : (q : ℝ) * (3 : ℝ) ^ k ≤ (n : ℝ) := by
    have hh : q * m ≤ n := by omega
    exact_mod_cast hh
  have hmain : (q : ℝ) * 2 ^ k ≤ (n : ℝ) * (2 / 3) ^ k := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity : (0 : ℝ) < 3 ^ k), mul_right_comm]
    exact mul_le_mul_of_nonneg_right hq (by positivity)
  conv_lhs => rw [← hn, sum_range_add]
  have hr' : (r : ℝ) ≤ (3 : ℝ) ^ k := by
    exact_mod_cast hr.le
  exact (abs_add_le ..).trans (add_le_add (hmultiple.trans hmain) (htail.trans hr'))

private theorem lower_model_tendsto :
    Tendsto (KimberlingMosesConjecture19.lowerProportion modelB) atTop (nhds (2 / 5 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hpow : Tendsto (fun k : ℕ => (2 / 3 : ℝ) ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, hk₀⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by positivity)
  have hk := hk₀ k le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
  have hdiv : Tendsto (fun n : ℕ => (3 : ℝ) ^ k / (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hdiv (ε / 2) (by positivity)
  refine ⟨max 1 M, fun n hn => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hMn := hM n ((le_max_right _ _).trans hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hMn
  have hsum :
      (∑ i ∈ range n, centered i) =
        ((Finset.range n).filter (fun i => modelB (3 * i + 1) = 4 * i + 2)).card -
          (n : ℝ) * (2 / 5) := by
    simp only [centered, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    congr 1
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, sum_filter]
    apply sum_congr rfl
    intro i _
    cases h : branch i <;> simp [modelB_one, h]
  rw [Real.dist_eq, KimberlingMosesConjecture19.lowerProportion,
    div_sub', ← hsum, abs_div, abs_of_pos hn']
  · calc
      _ ≤ ((n : ℝ) * (2 / 3) ^ k + (3 : ℝ) ^ k) / (n : ℝ) :=
        div_le_div_of_nonneg_right (prefix_error k n) hn'.le
      _ = (2 / 3 : ℝ) ^ k + (3 : ℝ) ^ k / (n : ℝ) := by
        rw [add_div, mul_comm (n : ℝ), mul_div_cancel_right₀ _ hn'.ne']
      _ < ε := by linarith
  · exact hn'.ne'

theorem wishpool_solution : wishpool_target_prop := by
  intro a b h
  rw [b_eq_model h]
  exact lower_model_tendsto
