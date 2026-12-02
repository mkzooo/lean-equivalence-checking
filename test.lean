import Mathlib
--:= assigns a value or proof term
-- : specifies a type or proposition
-- "by" starts tactic mode (Lean should build the expression on the right side of the := or :)

-- P(x) is the proposition that x^2 = 4
def P (x : Int) : Prop :=
    x^2 = 4

-- Q(x) is the proposition that x = 2 or x = -2
def Q (x : Int) : Prop :=
    x=2 ∨ x=-2

theorem equivalence_check (x : Int) : P x ↔ Q x := by
    --the command "unfold" means to replace the letters P and Q with their actual definitions as read before
    unfold P Q
    -- splits the goal into two subgoals (P x -> Q x) and (Q x -> P x)
    constructor

    -- Forward direction: P -> Q, assume x^2 = 4 to show x = 2 or -2
    -- the use of the first bullet point here shows we're starting the proof of the first forward direction
    -- "intro" introduces an assumption into the proof, in this case assumes x^2 = 4
    · intro h
      --"have hfactor" introduces an intermediate lemma called hfactor
      -- this one states that (x-2)(x+2) = 0, which is true as x^2 - 4 = (x-2)(x+2)
      have hfactor : (x-2) * (x+2) = 0 := by
          -- nlinarith means nonlinear arithmetic, this one proves hfactor is true including h as an additionalarithmetic fact
          nlinarith [h]
      -- mul_eq_zero means that if the product of two things equals zero one of them must equal zero
      --.mp means modus ponens, meaning it'll take the forward direction (.mpr takes the backwards direction)
      -- rcases means to split the goal into two cases, one for each side of the disjunction (in this case one is x-2 = 0, the other is x+2 = 0)
      -- if left is true, call assumption hleft, if right is true, call assumption hright
      rcases mul_eq_zero.mp hfactor with hleft | hright
      -- calls the first case in which x-2 = 0, proves that x = 2
      · left
        -- omega automatically solves linear arithmetic goals such as =, !=, <, >, etc.
        omega
      -- calls the second case in which x+2 = 0, proves that x = -2
      · right
        omega

    -- Backward direction: Q -> P, assume x = 2 or x = -2 to show x^2 = 4
    · intro h
      rcases h with h1 | h2
      -- first case where x = 2
      -- rw means rewrite, it replaces x with 2 in the goal
      · rw [h1]
        -- norm_num takes this rewritten assumption h1 and solves 2^2 = 4, 4 = 4
        -- note that norm_num works for integers while omega can use variables like x, norm_num works here since we rewrote x to 2
        norm_num
      -- second case where x = -2
      · rw [h2]
        norm_num
