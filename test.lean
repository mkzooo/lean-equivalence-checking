import Mathlib

-- P(x) is the proposition that x^2 = 4
def P (x : Int) : Prop :=
    x^2 = 4

-- Q(x) is the proposition that x = 2 or x = -2
def Q (x : Int) : Prop :=
    x=2 ∨ x=-2

theorem equivalence_check (x : Int) :
    P x ↔ Q x := by
unfold P Q
constructor

-- Forward direction: P -> Q
· intro h
    have hfactor : (x-2) * (x+2) = 0 := by
        nlinarith [h]
    rcases mul_eq_zero.mp hfactor with hleft | hright
    · left
        omega
    · right
        omega

-- Backward direction: Q -> P
· rintro (h | h)
    · rw [h]
        norm_num
    · rw [h]
        norm_num
