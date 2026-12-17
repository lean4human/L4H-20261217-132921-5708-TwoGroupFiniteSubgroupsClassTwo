import Mathlib.Tactic.Group
import Mathlib.Data.Fin.Basic

namespace InvolutionCertificate

abbrev Word := List (Fin 3)
abbrev Rule := Word × Word
abbrev Step := ℕ × ℕ

structure Model (G : Type*) [Group G] where
  gen : Fin 3 → G
  square : ∀ i, gen i ^ 2 = 1
  pair : ∀ x y : G, x ^ 2 = 1 → y ^ 2 = 1 → (x * y) ^ 4 = 1

def value {G : Type*} [Group G] (M : Model G) : Word → G
  | [] => 1
  | i :: is => M.gen i * value M is

@[simp] theorem value_append {G : Type*} [Group G] (M : Model G) (u v : Word) :
    value M (u ++ v) = value M u * value M v := by
  induction u with
  | nil => simp [value]
  | cons i u ih => simp [value, ih, mul_assoc]

def replace (r : Rule) (n : ℕ) (w : Word) : Option Word :=
  if (w.drop n).take r.1.length = r.1 then
    some (w.take n ++ r.2 ++ (w.drop n).drop r.1.length)
  else none

theorem replace_sound {G : Type*} [Group G] (M : Model G) {r : Rule} {n : ℕ} {u v : Word}
    (h : value M r.1 = value M r.2) (he : replace r n u = some v) : value M u = value M v := by
  unfold replace at he
  split at he
  next hpre =>
    cases he
    calc
      value M u = value M (u.take n ++ (u.drop n).take r.1.length ++
          (u.drop n).drop r.1.length) := by rw [List.append_assoc, List.take_append_drop,
            List.take_append_drop]
      _ = _ := by simp [hpre, h]
  next => contradiction

def replay (rules : ℕ → Option Rule) (bound : ℕ) (u : Word) : List Step → Option Word
  | [] => some u
  | (i,n) :: more =>
    if i < bound then do
      let rule ← rules i
      let next ← replace rule n u
      replay rules bound next more
    else none

theorem replay_sound {G : Type*} [Group G] (M : Model G) {rules : ℕ → Option Rule}
    {bound : ℕ} (valid : ∀ i < bound, ∀ r, rules i = some r → value M r.1 = value M r.2)
    (steps : List Step) {u v : Word} (h : replay rules bound u steps = some v) :
    value M u = value M v := by
  induction steps generalizing u with
  | nil => simpa [replay] using congrArg (Option.map (value M)) h
  | cons step steps ih =>
    obtain ⟨i,n⟩ := step
    unfold replay at h
    split at h
    next hi =>
      cases hr : rules i with
      | none => simp [hr] at h
      | some rule =>
        cases hu : replace rule n u with
        | none => simp [hr, hu] at h
        | some next =>
          have hend : replay rules bound next steps = some v := by simpa [hr, hu] using h
          exact (replace_sound M (valid i hi rule hr) hu).trans (ih hend)
    next => contradiction

end InvolutionCertificate
