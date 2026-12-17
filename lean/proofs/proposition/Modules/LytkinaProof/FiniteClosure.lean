import LytkinaProof.RewriteVerification
import Mathlib.Data.List.Induction
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.Set.Finite.Range

namespace InvolutionCertificate

abbrev Transition := ℕ × List Step

def checkTransition (data : Store Record) (words : Store Word)
    (table : Store (Array Transition)) (i : ℕ) (c : Fin 3) : Bool :=
  match words.get i, (table.get i).bind (fun row => row[c.val]?) with
  | some source, some (j, steps) =>
    match words.get j with
    | some dest => replay (ruleAt data) data.size (source ++ [c]) steps == some dest
    | none => false
  | _, _ => false

private theorem checkTransition_sound {G : Type*} [Group G] (M : Model G)
    (data : Store Record) (words : Store Word) (table : Store (Array Transition))
    (valid : ∀ i < data.size, checkRule data i) {i : ℕ} {source : Word} (hi : words.get i = some source)
    (c : Fin 3) (ok : checkTransition data words table i c) :
    ∃ (j : ℕ) (dest : Word), words.get j = some dest ∧ value M (source ++ [c]) = value M dest := by
  unfold checkTransition at ok
  rw [hi] at ok
  cases he : (table.get i).bind (fun row => row[c.val]?) with
  | none => simp [he] at ok
  | some entry =>
    obtain ⟨j, steps⟩ := entry
    cases hj : words.get j with
    | none => simp [he, hj] at ok
    | some dest =>
      have replayed : replay (ruleAt data) data.size (source ++ [c]) steps = some dest := by
        simpa [he, hj] using ok
      exact ⟨j, dest, hj, replay_sound M (fun n _ => allRules_sound M data valid n) _ replayed⟩

private theorem inv_value {G : Type*} [Group G] (M : Model G) (w : Word) :
    value M w.reverse = (value M w)⁻¹ := by
  induction w with
  | nil => simp [value]
  | cons c w ih =>
    have hc : (M.gen c)⁻¹ = M.gen c := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using M.square c)
    simp [value, ih, hc]

theorem finite_span {G : Type*} [Group G] (M : Model G) (data : Store Record) (words : Store Word)
    (table : Store (Array Transition)) (valid : ∀ i < data.size, checkRule data i)
    (base : words.get 0 = some []) (closed : ∀ i < words.size, ∀ c, checkTransition data words table i c) :
    Finite (Subgroup.closure (Set.range M.gen)) := by
  have known (w : Word) : ∃ (i : ℕ) (dest : Word), words.get i = some dest ∧ value M w = value M dest := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨0, [], base, rfl⟩
    | append_singleton w c ih =>
      obtain ⟨i, source, hi, he⟩ := ih
      have ib : i < words.size := by by_contra! h; simp [Store.get_outside words h] at hi
      obtain ⟨j,dest,hj,stepEq⟩ :=
        checkTransition_sound M data words table valid hi c (closed i ib c)
      exact ⟨j,dest,hj,(by simpa only [value_append, he] using stepEq)⟩
  let H : Subgroup G := {
    carrier := Set.range (value M)
    one_mem' := ⟨[], rfl⟩
    mul_mem' := by rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨a++b, value_append M a b⟩
    inv_mem' := by rintro _ ⟨a,rfl⟩; exact ⟨a.reverse, inv_value M a⟩ }
  have hspan : Subgroup.closure (Set.range M.gen) ≤ H := by
    rw [Subgroup.closure_le]
    rintro _ ⟨c,rfl⟩
    exact ⟨[c], by simp [value]⟩
  have finiteWords : (Set.range (fun i : Fin words.size => value M ((words.get i.val).getD []))).Finite := Set.finite_range _
  refine finiteWords.subset fun g hg => ?_
  obtain ⟨w, rfl⟩ := hspan hg
  obtain ⟨i, dest, hi, hval⟩ := known w
  have ib : i < words.size := by by_contra! h; simp [Store.get_outside words h] at hi
  exact ⟨⟨i,ib⟩, by simp [hi, hval]⟩

end InvolutionCertificate
