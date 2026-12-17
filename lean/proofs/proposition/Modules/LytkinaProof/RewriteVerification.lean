import LytkinaProof.RewriteCore

namespace InvolutionCertificate

def seeds : List Word :=
  [[0,0], [1,1], [2,2], [0,1,0,1,0,1,0,1], [0,2,0,2,0,2,0,2], [1,2,1,2,1,2,1,2],
   [0,1,0,1,2,0,1,0,1,2,0,1,0,1,2,0,1,0,1,2],
   [0,2,0,2,1,0,2,0,2,1,0,2,0,2,1,0,2,0,2,1],
   [0,1,2,1,0,1,2,1,0,1,2,1,0,1,2,1],
   [0,2,1,2,0,2,1,2,0,2,1,2,0,2,1,2],
   [1,0,2,0,1,0,2,0,1,0,2,0,1,0,2,0]]

private theorem conj_square {G : Type*} [Group G] {x y : G}
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) : (x * y * x) ^ 2 = 1 := by
  have hx' : x * x = 1 := by simpa [pow_two] using hx
  have hy' : y * y = 1 := by simpa [pow_two] using hy
  calc
    (x * y * x) ^ 2 = x * y * (x * x) * y * x := by simp [pow_two, mul_assoc]
    _ = x * (y * y) * x := by rw [hx', mul_one, mul_assoc x y y]
    _ = 1 := by rw [hy', mul_one, hx']

theorem seeds_sound {G : Type*} [Group G] (M : Model G) (w : Word) (hw : w ∈ seeds) :
    value M w = 1 := by
  have a := M.square 0
  have b := M.square 1
  have c := M.square 2
  have ab := M.pair _ _ a b
  have ac := M.pair _ _ a c
  have bc := M.pair _ _ b c
  have absq : ((M.gen 0 * M.gen 1) ^ 2) ^ 2 = 1 := by
    rw [← pow_mul]; exact ab
  have acsq : ((M.gen 0 * M.gen 2) ^ 2) ^ 2 = 1 := by
    rw [← pow_mul]; exact ac
  simp only [seeds, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [value, pow_two] using a
  · simpa [value, pow_two] using b
  · simpa [value, pow_two] using c
  · simpa [value, pow_succ, mul_assoc] using ab
  · simpa [value, pow_succ, mul_assoc] using ac
  · simpa [value, pow_succ, mul_assoc] using bc
  · simpa [value, pow_succ, mul_assoc] using M.pair _ _ absq c
  · simpa [value, pow_succ, mul_assoc] using M.pair _ _ acsq b
  · simpa [value, pow_succ, mul_assoc] using M.pair _ _ a (conj_square b c)
  · simpa [value, pow_succ, mul_assoc] using M.pair _ _ a (conj_square c b)
  · simpa [value, pow_succ, mul_assoc] using M.pair _ _ b (conj_square a c)

structure Store (α : Type) where
  size : ℕ
  chunks : Array (Array α)

def Store.get {α : Type} (s : Store α) (i : ℕ) : Option α :=
  if i < s.size then s.chunks[i / 64]?.bind (fun chunk => chunk[i % 64]?) else none

theorem Store.get_outside {α : Type} (s : Store α) {i : ℕ} (h : s.size ≤ i) :
    s.get i = none := by simp [Store.get, Nat.not_lt.mpr h]

structure Record where
  rule : Rule
  origins : Word × Word
  leftTrace : List Step
  rightTrace : List Step

def ruleAt (data : Store Record) (i : ℕ) : Option Rule := (data.get i).map Record.rule

def checkRule (data : Store Record) (i : ℕ) : Bool :=
  match data.get i with
  | none => false
  | some r =>
    (r.origins.1 == r.origins.2 ||
      (r.origins.2.isEmpty && seeds.contains r.origins.1) ||
      (r.origins.1.isEmpty && seeds.contains r.origins.2)) &&
    replay (ruleAt data) i r.origins.1 r.leftTrace == some r.rule.1 &&
    replay (ruleAt data) i r.origins.2 r.rightTrace == some r.rule.2

private theorem checkRule_sound {G : Type*} [Group G] (M : Model G) {data : Store Record}
    {i : ℕ} (hi : checkRule data i)
    (prev : ∀ j < i, ∀ r, ruleAt data j = some r → value M r.1 = value M r.2)
    {r : Rule} (hr : ruleAt data i = some r) : value M r.1 = value M r.2 := by
  unfold ruleAt at hr
  cases he : data.get i with
  | none => simp [he] at hr
  | some row =>
    have er : row.rule = r := by simpa [he] using hr
    subst r
    simp only [checkRule, he, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.isEmpty_iff, List.contains_iff_mem] at hi
    obtain ⟨⟨start, left⟩, right⟩ := hi
    have hstart : value M row.origins.1 = value M row.origins.2 := by
      rcases start with ((same | ⟨empty, seed⟩) | ⟨empty, seed⟩)
      · rw [same]
      · rw [empty, value, seeds_sound M _ seed]
      · rw [empty, value, seeds_sound M _ seed]
    exact (replay_sound M prev _ left).symm.trans (hstart.trans (replay_sound M prev _ right))

theorem allRules_sound {G : Type*} [Group G] (M : Model G) (data : Store Record)
    (verified : ∀ i < data.size, checkRule data i) :
    ∀ i r, ruleAt data i = some r → value M r.1 = value M r.2 := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro r hr
    have hi : i < data.size := by
      by_contra! h
      simp [ruleAt, Store.get_outside data h] at hr
    exact checkRule_sound M (verified i hi) (fun j hj r hr => ih j hj r hr) hr

end InvolutionCertificate
