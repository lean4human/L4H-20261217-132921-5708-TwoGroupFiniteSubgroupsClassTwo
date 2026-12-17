import Mathlib.Data.Fin.VecNotation
import LytkinaProof.InvolutionClassTwo
import LytkinaProof.FiniteQuotients
import LytkinaProof.RulesChecked
import LytkinaProof.EdgesChecked

open scoped commutatorElement
open InvolutionCertificate

namespace Lytkina

universe u

private theorem three_involutions_finite {G : Type u} [Group G] (hG : IsPGroup 2 G)
    (h : FiniteClassTwo G) (a b c : G) (ha : a^2 = 1) (hb : b^2 = 1) (hc : c^2 = 1) :
    Finite (Subgroup.closure ({a,b,c} : Set G)) := by
  let gen : Fin 3 → G := ![a,b,c]
  have squares (i : Fin 3) : gen i ^ 2 = 1 := by
    fin_cases i <;> first | exact ha | exact hb | exact hc
  let model : Model G := ⟨gen, squares, fun x y hx hy => pair_pow_four_from_classTwo hG h hx hy⟩
  have fin := finite_span model rules words transitions RulesChecked (by rfl) EdgesChecked
  change Finite (Subgroup.closure (Set.range gen)) at fin
  have hrange : Set.range gen = ({a,b,c} : Set G) := by
    ext x
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [gen]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  rwa [hrange] at fin

private theorem classTwo_on_triple {G : Type u} [Group G] (h : FiniteClassTwo G) (a b c : G)
    (fin : Finite (Subgroup.closure ({a,b,c} : Set G))) : ⁅⁅a,b⁆,c⁆ = 1 := by
  let H := Subgroup.closure ({a,b,c} : Set G)
  let a' : H := ⟨a, Subgroup.subset_closure (by simp)⟩
  let b' : H := ⟨b, Subgroup.subset_closure (by simp)⟩
  let c' : H := ⟨c, Subgroup.subset_closure (by simp)⟩
  simpa only [map_commutatorElement, map_one, Subgroup.subtype_apply] using congrArg H.subtype (h H fin a' b' c')

private def involutions (G : Type u) [Group G] : Set G := {x | x^2 = 1}

private def involutionSpan (G : Type u) [Group G] : Subgroup G := Subgroup.closure (involutions G)

private instance involutionSpan_normal (G : Type u) [Group G] : (involutionSpan G).Normal := by
  have he : Group.conjugatesOfSet (involutions G) = involutions G := by
    apply le_antisymm _ Group.subset_conjugatesOfSet
    intro b hb
    obtain ⟨a,ha,h⟩ := Group.mem_conjugatesOfSet_iff.mp hb
    obtain ⟨d,rfl⟩ := isConj_iff.mp h
    change a^2 = 1 at ha
    change (d*a*d⁻¹)^2 = 1
    change ((MulAut.conj d) a)^2 = 1
    rw [← map_pow, ha, map_one]
  have hh : involutionSpan G = Subgroup.normalClosure (involutions G) := by
    change Subgroup.closure (involutions G) = Subgroup.closure (Group.conjugatesOfSet (involutions G))
    rw [he]
  rw [hh]
  infer_instance

private theorem involutionSpan_classTwo {G : Type u} [Group G] (hG : IsPGroup 2 G)
    (h : FiniteClassTwo G) : ClassTwo (involutionSpan G) := by
  let I := involutionSpan G
  let S := involutions I
  have hS : Subgroup.closure S = ⊤ := by
    rw [← Subgroup.map_subtype_inj, MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype]
    congr 1
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      change y^2 = 1 at hy
      exact congrArg I.subtype hy
    · intro hx
      refine ⟨⟨x, Subgroup.subset_closure hx⟩, ?_, rfl⟩
      exact Subtype.ext hx
  have hI : FiniteClassTwo I := finite_classTwo_of_subgroup h I
  apply classTwo_of_generators hS
  intro a ha b hb c hc
  exact classTwo_on_triple hI a b c (three_involutions_finite (hG.to_subgroup I) hI a b c ha hb hc)

private theorem finite_three_generated (n : ℕ) :
    ∀ {G : Type u} [Group G], IsPGroup 2 G → FiniteClassTwo G → ∀ a b c : G,
      Subgroup.closure ({a,b,c} : Set G) = ⊤ →
      a^(2^(n+1)) = 1 → b^(2^(n+1)) = 1 → c^(2^(n+1)) = 1 → Finite G := by
  induction n with
  | zero =>
    intro G inst hG h a b c span ha hb hc
    have hfinite := three_involutions_finite hG h a b c ha hb hc
    rw [span] at hfinite
    exact Finite.of_equiv _ Subgroup.topEquiv.toEquiv
  | succ n ih =>
    intro G inst hG h a b c span ha hb hc
    let I := involutionSpan G
    let f := QuotientGroup.mk' I
    have hs : Subgroup.closure ({f a, f b, f c} : Set (G ⧸ I)) = ⊤ := by
      rw [← Set.image_singleton, ← Set.image_insert_eq, ← Set.image_insert_eq,
        ← MonoidHom.map_closure, span, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective I)]
    have hp (x : G) (hx : x^(2^(n+1+1)) = 1) : (f x)^(2^(n+1)) = 1 := by
      rw [← map_pow]
      apply (QuotientGroup.eq_one_iff _).mpr
      apply Subgroup.subset_closure
      change (x^(2^(n+1)))^2 = 1
      rw [← pow_mul, ← pow_succ]
      exact hx
    let hI := involutionSpan_classTwo hG h
    let : Finite (G ⧸ I) := ih (hG.to_quotient I) (quotient_finite_classTwo hG h I hI)
      (f a) (f b) (f c) hs (hp a ha) (hp b hb) (hp c hc)
    let : Group.FG G := Group.fg_iff.mpr ⟨{a,b,c}, span, by simp⟩
    exact finite_fg_extension f (QuotientGroup.mk'_surjective I) hG (classTwo_kernel_mk I hI)

private theorem pow_of_le {G : Type u} [Group G] {x : G} {i n : ℕ} (hi : i ≤ n)
    (he : x^(2^i) = 1) : x^(2^n) = 1 := by
  rw [← Nat.add_sub_of_le hi, pow_add, pow_mul, he, one_pow]

theorem classTwo_of_finiteClassTwo {G : Type u} [Group G] (hG : IsPGroup 2 G)
    (h : FiniteClassTwo G) : ClassTwo G := by
  intro a b c
  let H := Subgroup.closure ({a,b,c} : Set G)
  let a' : H := ⟨a, Subgroup.subset_closure (by simp)⟩
  let b' : H := ⟨b, Subgroup.subset_closure (by simp)⟩
  let c' : H := ⟨c, Subgroup.subset_closure (by simp)⟩
  have sp : Subgroup.closure ({a',b',c'} : Set H) = ⊤ := by
    rw [← Subgroup.map_subtype_inj, MonoidHom.map_closure, Subgroup.map_top, Subgroup.range_subtype]
    simp [H, a', b', c']
  have hH := hG.to_subgroup H
  obtain ⟨i,hi⟩ := hH a'
  obtain ⟨j,hj⟩ := hH b'
  obtain ⟨k,hk⟩ := hH c'
  let n := max i (max j k)
  have hfin := finite_three_generated n hH (finite_classTwo_of_subgroup h H) a' b' c' sp
    (pow_of_le (by dsimp [n]; omega) hi) (pow_of_le (by dsimp [n]; omega) hj)
    (pow_of_le (by dsimp [n]; omega) hk)
  exact classTwo_on_triple h a b c hfin

end Lytkina
