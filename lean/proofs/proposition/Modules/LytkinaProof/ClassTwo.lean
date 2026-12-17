import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Schreier
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.Positivity

open scoped commutatorElement

namespace Lytkina

abbrev ClassTwo (G : Type*) [Group G] : Prop := ∀ a b c : G, ⁅⁅a,b⁆,c⁆ = 1

abbrev FiniteClassTwo (G : Type*) [Group G] : Prop :=
    ∀ H : Subgroup G, Finite H → ClassTwo H

theorem classTwo_of_nilpotencyClass {G : Type*} [Group G] [Group.IsNilpotent G]
    (hc : Group.nilpotencyClass G ≤ 2) : ClassTwo G := by
  intro a b c
  have h := Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hc
  change ⁅⁅(⊤ : Subgroup G), ⊤⁆, ⊤⁆ = ⊥ at h
  have hab := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
  have habc := Subgroup.commutator_mem_commutator hab (Subgroup.mem_top c)
  rw [h] at habc
  exact Subgroup.mem_bot.mp habc

theorem nilpotent_of_classTwo {G : Type*} [Group G] (h : ClassTwo G) : Group.IsNilpotent G := by
  apply (Subgroup.nilpotent_iff_lowerCentralSeries (G := G)).mpr
  refine ⟨2, ?_⟩
  change ⁅⁅(⊤ : Subgroup G), ⊤⁆, ⊤⁆ = ⊥
  rw [Subgroup.commutator_eq_bot_iff_le_centralizer, Subgroup.coe_top, Subgroup.centralizer_univ,
    Subgroup.commutator_le]
  intro a _ b _
  exact Subgroup.mem_center_iff.mpr fun g =>
    (commutatorElement_eq_one_iff_commute.mp (h a b g)).eq.symm

theorem finite_classTwo_of_subgroup {G : Type*} [Group G] (h : FiniteClassTwo G)
    (H : Subgroup G) : FiniteClassTwo H := by
  intro K hK x y z
  let L := K.map H.subtype
  have hL : Finite L := Finite.of_surjective (H.subtype.subgroupMap K) (H.subtype.subgroupMap_surjective K)
  apply H.subtype.subgroupMap_injective K H.subtype_injective
  simpa only [map_commutatorElement, map_one] using
    h L hL ((H.subtype.subgroupMap K) x) ((H.subtype.subgroupMap K) y) ((H.subtype.subgroupMap K) z)

private theorem all_commute_of_classTwo {G : Type*} [Group G] (h : ClassTwo G)
    (a b : G ⧸ Subgroup.center G) : Commute a b := by
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) a
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) b
  let f := QuotientGroup.mk' (Subgroup.center G)
  apply commutatorElement_eq_one_iff_commute.mp
  change ⁅f a,f b⁆ = 1
  rw [← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_center_iff.mpr fun g =>
    (commutatorElement_eq_one_iff_commute.mp (h a b g)).eq.symm)

private theorem torsion_of_two {G : Type*} [Group G] (h : IsPGroup 2 G) : IsMulTorsion G := by
  intro g
  obtain ⟨n, he⟩ := h g
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨2^n, by positivity, he⟩

theorem finite_fg_classTwo {G : Type*} [Group G] [Group.FG G]
    (hG : IsPGroup 2 G) (hc : ClassTwo G) : Finite G := by
  let Z := Subgroup.center G
  let Q := G ⧸ Z
  let qGroup : Group Q := inferInstance
  let : CommGroup Q := { qGroup with
    mul_comm := fun a b => (all_commute_of_classTwo hc a b).eq }
  let : Finite Q := CommGroup.finite_of_fg_isMulTorsion Q (torsion_of_two (hG.to_quotient Z))
  let : Z.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let zGroup : Group Z := inferInstance
  let : CommGroup Z := { zGroup with
    mul_comm := fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1) }
  let : Finite Z := CommGroup.finite_of_fg_isMulTorsion Z (torsion_of_two (hG.to_subgroup Z))
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := Z)).symm

theorem classTwo_of_generators {G : Type*} [Group G] {s : Set G} (hs : Subgroup.closure s = ⊤)
    (h : ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, ⁅⁅a,b⁆,c⁆ = 1) : ClassTwo G := by
  let Z := Subgroup.center G
  let f := QuotientGroup.mk' Z
  have hcomm (a : G) (ha : a ∈ s) (b : G) (hb : b ∈ s) : ⁅a,b⁆ ∈ Z := by
    change ⁅a,b⁆ ∈ Subgroup.center G
    rw [← Subgroup.centralizer_univ, ← Subgroup.coe_top, ← hs, Subgroup.centralizer_closure]
    exact Subgroup.mem_centralizer_iff.mpr fun c hc =>
      (commutatorElement_eq_one_iff_commute.mp (h a ha b hb c hc)).eq.symm
  have pairs : (f '' s).Pairwise Commute := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩ _
    apply commutatorElement_eq_one_iff_commute.mp
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hcomm a ha b hb)
  have span : Subgroup.closure (f '' s) = ⊤ := by
    rw [← MonoidHom.map_closure, hs, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective Z)]
  have ht := Subgroup.isMulCommutative_closure pairs
  rw [span] at ht
  let _ := ht
  intro a b c
  have hzero : f ⁅a,b⁆ = 1 := by
    rw [map_commutatorElement]
    apply commutatorElement_eq_one_iff_commute.mpr
    exact congrArg Subtype.val (mul_comm' (⟨f a, Subgroup.mem_top _⟩ : (⊤ : Subgroup (G ⧸ Z)))
      ⟨f b, Subgroup.mem_top _⟩)
  have hm : ⁅a,b⁆ ∈ Z := (QuotientGroup.eq_one_iff _).mp hzero
  exact commutatorElement_eq_one_iff_commute.mpr ((Subgroup.mem_center_iff.mp hm c).symm)

end Lytkina
