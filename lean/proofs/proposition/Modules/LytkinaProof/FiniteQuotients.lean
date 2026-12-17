import LytkinaProof.ClassTwo

open scoped commutatorElement

namespace Lytkina

private theorem classTwo_injective {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Injective f) (h : ClassTwo Q) : ClassTwo G := by
  intro a b c
  apply hf
  simpa only [map_commutatorElement, map_one] using h (f a) (f b) (f c)

private theorem classTwo_surjective {G Q : Type*} [Group G] [Group Q] (f : G →* Q)
    (hf : Function.Surjective f) (h : ClassTwo G) : ClassTwo Q := by
  intro a b c
  obtain ⟨a,rfl⟩ := hf a
  obtain ⟨b,rfl⟩ := hf b
  obtain ⟨c,rfl⟩ := hf c
  simpa only [map_commutatorElement, map_one] using congrArg f (h a b c)

theorem finite_fg_extension {G Q : Type*} [Group G] [Group Q] [Group.FG G] [Finite Q]
    (f : G →* Q) (hf : Function.Surjective f) (hG : IsPGroup 2 G)
    (hker : ClassTwo f.ker) : Finite G := by
  let : Finite (G ⧸ f.ker) := Finite.of_equiv Q
    (QuotientGroup.quotientKerEquivOfSurjective f hf).symm.toEquiv
  let : f.ker.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let : Finite f.ker := finite_fg_classTwo (hG.to_subgroup f.ker) hker
  exact Finite.of_equiv _ (Subgroup.groupEquivQuotientProdSubgroup (s := f.ker)).symm

theorem classTwo_kernel_mk {G : Type*} [Group G] (I : Subgroup G) [I.Normal]
    (hI : ClassTwo I) : ClassTwo (QuotientGroup.mk' I).ker := by
  rwa [QuotientGroup.ker_mk']

theorem quotient_finite_classTwo {G : Type*} [Group G] (hG : IsPGroup 2 G)
    (h : FiniteClassTwo G) (I : Subgroup G) [I.Normal] (hI : ClassTwo I) :
    FiniteClassTwo (G ⧸ I) := by
  classical
  intro K hK
  let f := QuotientGroup.mk' I
  let lift : K → G := fun x => Classical.choose (QuotientGroup.mk'_surjective I x.1)
  have hlift (x : K) : f (lift x) = x.1 := Classical.choose_spec (QuotientGroup.mk'_surjective I x.1)
  let H := Subgroup.closure (Set.range lift)
  let : Group.FG H := (Subgroup.fg_iff H).mpr ⟨Set.range lift, rfl, Set.finite_range lift⟩
  have himage : f '' Set.range lift = (K : Set (G ⧸ I)) := by
    ext y
    constructor
    · rintro ⟨g, ⟨x,rfl⟩, rfl⟩
      rw [hlift]
      exact x.2
    · intro hy
      refine ⟨lift ⟨y,hy⟩, ⟨⟨y,hy⟩, rfl⟩, hlift ⟨y,hy⟩⟩
  have hmap : H.map f = K := by
    change (Subgroup.closure (Set.range lift)).map f = K
    rw [MonoidHom.map_closure, himage, Subgroup.closure_eq]
  let φ := f.subgroupMap H
  let : Finite (H.map f) := hmap.symm ▸ hK
  have embedMem (x : φ.ker) : x.1.1 ∈ I := by
    apply (QuotientGroup.eq_one_iff _).mp
    exact congrArg Subtype.val (MonoidHom.mem_ker.mp x.2)
  let emb : φ.ker →* I := {
    toFun := fun x => ⟨x.1.1, embedMem x⟩
    map_one' := rfl
    map_mul' := fun _ _ => rfl }
  have hf : Function.Injective emb := by
    intro a b he
    exact Subtype.ext (Subtype.ext (show a.1.1 = b.1.1 from congrArg (fun x : I => x.1) he))
  have hFinite : Finite H := finite_fg_extension φ (f.subgroupMap_surjective H)
    (hG.to_subgroup H) (classTwo_injective emb hf hI)
  have done : ClassTwo (H.map f) := classTwo_surjective φ (f.subgroupMap_surjective H) (h H hFinite)
  rwa [hmap] at done

end Lytkina
