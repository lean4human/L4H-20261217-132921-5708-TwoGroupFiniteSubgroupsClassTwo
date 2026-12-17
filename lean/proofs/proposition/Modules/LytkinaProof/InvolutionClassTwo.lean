import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Pointwise.Set.Finite
import LytkinaProof.ClassTwo

open scoped Pointwise commutatorElement

namespace Lytkina

private theorem finite_pair {G : Type*} [Group G] (hG : IsPGroup 2 G)
    {a b : G} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    Finite (Subgroup.closure ({a, b} : Set G)) := by
  have haInv : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using ha)
  have hbInv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hb)
  let R := Subgroup.zpowers (a * b)
  let A := Subgroup.zpowers a
  have hNorm : A ≤ Subgroup.normalizer (R : Set G) := by
    apply Subgroup.zpowers_le.mpr
    rw [Subgroup.mem_normalizer_iff_map_conj_eq, MonoidHom.map_zpowers]
    have hConj : (MulAut.conj a) (a * b) = (a * b)⁻¹ := by
      simp only [MulAut.conj_apply, mul_inv_rev, haInv, hbInv, ← mul_assoc]
      rw [show a * a = 1 by simpa [pow_two] using ha, one_mul]
    change Subgroup.zpowers ((MulAut.conj a) (a * b)) = Subgroup.zpowers (a * b)
    rw [hConj, Subgroup.zpowers_inv]
  have hFin (x : G) : Finite (Subgroup.zpowers x) := by
    obtain ⟨n, hn⟩ := hG x
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨2 ^ n, by positivity, hn⟩).finite_zpowers
  have hProduct : ((R ⊔ A : Subgroup G) : Set G).Finite := by
    rw [Subgroup.coe_mul_of_right_le_normalizer_left R A hNorm]
    have := hFin (a * b)
    have := hFin a
    exact Set.finite_mul.mpr (Or.inl ⟨Set.toFinite _, Set.toFinite _⟩)
  have haMem : a ∈ R ⊔ A :=
    (show A ≤ R ⊔ A from le_sup_right) (Subgroup.mem_zpowers a)
  have hrMem : a * b ∈ R ⊔ A :=
    (show R ≤ R ⊔ A from le_sup_left) (Subgroup.mem_zpowers (a * b))
  have hbMem : b ∈ R ⊔ A := by
    simpa using (R ⊔ A).mul_mem ((R ⊔ A).inv_mem haMem) hrMem
  have hSub : Subgroup.closure ({a, b} : Set G) ≤ R ⊔ A := by
    rw [Subgroup.closure_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact haMem
    · exact hbMem
  exact hProduct.subset hSub

theorem pair_pow_four_from_classTwo {G : Type*} [Group G] (hG : IsPGroup 2 G)
    (hFin : FiniteClassTwo G)
    {a b : G} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) : (a * b) ^ 4 = 1 := by
  let H := Subgroup.closure ({a, b} : Set G)
  let aH : H := ⟨a, Subgroup.subset_closure (by simp)⟩
  let bH : H := ⟨b, Subgroup.subset_closure (by simp)⟩
  have hc := hFin H (finite_pair hG ha hb)
  have hComm : Commute ⁅a, b⁆ a := by
    apply commutatorElement_eq_one_iff_commute.mp
    have h := hc aH bH aH
    have hImage := congrArg H.subtype h
    simp only [map_commutatorElement, map_one] at hImage
    exact hImage
  have haInv : a⁻¹ = a := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using ha)
  have hbInv : b⁻¹ = b := inv_eq_of_mul_eq_one_right (by simpa [pow_two] using hb)
  have hCom : ⁅a, b⁆ = (a * b) ^ 2 := by simp [commutatorElement_def, haInv, hbInv, pow_two, mul_assoc]
  have hConj : (MulAut.conj a) (a * b) = (a * b)⁻¹ := by
    simp only [MulAut.conj_apply, mul_inv_rev, haInv, hbInv, ← mul_assoc]
    rw [show a * a = 1 by simpa [pow_two] using ha, one_mul]
  have hFixed : (MulAut.conj a) ((a * b) ^ 2) = (a * b) ^ 2 := by
    rw [← hCom, MulAut.conj_apply, ← hComm.eq, mul_assoc, mul_inv_cancel, mul_one]
  rw [map_pow, hConj, inv_pow] at hFixed
  rw [show 4 = 2 * 2 by decide, pow_mul, pow_two, ← mul_inv_cancel ((a * b) ^ 2),
    hFixed]

end Lytkina
