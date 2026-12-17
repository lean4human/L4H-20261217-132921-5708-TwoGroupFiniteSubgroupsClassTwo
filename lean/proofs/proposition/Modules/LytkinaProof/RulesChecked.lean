import LytkinaProof.RewritingData

import Mathlib.Tactic.IntervalCases

namespace InvolutionCertificate

private theorem RulesChecked0 :
    ((List.range' 0 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked32 :
    ((List.range' 32 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked64 :
    ((List.range' 64 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked96 :
    ((List.range' 96 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked128 :
    ((List.range' 128 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked160 :
    ((List.range' 160 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked192 :
    ((List.range' 192 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked224 :
    ((List.range' 224 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked256 :
    ((List.range' 256 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked288 :
    ((List.range' 288 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked320 :
    ((List.range' 320 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked352 :
    ((List.range' 352 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked384 :
    ((List.range' 384 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked416 :
    ((List.range' 416 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked448 :
    ((List.range' 448 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked480 :
    ((List.range' 480 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked512 :
    ((List.range' 512 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked544 :
    ((List.range' 544 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked576 :
    ((List.range' 576 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked608 :
    ((List.range' 608 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked640 :
    ((List.range' 640 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked672 :
    ((List.range' 672 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked704 :
    ((List.range' 704 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked736 :
    ((List.range' 736 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked768 :
    ((List.range' 768 32).all (checkRule rules)) = true := by decide +kernel

private theorem RulesChecked800 :
    ((List.range' 800 5).all (checkRule rules)) = true := by decide +kernel

theorem RulesChecked (i : ℕ) (hi : i < rules.size) : checkRule rules i := by
  change i < 805 at hi
  have bound : i / 32 < 26 := by omega
  interval_cases h : i / 32

  · exact List.all_eq_true.mp RulesChecked0 i (List.mem_range'.mpr ⟨i - 0, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked32 i (List.mem_range'.mpr ⟨i - 32, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked64 i (List.mem_range'.mpr ⟨i - 64, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked96 i (List.mem_range'.mpr ⟨i - 96, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked128 i (List.mem_range'.mpr ⟨i - 128, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked160 i (List.mem_range'.mpr ⟨i - 160, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked192 i (List.mem_range'.mpr ⟨i - 192, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked224 i (List.mem_range'.mpr ⟨i - 224, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked256 i (List.mem_range'.mpr ⟨i - 256, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked288 i (List.mem_range'.mpr ⟨i - 288, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked320 i (List.mem_range'.mpr ⟨i - 320, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked352 i (List.mem_range'.mpr ⟨i - 352, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked384 i (List.mem_range'.mpr ⟨i - 384, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked416 i (List.mem_range'.mpr ⟨i - 416, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked448 i (List.mem_range'.mpr ⟨i - 448, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked480 i (List.mem_range'.mpr ⟨i - 480, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked512 i (List.mem_range'.mpr ⟨i - 512, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked544 i (List.mem_range'.mpr ⟨i - 544, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked576 i (List.mem_range'.mpr ⟨i - 576, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked608 i (List.mem_range'.mpr ⟨i - 608, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked640 i (List.mem_range'.mpr ⟨i - 640, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked672 i (List.mem_range'.mpr ⟨i - 672, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked704 i (List.mem_range'.mpr ⟨i - 704, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked736 i (List.mem_range'.mpr ⟨i - 736, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked768 i (List.mem_range'.mpr ⟨i - 768, by omega, by omega⟩)

  · exact List.all_eq_true.mp RulesChecked800 i (List.mem_range'.mpr ⟨i - 800, by omega, by omega⟩)

end InvolutionCertificate
