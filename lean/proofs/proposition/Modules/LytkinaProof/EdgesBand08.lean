import LytkinaProof.EdgesBand07

namespace InvolutionCertificate

private theorem check2048 : ((List.range' 2048 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check2064 : ((List.range' 2064 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

theorem edgesBand08 (i : ℕ) (lo : 2048 ≤ i) (hi : i < 2080) (c : Fin 3) :
    checkTransition rules words transitions i c := by
  have lower : 128 ≤ i / 16 := by omega
  have upper : i / 16 < 130 := by omega
  interval_cases h : i / 16

  · exact List.all_eq_true.mp (List.all_eq_true.mp check2048 i (List.mem_range'.mpr ⟨i-2048, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check2064 i (List.mem_range'.mpr ⟨i-2064, by omega, by omega⟩)) c (List.mem_finRange c)

end InvolutionCertificate
