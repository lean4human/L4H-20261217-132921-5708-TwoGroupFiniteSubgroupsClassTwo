import LytkinaProof.EdgesBand03

namespace InvolutionCertificate

private theorem check1024 : ((List.range' 1024 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1040 : ((List.range' 1040 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1056 : ((List.range' 1056 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1072 : ((List.range' 1072 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1088 : ((List.range' 1088 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1104 : ((List.range' 1104 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1120 : ((List.range' 1120 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1136 : ((List.range' 1136 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1152 : ((List.range' 1152 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1168 : ((List.range' 1168 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1184 : ((List.range' 1184 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1200 : ((List.range' 1200 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1216 : ((List.range' 1216 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1232 : ((List.range' 1232 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1248 : ((List.range' 1248 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1264 : ((List.range' 1264 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

theorem edgesBand04 (i : ℕ) (lo : 1024 ≤ i) (hi : i < 1280) (c : Fin 3) :
    checkTransition rules words transitions i c := by
  have lower : 64 ≤ i / 16 := by omega
  have upper : i / 16 < 80 := by omega
  interval_cases h : i / 16

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1024 i (List.mem_range'.mpr ⟨i-1024, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1040 i (List.mem_range'.mpr ⟨i-1040, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1056 i (List.mem_range'.mpr ⟨i-1056, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1072 i (List.mem_range'.mpr ⟨i-1072, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1088 i (List.mem_range'.mpr ⟨i-1088, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1104 i (List.mem_range'.mpr ⟨i-1104, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1120 i (List.mem_range'.mpr ⟨i-1120, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1136 i (List.mem_range'.mpr ⟨i-1136, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1152 i (List.mem_range'.mpr ⟨i-1152, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1168 i (List.mem_range'.mpr ⟨i-1168, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1184 i (List.mem_range'.mpr ⟨i-1184, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1200 i (List.mem_range'.mpr ⟨i-1200, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1216 i (List.mem_range'.mpr ⟨i-1216, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1232 i (List.mem_range'.mpr ⟨i-1232, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1248 i (List.mem_range'.mpr ⟨i-1248, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1264 i (List.mem_range'.mpr ⟨i-1264, by omega, by omega⟩)) c (List.mem_finRange c)

end InvolutionCertificate
