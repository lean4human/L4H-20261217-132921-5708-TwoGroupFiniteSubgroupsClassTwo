import LytkinaProof.EdgesBand04

namespace InvolutionCertificate

private theorem check1280 : ((List.range' 1280 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1296 : ((List.range' 1296 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1312 : ((List.range' 1312 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1328 : ((List.range' 1328 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1344 : ((List.range' 1344 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1360 : ((List.range' 1360 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1376 : ((List.range' 1376 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1392 : ((List.range' 1392 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1408 : ((List.range' 1408 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1424 : ((List.range' 1424 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1440 : ((List.range' 1440 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1456 : ((List.range' 1456 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1472 : ((List.range' 1472 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1488 : ((List.range' 1488 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1504 : ((List.range' 1504 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1520 : ((List.range' 1520 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

theorem edgesBand05 (i : ℕ) (lo : 1280 ≤ i) (hi : i < 1536) (c : Fin 3) :
    checkTransition rules words transitions i c := by
  have lower : 80 ≤ i / 16 := by omega
  have upper : i / 16 < 96 := by omega
  interval_cases h : i / 16

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1280 i (List.mem_range'.mpr ⟨i-1280, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1296 i (List.mem_range'.mpr ⟨i-1296, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1312 i (List.mem_range'.mpr ⟨i-1312, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1328 i (List.mem_range'.mpr ⟨i-1328, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1344 i (List.mem_range'.mpr ⟨i-1344, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1360 i (List.mem_range'.mpr ⟨i-1360, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1376 i (List.mem_range'.mpr ⟨i-1376, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1392 i (List.mem_range'.mpr ⟨i-1392, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1408 i (List.mem_range'.mpr ⟨i-1408, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1424 i (List.mem_range'.mpr ⟨i-1424, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1440 i (List.mem_range'.mpr ⟨i-1440, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1456 i (List.mem_range'.mpr ⟨i-1456, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1472 i (List.mem_range'.mpr ⟨i-1472, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1488 i (List.mem_range'.mpr ⟨i-1488, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1504 i (List.mem_range'.mpr ⟨i-1504, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1520 i (List.mem_range'.mpr ⟨i-1520, by omega, by omega⟩)) c (List.mem_finRange c)

end InvolutionCertificate
