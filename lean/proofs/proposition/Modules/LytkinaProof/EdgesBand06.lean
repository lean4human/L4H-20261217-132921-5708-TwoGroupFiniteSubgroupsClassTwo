import LytkinaProof.EdgesBand05

namespace InvolutionCertificate

private theorem check1536 : ((List.range' 1536 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1552 : ((List.range' 1552 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1568 : ((List.range' 1568 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1584 : ((List.range' 1584 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1600 : ((List.range' 1600 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1616 : ((List.range' 1616 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1632 : ((List.range' 1632 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1648 : ((List.range' 1648 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1664 : ((List.range' 1664 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1680 : ((List.range' 1680 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1696 : ((List.range' 1696 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1712 : ((List.range' 1712 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1728 : ((List.range' 1728 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1744 : ((List.range' 1744 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1760 : ((List.range' 1760 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1776 : ((List.range' 1776 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

theorem edgesBand06 (i : ℕ) (lo : 1536 ≤ i) (hi : i < 1792) (c : Fin 3) :
    checkTransition rules words transitions i c := by
  have lower : 96 ≤ i / 16 := by omega
  have upper : i / 16 < 112 := by omega
  interval_cases h : i / 16

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1536 i (List.mem_range'.mpr ⟨i-1536, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1552 i (List.mem_range'.mpr ⟨i-1552, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1568 i (List.mem_range'.mpr ⟨i-1568, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1584 i (List.mem_range'.mpr ⟨i-1584, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1600 i (List.mem_range'.mpr ⟨i-1600, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1616 i (List.mem_range'.mpr ⟨i-1616, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1632 i (List.mem_range'.mpr ⟨i-1632, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1648 i (List.mem_range'.mpr ⟨i-1648, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1664 i (List.mem_range'.mpr ⟨i-1664, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1680 i (List.mem_range'.mpr ⟨i-1680, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1696 i (List.mem_range'.mpr ⟨i-1696, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1712 i (List.mem_range'.mpr ⟨i-1712, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1728 i (List.mem_range'.mpr ⟨i-1728, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1744 i (List.mem_range'.mpr ⟨i-1744, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1760 i (List.mem_range'.mpr ⟨i-1760, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1776 i (List.mem_range'.mpr ⟨i-1776, by omega, by omega⟩)) c (List.mem_finRange c)

end InvolutionCertificate
