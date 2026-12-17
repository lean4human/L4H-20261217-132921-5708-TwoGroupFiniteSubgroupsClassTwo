import LytkinaProof.EdgesBand02

namespace InvolutionCertificate

private theorem check768 : ((List.range' 768 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check784 : ((List.range' 784 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check800 : ((List.range' 800 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check816 : ((List.range' 816 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check832 : ((List.range' 832 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check848 : ((List.range' 848 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check864 : ((List.range' 864 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check880 : ((List.range' 880 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check896 : ((List.range' 896 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check912 : ((List.range' 912 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check928 : ((List.range' 928 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check944 : ((List.range' 944 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check960 : ((List.range' 960 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check976 : ((List.range' 976 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check992 : ((List.range' 992 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1008 : ((List.range' 1008 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

theorem edgesBand03 (i : ℕ) (lo : 768 ≤ i) (hi : i < 1024) (c : Fin 3) :
    checkTransition rules words transitions i c := by
  have lower : 48 ≤ i / 16 := by omega
  have upper : i / 16 < 64 := by omega
  interval_cases h : i / 16

  · exact List.all_eq_true.mp (List.all_eq_true.mp check768 i (List.mem_range'.mpr ⟨i-768, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check784 i (List.mem_range'.mpr ⟨i-784, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check800 i (List.mem_range'.mpr ⟨i-800, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check816 i (List.mem_range'.mpr ⟨i-816, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check832 i (List.mem_range'.mpr ⟨i-832, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check848 i (List.mem_range'.mpr ⟨i-848, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check864 i (List.mem_range'.mpr ⟨i-864, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check880 i (List.mem_range'.mpr ⟨i-880, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check896 i (List.mem_range'.mpr ⟨i-896, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check912 i (List.mem_range'.mpr ⟨i-912, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check928 i (List.mem_range'.mpr ⟨i-928, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check944 i (List.mem_range'.mpr ⟨i-944, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check960 i (List.mem_range'.mpr ⟨i-960, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check976 i (List.mem_range'.mpr ⟨i-976, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check992 i (List.mem_range'.mpr ⟨i-992, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1008 i (List.mem_range'.mpr ⟨i-1008, by omega, by omega⟩)) c (List.mem_finRange c)

end InvolutionCertificate
