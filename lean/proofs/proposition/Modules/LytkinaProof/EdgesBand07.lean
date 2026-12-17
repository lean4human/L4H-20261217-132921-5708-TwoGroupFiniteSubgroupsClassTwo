import LytkinaProof.EdgesBand06

namespace InvolutionCertificate

private theorem check1792 : ((List.range' 1792 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1808 : ((List.range' 1808 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1824 : ((List.range' 1824 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1840 : ((List.range' 1840 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1856 : ((List.range' 1856 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1872 : ((List.range' 1872 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1888 : ((List.range' 1888 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1904 : ((List.range' 1904 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1920 : ((List.range' 1920 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1936 : ((List.range' 1936 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1952 : ((List.range' 1952 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1968 : ((List.range' 1968 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check1984 : ((List.range' 1984 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check2000 : ((List.range' 2000 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check2016 : ((List.range' 2016 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

private theorem check2032 : ((List.range' 2032 16).all (fun i => (List.finRange 3).all (checkTransition rules words transitions i))) = true := by
  decide +kernel

theorem edgesBand07 (i : ℕ) (lo : 1792 ≤ i) (hi : i < 2048) (c : Fin 3) :
    checkTransition rules words transitions i c := by
  have lower : 112 ≤ i / 16 := by omega
  have upper : i / 16 < 128 := by omega
  interval_cases h : i / 16

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1792 i (List.mem_range'.mpr ⟨i-1792, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1808 i (List.mem_range'.mpr ⟨i-1808, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1824 i (List.mem_range'.mpr ⟨i-1824, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1840 i (List.mem_range'.mpr ⟨i-1840, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1856 i (List.mem_range'.mpr ⟨i-1856, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1872 i (List.mem_range'.mpr ⟨i-1872, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1888 i (List.mem_range'.mpr ⟨i-1888, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1904 i (List.mem_range'.mpr ⟨i-1904, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1920 i (List.mem_range'.mpr ⟨i-1920, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1936 i (List.mem_range'.mpr ⟨i-1936, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1952 i (List.mem_range'.mpr ⟨i-1952, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1968 i (List.mem_range'.mpr ⟨i-1968, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check1984 i (List.mem_range'.mpr ⟨i-1984, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check2000 i (List.mem_range'.mpr ⟨i-2000, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check2016 i (List.mem_range'.mpr ⟨i-2016, by omega, by omega⟩)) c (List.mem_finRange c)

  · exact List.all_eq_true.mp (List.all_eq_true.mp check2032 i (List.mem_range'.mpr ⟨i-2032, by omega, by omega⟩)) c (List.mem_finRange c)

end InvolutionCertificate
