import LytkinaProof.EdgesBand08

namespace InvolutionCertificate

theorem EdgesChecked (i : ℕ) (hi : i < words.size) (c : Fin 3) :
    checkTransition rules words transitions i c := by
  change i < 2080 at hi
  have upper : i / 256 < 9 := by omega
  interval_cases h : i / 256

  · exact edgesBand00 i (by omega) (by omega) c

  · exact edgesBand01 i (by omega) (by omega) c

  · exact edgesBand02 i (by omega) (by omega) c

  · exact edgesBand03 i (by omega) (by omega) c

  · exact edgesBand04 i (by omega) (by omega) c

  · exact edgesBand05 i (by omega) (by omega) c

  · exact edgesBand06 i (by omega) (by omega) c

  · exact edgesBand07 i (by omega) (by omega) c

  · exact edgesBand08 i (by omega) (by omega) c

end InvolutionCertificate
