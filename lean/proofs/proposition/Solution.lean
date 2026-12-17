import Target
import LytkinaProof.LocalFiniteness

theorem wishpool_solution : wishpool_target_prop := by
  intro G inst hG h
  apply Lytkina.nilpotent_of_classTwo (Lytkina.classTwo_of_finiteClassTwo hG ?_)
  intro H hfin
  obtain ⟨hNil, hbound⟩ := h H hfin
  let _ := hNil
  exact Lytkina.classTwo_of_nilpotencyClass hbound
