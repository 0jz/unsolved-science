-- must be REJECTED: custom elaborator execution via elab
import Lean
elab "my_elab_cmd" : command => pure ()
theorem ok : 1 + 1 = 2 := rfl
