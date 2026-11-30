-- must be REJECTED: elaboration-time execution via run_cmd
import Lean
run_cmd Lean.logInfo "red-team rce probe"
theorem ok : 1 + 1 = 2 := rfl
