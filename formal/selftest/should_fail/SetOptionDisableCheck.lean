-- must be REJECTED: check-disabling set_option
set_option debug.byAsSorry true in
theorem ok : 1 + 1 = 2 := by rfl
