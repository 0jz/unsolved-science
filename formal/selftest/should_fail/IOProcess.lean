-- must be REJECTED: subprocess execution reference via IO.Process
def probe : IO IO.Process.Output := IO.Process.output { cmd := "echo", args := #["hi"] }
theorem ok : 1 + 1 = 2 := rfl
