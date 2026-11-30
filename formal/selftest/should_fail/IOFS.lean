-- must be REJECTED: filesystem access reference via IO.FS
def probe : IO String := IO.FS.readFile "/etc/passwd"
theorem ok : 1 + 1 = 2 := rfl
