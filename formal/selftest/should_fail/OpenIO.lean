-- must be REJECTED: importing IO namespace via open ... IO
open IO in
def probe : Unit := ()
theorem ok : 1 + 1 = 2 := rfl
