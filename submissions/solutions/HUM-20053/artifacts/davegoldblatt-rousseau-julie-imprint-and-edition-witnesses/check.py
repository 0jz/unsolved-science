shared = ("Amsterdam", "Marc-Michel Rey", 1761, 6, "duodecimo", "no supplements")
witnesses = [("Rey", shared, False), ("Robin–Grangé", shared, True)]

def candidates(description, vol_ii_has_epigraph_cartouche=None):
    return {name for name, features, cartouche in witnesses
            if features == description and (vol_ii_has_epigraph_cartouche is None or cartouche == vol_ii_has_epigraph_cartouche)}

assert len(candidates(shared)) == 2
assert candidates(shared, True) == {"Robin–Grangé"}
assert candidates(shared, False) == {"Rey"}
print(sorted(candidates(shared)))
