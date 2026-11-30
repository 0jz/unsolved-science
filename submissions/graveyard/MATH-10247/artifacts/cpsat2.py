"""Variantes de CP-SAT para serpiente en la caja.

  python cpsat2.py variante N SEGUNDOS NOMBRE     NOMBRE: grado | lin2 | pista:ARCHIVO
  python cpsat2.py lns ARCHIVO SEGUNDOS SEMILLA SALIDA
LNS: borra varios tramos a la vez (a veces los extremos) y deja que el solver reconecte
los trozos en cualquier orden y sentido. Acepta cambios de igual longitud.
"""
import random
import sys
import time

from ortools.sat.python import cp_model

from verificar import comprobar

F = -1


def modelo(n, permitidos):
    m = cp_model.CpModel()
    x = {v: m.NewBoolVar(f"x{v}") for v in permitidos}
    idx = {v: i + 1 for i, v in enumerate(permitidos)}
    idx[F] = 0
    a, arcos = {}, []
    for v in permitidos:
        arcos.append((idx[v], idx[v], x[v].Not()))
        for u, w in [(F, v), (v, F)] + [(v, v ^ (1 << b)) for b in range(n) if v ^ (1 << b) in x]:
            a[u, w] = m.NewBoolVar(f"a{u}_{w}")
            arcos.append((idx[u], idx[w], a[u, w]))
    m.AddCircuit(arcos)
    for v in permitidos:
        for b in range(n):
            w = v ^ (1 << b)
            if v < w and w in x:
                m.AddBoolOr([x[v].Not(), x[w].Not(), a[v, w], a[w, v]])
    return m, x, a


def extraer(s, a):
    sig = {u: w for (u, w), lit in a.items() if s.Value(lit)}
    p, v = [], sig[F]
    while v != F:
        p.append(v)
        v = sig[v]
    return p


def leer(ruta):
    with open(ruta) as f:
        n = int(f.readline())
        s = [int(v) for v in f.readline().split()]
    assert comprobar(n, s) is None
    return n, s


def variante(n, limite, nombre):
    m, x, a = modelo(n, list(range(1 << n)))
    m.Add(a[F, 0] == 1)
    m.Add(a[0, 1] == 1)
    m.Add(a[1, 3] == 1)
    m.Maximize(sum(x.values()))
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = limite
    s.parameters.num_workers = 14
    if nombre == "grado":  # redundante: un vertice usado tiene a lo mas 2 vecinos usados
        for v in x:
            m.Add(sum(x[v ^ (1 << b)] for b in range(n)) + (n - 2) * x[v] <= n)
    elif nombre == "lin2":
        s.parameters.linearization_level = 2
    t = time.time()
    st = s.Solve(m)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        p = extraer(s, a)
        assert comprobar(n, p) is None
        print(f"{nombre} n={n}: longitud={len(p)-1} cota={s.BestObjectiveBound()-1:.0f} "
              f"{s.StatusName(st)} t={time.time()-t:.0f}s", flush=True)
    else:
        print(f"{nombre} n={n}: sin solucion {s.StatusName(st)}", flush=True)


def lns(ruta, total, semilla, salida):
    n, p = leer(ruta)
    rng = random.Random(semilla)
    inicial = len(p) - 1
    t0, it, optimas, cambios = time.time(), 0, 0, 0
    presupuesto = 70
    while time.time() - t0 < total:
        it += 1
        L = len(p)
        borrar = set()
        k = rng.randint(2, 5)
        tam = max(4, presupuesto // k)
        for _ in range(k):
            i = rng.randrange(L)
            borrar.update(range(i, min(L, i + rng.randint(tam // 2, tam * 3 // 2))))
        if rng.random() < 0.3:  # liberar un extremo
            j = rng.randint(5, 30)
            borrar.update(range(j) if rng.random() < 0.5 else range(L - j, L))
        fijos = {p[i] for i in range(L) if i not in borrar}
        interiores = {p[i] for i in range(L) if i not in borrar
                      and (i == 0 or i - 1 not in borrar) and (i == L - 1 or i + 1 not in borrar)}
        vetados = {v ^ (1 << b) for v in interiores for b in range(n)} - fijos
        permitidos = [v for v in range(1 << n) if v not in vetados]
        m, x, a = modelo(n, permitidos)
        for v in fijos:
            m.Add(x[v] == 1)
        for i in range(L - 1):
            if i not in borrar and i + 1 not in borrar:
                m.AddBoolOr([a[p[i], p[i + 1]], a[p[i + 1], p[i]]])
        viejos = {p[i] for i in borrar}
        usados = set(p)
        for v in permitidos:
            m.AddHint(x[v], v in usados)
        # primero la longitud; a igualdad, preferir vertices distintos
        m.Maximize(1000 * sum(x.values()) - sum(x[v] for v in viejos if v in x))
        s = cp_model.CpSolver()
        s.parameters.max_time_in_seconds = 10
        s.parameters.num_workers = 1
        s.parameters.random_seed = rng.randrange(1 << 30)
        st = s.Solve(m)
        if st == cp_model.OPTIMAL:
            optimas += 1
            presupuesto = min(160, presupuesto + 1)
        else:
            presupuesto = max(30, presupuesto - 3)
        if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            continue
        q = extraer(s, a)
        if len(q) >= len(p) and set(q) != usados:
            assert comprobar(n, q) is None
            if len(q) > len(p):
                print(f"mejora: {len(q)-1} (iteracion {it}, {time.time()-t0:.0f}s)", flush=True)
            p = q
            cambios += 1
            with open(salida, "w") as f:
                f.write(f"{n}\n{' '.join(map(str, p))}\n")
    print(f"semilla={semilla} {inicial} -> {len(p)-1} iteraciones={it} optimas={optimas} "
          f"cambios={cambios} presupuesto_final={presupuesto}", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "variante":
        variante(int(sys.argv[2]), float(sys.argv[3]), sys.argv[4])
    else:
        lns(sys.argv[2], float(sys.argv[3]), int(sys.argv[4]), sys.argv[5])
