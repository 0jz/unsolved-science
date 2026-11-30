"""Reparacion exacta de un tramo sobre serpientes record.

  python records.py extraer PAGINA_HTML CARPETA      extrae y verifica las serpientes sn9..sn13
  python records.py pasada ARCHIVO W PRESUPUESTO_S SALIDA.json
Cada ventana de W aristas (y ambos extremos con W aristas) se resuelve una vez.
"""
import json
import multiprocessing as mp
import re
import sys
import time

from ortools.sat.python import cp_model

from cpsat2 import F, extraer, leer, modelo
from verificar import comprobar

LIMITE_VENTANA = 60  # None = sin limite
HILOS = 1


def sacar(pagina, carpeta):
    t = open(pagina, encoding="utf-8", errors="replace").read()
    for n in range(9, 14):
        m = re.search(r'id:\s*"sn%d"\s*,\s*ref:\s*"([^"]*)"\s*,\s*ts:\s*((?:"[^"]*"[\s+]*)+)' % n, t)
        ts = "".join(re.findall(r'"([^"]*)"', m.group(2)))
        simbolos = "".join(c for c in ts if c in "0123456789abcdef")  # el resto solo agrupa
        v = [0]
        for c in simbolos:
            d = int(c, 16)
            assert d < n
            v.append(v[-1] ^ (1 << d))
        error = comprobar(n, v)
        print(f"n={n} ref={m.group(1)} longitud={len(v)-1} " + ("VALIDA" if error is None else error))
        if error is None:
            with open(f"{carpeta}/sn{n}_{len(v)-1}.txt", "w") as f:
                f.write(f"{n}\n{' '.join(map(str, v))}\n")


def iniciar(ruta, w):
    global N, S, W
    N, S = leer(ruta)
    W = w


def resolver(tarea):
    tipo, i = tarea
    L = len(S)
    if tipo == "medio":
        fuera, a, b = S[:i] + S[i + W + 1:], S[i], S[i + W]
    elif tipo == "cabeza":
        fuera, a, b = S[W + 1:], None, S[W]
    else:
        fuera, a, b = S[:L - W - 1], S[L - W - 1], None
    ocupados = set(fuera)
    prohibido = ocupados | {v ^ (1 << k) for v in fuera for k in range(N)}
    raiz = a if a is not None else b
    alcanzables, pila = {raiz}, [raiz]
    while pila:  # solo los vertices libres conectados con el extremo fijo
        v = pila.pop()
        for k in range(N):
            u = v ^ (1 << k)
            if u not in alcanzables and (u == a or u == b or u not in prohibido):
                alcanzables.add(u)
                pila.append(u)
    m, x, arc = modelo(N, sorted(alcanzables))
    if a is not None:
        m.Add(arc[F, a] == 1)
    if b is not None:
        m.Add(arc[b, F] == 1)
    for v in x:
        m.AddHint(x[v], v in set(S))
    m.Maximize(sum(x.values()))
    s = cp_model.CpSolver()
    if LIMITE_VENTANA:
        s.parameters.max_time_in_seconds = LIMITE_VENTANA
    s.parameters.num_workers = HILOS
    st = s.Solve(m)
    nueva = None
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        q = extraer(s, arc)
        if len(q) - 1 > W:
            if tipo == "medio":
                nueva = S[:i] + q + S[i + W + 1:]
            elif tipo == "cabeza":
                nueva = q + S[W + 1:]
            else:
                nueva = S[:L - W - 1] + q
            assert comprobar(N, nueva) is None and len(nueva) > L
    return tipo, i, s.StatusName(st), len(alcanzables), nueva


def pasada(ruta, w, presupuesto, salida):
    n, s = leer(ruta)
    tareas = [("cabeza", 0), ("cola", 0)] + [("medio", i) for i in range(len(s) - w)]
    # orden disperso: si se corta por tiempo, la muestra cubre toda la serpiente
    tareas = tareas[:2] + sorted(tareas[2:], key=lambda t: (t[1] * 2654435761) % (1 << 32))
    t0, estados, hechas, libres, mejora = time.time(), {}, 0, 0, None
    with mp.Pool(14, initializer=iniciar, initargs=(ruta, w)) as pool:
        for tipo, i, estado, tam, nueva in pool.imap_unordered(resolver, tareas):
            hechas += 1
            libres += tam
            estados[estado] = estados.get(estado, 0) + 1
            if nueva:
                mejora = len(nueva) - 1
                with open(f"{salida}.mejora_{mejora}.txt", "w") as f:
                    f.write(f"{n}\n{' '.join(map(str, nueva))}\n")
                print(f"MEJORA n={n}: {len(s)-1} -> {mejora} ({tipo} {i})", flush=True)
                break
            if time.time() - t0 > presupuesto:
                break
    r = {"n": n, "longitud": len(s) - 1, "ventana": w, "tareas": len(tareas), "hechas": hechas,
         "estados": estados, "vertices_medios_modelo": round(libres / max(1, hechas), 1),
         "mejora": mejora, "segundos": round(time.time() - t0)}
    print(json.dumps(r), flush=True)
    with open(salida, "w") as f:
        json.dump(r, f)


if __name__ == "__main__":
    if sys.argv[1] == "extraer":
        sacar(sys.argv[2], sys.argv[3])
    else:
        pasada(sys.argv[2], int(sys.argv[3]), float(sys.argv[4]), sys.argv[5])
