"""Reparacion de un tramo sin limite de tiempo, reanudable.

  python sinlimite.py CARPETA_RECORDS REGISTRO.jsonl
Recorre w = 75, 90, 105, ... y en cada w las serpientes sn9..sn13. Cada ventana resuelta
se anota en el registro; al volver a ejecutar se saltan las ya anotadas como OPTIMAL.
Se detiene solo si alguna serpiente se alarga o si se interrumpe el proceso.
"""
import glob
import itertools
import json
import multiprocessing as mp
import os
import sys
import time

import records
from cpsat2 import leer

PROCESOS, HILOS = 2, 8


def iniciar():
    records.LIMITE_VENTANA, records.HILOS = None, HILOS


def tarea(t):
    ruta, w, tipo, i = t
    records.iniciar(ruta, w)
    t0 = time.time()
    _, _, estado, tam, nueva = records.resolver((tipo, i))
    return t, estado, tam, nueva, time.time() - t0


def main():
    carpeta, registro = sys.argv[1], sys.argv[2]
    rutas = sorted(glob.glob(os.path.join(carpeta, "sn*.txt")), key=lambda r: leer(r)[0])
    hechas = set()
    if os.path.exists(registro):
        with open(registro) as f:
            for linea in f:
                r = json.loads(linea)
                if r["estado"] == "OPTIMAL":
                    hechas.add((r["n"], r["w"], r["tipo"], r["i"]))
    with mp.Pool(PROCESOS, initializer=iniciar) as pool, open(registro, "a") as log:
        for w in itertools.count(75, 15):
            for ruta in rutas:
                n, s = leer(ruta)
                if w >= len(s) - 1:
                    continue
                todas = [("cabeza", 0), ("cola", 0)] + [("medio", i) for i in range(len(s) - w)]
                tareas = [(ruta, w, tp, i) for tp, i in todas if (n, w, tp, i) not in hechas]
                t0, peor = time.time(), 0.0
                for (_, _, tp, i), estado, tam, nueva, seg in pool.imap_unordered(tarea, tareas):
                    peor = max(peor, seg)
                    log.write(json.dumps({"n": n, "w": w, "tipo": tp, "i": i, "estado": estado,
                                          "vertices": tam, "s": round(seg, 2)}) + "\n")
                    log.flush()
                    if nueva:
                        destino = f"{ruta}.mejora_{len(nueva)-1}"
                        with open(destino, "w") as f:
                            f.write(f"{n}\n{' '.join(map(str, nueva))}\n")
                        print(f"MEJORA n={n}: {len(s)-1} -> {len(nueva)-1} en {destino}", flush=True)
                        return
                print(f"completo n={n} w={w}: {len(todas)} ventanas, sin mejora, "
                      f"{time.time()-t0:.0f}s, la mas lenta {peor:.0f}s", flush=True)


if __name__ == "__main__":
    main()
