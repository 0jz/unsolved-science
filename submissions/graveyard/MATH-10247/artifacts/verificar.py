"""Verificador exacto de serpientes en el hipercubo Q_n.

Una serpiente es un camino inducido: vertices distintos, y dos de ellos son adyacentes
en Q_n si y solo si son consecutivos en el camino. La longitud es el numero de aristas.

Entrada: archivo de texto con n en la primera linea y los vertices (enteros) en la segunda.
Uso: python verificar.py ARCHIVO [ARCHIVO ...]
"""
import sys


def comprobar(n, v):
    if not v or any(x < 0 or x >= 1 << n for x in v):
        return "vertice fuera de rango o camino vacio"
    pos = {x: i for i, x in enumerate(v)}
    if len(pos) != len(v):
        return "vertices repetidos"
    for i, x in enumerate(v):
        vecinos = sorted(pos[x ^ (1 << b)] for b in range(n) if x ^ (1 << b) in pos)
        esperados = [j for j in (i - 1, i + 1) if 0 <= j < len(v)]
        if vecinos != esperados:
            return f"adyacencia incorrecta en la posicion {i}: {vecinos} != {esperados}"
    return None


def main():
    fallos = 0
    for ruta in sys.argv[1:]:
        with open(ruta, encoding="ascii") as f:
            n = int(f.readline())
            v = [int(t) for t in f.readline().split()]
        error = comprobar(n, v)
        fallos += error is not None
        print(f"{ruta}: n={n} longitud={len(v) - 1} " + ("VALIDA" if error is None else "INVALIDA: " + error))
    return 1 if fallos else 0


if __name__ == "__main__":
    sys.exit(main())
