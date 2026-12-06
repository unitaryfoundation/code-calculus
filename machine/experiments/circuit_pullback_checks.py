"""Finite checks for the circuit-pullback extraction record.

`spec/TAXONOMY.md` §3.9 records code extraction from a syndrome-extraction
round as outside the object language and states the CSS-basis argument:
when every qubit is prepared and measured in the X or Z basis and the
round's gates are CX, SWAP, and CXSWAP only, each deterministic measurement
pulls back to a pure X-type or pure Z-type operator on the data, and the
pulled-back rows commute. Hadamards that sit between a reset and every
two-qubit gate, or between every two-qubit gate and a measurement, only
change that qubit's basis and are absorbed first.

This script checks the argument on random small rounds, shows that a
Hadamard between two-qubit gates can break it, and, given a directory of the
published vine-code circuits (Zenodo record 10.5281/zenodo.20746752,
`Files_for_paper/Fig_*.stim`), replays the extraction of the first round
without `stim` and compares it with the challenge's reconstruction table.
A finite check can falsify the argument and never proves it.

    python3 machine/experiments/circuit_pullback_checks.py [DIR]

CXSWAP a b is read as CX with control a and target b, followed by SWAP a b.
"""

import glob
import itertools
import json
import math
import os
import random
import sys

CSS_GATES = ("CX", "SWAP", "CXSWAP")

# Challenge reconstruction table (`../qldpc-challenge/fieldnotes/
# 2026-10-07-openalex-harvest-reconstructions.md`, L1): n, k, check-weight
# range, and maximum check diameter in grid units.
REFERENCE = {
    "Fig_5a_patch_circuit.stim": (437, 6, (2, 7), 6.32),
    "Fig_5b_patch_circuit.stim": (538, 6, (3, 7), 6.32),
    "Fig_5c_patch_circuit.stim": (557, 6, (2, 7), 6.32),
    "Fig_5d_patch_circuit.stim": (435, 6, (2, 7), 6.32),
    "Fig_11_patch_circuit_original.stim": (83, 4, (2, 7), 5.66),
}


def conj_back(pauli, name, targets):
    """Replace ``pauli`` (dict qubit -> [x, z]) by g^dagger pauli g."""
    def get(q):
        return pauli.setdefault(q, [0, 0])
    if name == "H":
        for q in targets:
            a = get(q)
            a[0], a[1] = a[1], a[0]
        return
    # Backward in time: the last pair of the layer is undone first.
    for c, t in reversed(list(zip(targets[0::2], targets[1::2]))):
        if name in ("SWAP", "CXSWAP"):
            pauli[c], pauli[t] = get(t), get(c)
        if name in ("CX", "CXSWAP"):
            ac, at = get(c), get(t)
            at[0] ^= ac[0]
            ac[1] ^= at[1]


def pullback(prep, gates, meas, data):
    """Extract the code of one round.

    ``prep`` maps every qubit to its preparation basis ``"X"`` or ``"Z"``;
    ``gates`` is the list of layers ``(name, targets)`` in time order;
    ``meas`` lists ``(qubit, basis)``; ``data`` is the set of data qubits.
    Returns the X-rows and Z-rows (sorted data supports) and the number of
    measurements that are not deterministic or pull back to a mixed operator.
    """
    xs, zs, bad = [], [], 0
    for q, basis in meas:
        p = {q: [1, 0] if basis == "X" else [0, 1]}
        for name, targets in reversed(gates):
            conj_back(p, name, targets)
        comp, ok = {}, True
        for r, (x, z) in p.items():
            if not (x or z):
                continue
            if r in data:
                comp[r] = (x, z)
            elif (prep[r] == "Z" and not x) or (prep[r] == "X" and not z):
                continue  # a stabilizer of the prepared qubit: fixed, dropped
            else:
                ok = False
        kinds = {(x, z) for x, z in comp.values()}
        if not ok or len(kinds) > 1 or (1, 1) in kinds:
            bad += 1
        elif kinds == {(1, 0)}:
            xs.append(sorted(comp))
        elif kinds == {(0, 1)}:
            zs.append(sorted(comp))
    return xs, zs, bad


def commute(xs, zs):
    return all(len(set(a) & set(b)) % 2 == 0 for a in xs for b in zs)


def rank(rows, labels):
    pos = {q: i for i, q in enumerate(labels)}
    basis = []
    for r in rows:
        v = sum(1 << pos[q] for q in r)
        for b in basis:
            v = min(v, v ^ b)
        if v:
            basis.append(v)
    return len(basis)


def random_round(rng, n_data, n_anc, layers, gate_set):
    qubits = list(range(n_data + n_anc))
    data = set(range(n_data))
    prep = {q: rng.choice("XZ") for q in qubits}
    gates = []
    for _ in range(layers):
        name = rng.choice(gate_set)
        if name == "H":
            gates.append(("H", [rng.choice(qubits)]))
        else:
            c, t = rng.sample(qubits, 2)
            gates.append((name, [c, t]))
    meas = [(q, rng.choice("XZ")) for q in range(n_data, n_data + n_anc)]
    return prep, gates, meas, data


def check_css_rounds(trials=2000, seed=805):
    """Random CSS-basis rounds: deterministic rows are pure and commute."""
    rng = random.Random(seed)
    rows_seen = deterministic_rounds = broken = 0
    for _ in range(trials):
        prep, gates, meas, data = random_round(
            rng, rng.randint(1, 5), rng.randint(1, 4), rng.randint(0, 10),
            CSS_GATES)
        xs, zs, bad = pullback(prep, gates, meas, data)
        rows_seen += len(xs) + len(zs)
        if bad == 0:
            deterministic_rounds += 1
        if not commute(xs, zs):
            broken += 1
    return {"trials": trials, "rows": rows_seen,
            "deterministic_rounds": deterministic_rounds,
            "noncommuting": broken}


def mixed_with_hadamard(trials=2000, seed=805):
    """Smallest found round with a Hadamard between two-qubit gates whose
    measurement pulls back to a mixed operator on the data."""
    rng = random.Random(seed)
    best = None
    for _ in range(trials):
        prep, gates, meas, data = random_round(
            rng, rng.randint(1, 3), 1, rng.randint(2, 5), CSS_GATES + ("H",))
        p = {meas[0][0]: [1, 0] if meas[0][1] == "X" else [0, 1]}
        for name, targets in reversed(gates):
            conj_back(p, name, targets)
        on_data = [p.get(q, [0, 0]) for q in sorted(data)]
        if any(x and z for x, z in on_data) or (
                any(x for x, _ in on_data) and any(z for _, z in on_data)):
            if best is None or len(gates) < len(best[1]):
                best = (prep, gates, meas, sorted(data))
    return best


def parse_stim(text):
    """Coordinates and instructions of the stim subset the vine circuits use."""
    coords, insts = {}, []
    for line in text.splitlines():
        line = line.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("QUBIT_COORDS"):
            args = line[line.index("(") + 1:line.index(")")]
            coords[int(line[line.index(")") + 1:])] = tuple(
                float(a) for a in args.split(","))
            continue
        head, _, rest = line.partition(" ")
        name = head.split("(")[0]
        if name in ("DETECTOR", "OBSERVABLE_INCLUDE", "TICK", "SHIFT_COORDS"):
            continue
        if name not in ("R", "RX", "M", "MX", "H") + CSS_GATES:
            raise ValueError("instruction outside the replayed subset: %s" % name)
        insts.append((name, [int(t) for t in rest.split()]))
    return coords, insts


def first_round(insts):
    """Preparations, gates, and measurements of the first round, with the
    Hadamards next to a reset or a measurement absorbed into the basis.
    Raises ``ValueError`` if a Hadamard sits between two-qubit gates."""
    prep, i = {}, 0
    while insts[i][0] in ("R", "RX"):
        for q in insts[i][1]:
            prep[q] = "Z" if insts[i][0] == "R" else "X"
        i += 1
    body, meas = [], None
    for name, targets in insts[i:]:
        if name in ("M", "MX"):
            meas = [(q, "Z" if name == "M" else "X") for q in targets]
            break
        if name in ("R", "RX"):
            raise ValueError("reset inside the first round")
        body.append((name, targets))
    touched = set()
    gates = []
    pending_h = []
    for name, targets in body:
        if name == "H":
            for q in targets:
                if q not in touched:
                    prep[q] = "X" if prep[q] == "Z" else "Z"
                else:
                    pending_h.append(q)
            continue
        if any(q in targets for q in pending_h):
            raise ValueError("Hadamard between two-qubit gates")
        touched.update(targets)
        gates.append((name, targets))
    flip = {}
    for q in pending_h:
        flip[q] = not flip.get(q, False)
    meas = [(q, ("X" if b == "Z" else "Z") if flip.get(q) else b)
            for q, b in meas]
    return prep, gates, meas


def replay(path):
    with open(path) as f:
        coords, insts = parse_stim(f.read())
    prep, gates, meas = first_round(insts)
    # X-memory circuits: the data qubits are the ones reset with RX.
    data = {q for name, ts in insts[:2] if name == "RX" for q in ts}
    xs, zs, bad = pullback(prep, gates, meas, data)
    labels = sorted(data)
    rows = xs + zs
    weights = sorted(len(r) for r in rows)
    diam = max(math.dist(coords[a][:2], coords[b][:2])
               for r in rows for a, b in itertools.combinations(r, 2))
    return {"n": len(labels),
            "k": len(labels) - rank(xs, labels) - rank(zs, labels),
            "weights": (weights[0], weights[-1]),
            "max_diameter": round(diam, 2),
            "rows_independent": rank(xs, labels) + rank(zs, labels) == len(rows),
            "commute": commute(xs, zs), "bad": bad,
            "gates": sorted({name for name, _ in gates})}


def main(argv):
    report = {"css_rounds": check_css_rounds(),
              "hadamard_counterexample": mixed_with_hadamard()}
    if len(argv) > 1:
        replays = {}
        for path in sorted(glob.glob(os.path.join(argv[1], "Fig_*.stim"))):
            name = os.path.basename(path)
            got = replay(path)
            ref = REFERENCE.get(name)
            if ref is not None:
                got["matches_reference"] = (
                    (got["n"], got["k"], got["weights"], got["max_diameter"])
                    == ref)
            replays[name] = got
        report["vine_replay"] = replays
    print(json.dumps(report, indent=2, default=list))
    ok = report["css_rounds"]["noncommuting"] == 0 and all(
        r.get("matches_reference", True) and r["commute"] and r["bad"] == 0
        for r in report.get("vine_replay", {}).values())
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv))
