import CodeCalculus.State
import CodeCalculus.Invariants

namespace CodeCalculus

-- Pinned fixture states selected from machine/fixtures/mvp_fixtures.json. Definitions only; the replay of these states lives in FixtureReplay.lean, on kernel `decide` since 2026-10-29 (issue #252).
def fixture_W0_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W3_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W3_result : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W4_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W5_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

-- W5's result: the JSON names the new row `c1`, a metavariable for the next
-- canonical mint (a review caveat). Over `used = {a1, a2, b1}` that mint is rank 2
-- (`a3`), and the row is appended as `addState` appends it. Originally
-- (2026-10-29) this definition hard-coded rank 20000 and was not the
-- transition's output (review findings).
def fixture_W5_result : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] },
    { id := 2, sector := Sector.Z, support := [1] }
  ],
  used := [0, 1, 10000, 2]
}

def fixture_W6_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W7_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

-- W7's result: the loop mints rank 2 (`a3`) for the JSON's `c2`, appended
-- after the surviving rows. Originally this definition hard-coded rank
-- 20001 (review findings).
def fixture_W7_result : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] },
    { id := 2, sector := Sector.X, support := [1, 3] }
  ],
  used := [0, 1, 10000, 2]
}

def fixture_W8_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W9_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

-- W9's result: both X rows deleted, `used` unchanged.
def fixture_W9_result : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W10_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W11_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W12_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W13_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W14_result : CodeState := {
  Q := [1, 2, 3, 4],
  rows := [
    { id := 50000, sector := Sector.X, support := [1, 2] },
    { id := 60000, sector := Sector.X, support := [3, 4] }
  ],
  used := [50000, 60000]
}

def fixture_W16_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

-- W16's result: one row of each sector deleted, `used` unchanged.
def fixture_W16_result : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 1, sector := Sector.X, support := [2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W22_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W23_initial : CodeState := {
  Q := [0, 1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [0, 1] },
    { id := 10000, sector := Sector.Z, support := [0, 1] }
  ],
  used := [0, 10000]
}

def fixture_W23_result : CodeState := {
  Q := [0, 1, 2, 3],
  rows := [
    { id := 10000, sector := Sector.Z, support := [0, 1] }
  ],
  used := [0, 10000]
}



def fixture_W1_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 2, sector := Sector.X, support := [1, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 2, 10000]
}

def fixture_W2_initial : CodeState := {
  Q := [1, 2],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 10000, sector := Sector.Z, support := [1] }
  ],
  used := [0, 10000]
}


-- Direct-sum pair fixtures (W14, W15, W21): the initial state of these
-- fixtures is a *pair* of named summands, not a single CodeState, so each
-- summand is transcribed under its fixture key. Identifiers follow the
-- W14 result convention (p1 = 50000, q1 = 60000); W21's two summands both
-- mint `p1`, which is exactly the used-set overlap the fixture tests.

def fixture_W14_S_L : CodeState := {
  Q := [1, 2],
  rows := [
    { id := 50000, sector := Sector.X, support := [1, 2] }
  ],
  used := [50000]
}

def fixture_W14_S_R : CodeState := {
  Q := [3, 4],
  rows := [
    { id := 60000, sector := Sector.X, support := [3, 4] }
  ],
  used := [60000]
}

-- W15: `S_L` is a ref to W14.initial_state.S_L; `S_R_prime` is the empty
-- display on Q = [2,3] (itself well-formed). The fixture's point: the two
-- namespaces overlap at qubit 2, so C-DIRECT-SUM is inapplicable.
def fixture_W15_S_L : CodeState := fixture_W14_S_L

def fixture_W15_S_R_prime : CodeState := {
  Q := [2, 3],
  rows := [],
  used := []
}

-- W21: `S_L` equals W14's left summand; `S_R_double_prime` carries the same
-- identifier p1 (50000) on the disjoint namespace [3,4], so the qubit
-- premise holds and the used-set premise fails.
def fixture_W21_S_L : CodeState := fixture_W14_S_L

def fixture_W21_S_R_double_prime : CodeState := {
  Q := [3, 4],
  rows := [
    { id := 50000, sector := Sector.X, support := [3, 4] }
  ],
  used := [50000]
}

-- W26: a sharpening of W21. The identifier p1 (50000) is live in both
-- summands, and the two `used` sets are unequal, so a test of `used`-set
-- equality accepts the sum and the disjointness premise refuses it.
def fixture_W26_S_L : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 50000, sector := Sector.X, support := [1, 2] },
    { id := 50001, sector := Sector.X, support := [2, 3] }
  ],
  used := [50000, 50001]
}

def fixture_W26_S_R_shared : CodeState := {
  Q := [4, 5],
  rows := [
    { id := 50000, sector := Sector.X, support := [4, 5] }
  ],
  used := [50000]
}

-- W27: the displayed Z rows are dependent (b3 = b1 + b2); I1 holds.
def fixture_W27_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 3] },
    { id := 10001, sector := Sector.Z, support := [2, 3] },
    { id := 10002, sector := Sector.Z, support := [1, 2] }
  ],
  used := [0, 10000, 10001, 10002]
}

-- W28: the row a3 has support {4, 5}, outside Q; I1 to I5 hold as written.
def fixture_W28_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 2, sector := Sector.X, support := [4, 5] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 2, 10000]
}

-- W25: the initial state is a ref to W0, and the term `delete_{a1}` gives
-- A1, the result state of W3. The judged claim, certificate inheritance,
-- is replayed in `CertificateInstances.lean`.
def fixture_W25_initial : CodeState := fixture_W0_initial

def fixture_W25_result : CodeState := fixture_W3_result

-- W29: the initial state is a ref to W0; `delete_{a1}; delete_{a2}` leaves
-- the Z row alone.
def fixture_W29_initial : CodeState := fixture_W0_initial

def fixture_W29_result : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

-- W30: E-PEEL positive (`peel(1, X; a1)`).
def fixture_W30_initial : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] }
  ],
  used := [0, 10000]
}

def fixture_W30_result : CodeState := {
  Q := [2, 3],
  rows := [
    { id := 10000, sector := Sector.Z, support := [2, 3] }
  ],
  used := [0, 10000]
}

def fixture_W31_initial : CodeState := fixture_W0_initial

def fixture_W32_initial : CodeState := fixture_W0_initial

-- W32: E-PUNCTURE positive (`puncture(1)` on W0).
def fixture_W32_result : CodeState := {
  Q := [2, 3],
  rows := [
    { id := 1, sector := Sector.X, support := [2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W33_initial : CodeState := fixture_W0_initial

def fixture_W34_initial : CodeState := fixture_W0_initial

-- W34: E-EXTEND positive (`extend([4]; [(X, [4])])` on W0).
def fixture_W34_result : CodeState := {
  Q := [1, 2, 3, 4],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] },
    { id := 2, sector := Sector.X, support := [4] }
  ],
  used := [0, 1, 10000, 2]
}

def fixture_W35_initial : CodeState := fixture_W0_initial

def fixture_W36_initial : CodeState := fixture_W0_initial

-- W36: E-LOCAL-HADAMARD positive (`hadamard([1, 2, 3])` on W0).
def fixture_W36_result : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.Z, support := [1, 2] },
    { id := 1, sector := Sector.Z, support := [2, 3] },
    { id := 10000, sector := Sector.X, support := [1, 2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W37_initial : CodeState := fixture_W0_initial

def fixture_W38_initial : CodeState := fixture_W0_initial

-- W38: P-REBASE positive (`rebase(X; [[1, 1], [0, 1]])` on W0).
def fixture_W38_result : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 10000, sector := Sector.Z, support := [1, 2, 3] },
    { id := 2, sector := Sector.X, support := [1, 3] },
    { id := 3, sector := Sector.X, support := [2, 3] }
  ],
  used := [0, 1, 10000, 2, 3]
}

def fixture_W39_initial : CodeState := fixture_W0_initial

-- W40/W41: E-SPLIT positive and refusal.
def fixture_W40_initial : CodeState := {
  Q := [1, 2, 3, 4],
  rows := [
    { id := 0, sector := Sector.X, support := [1, 2, 3, 4] },
    { id := 10000, sector := Sector.Z, support := [1, 2] },
    { id := 10001, sector := Sector.Z, support := [3, 4] }
  ],
  used := [0, 10000, 10001]
}

def fixture_W40_result : CodeState := {
  Q := [1, 2, 3, 4],
  rows := [
    { id := 10000, sector := Sector.Z, support := [1, 2] },
    { id := 10001, sector := Sector.Z, support := [3, 4] }
  ],
  used := [0, 10000, 10001]
}

def fixture_W41_initial : CodeState := fixture_W40_initial

def fixture_W42_initial : CodeState := fixture_W0_initial

-- W42: P-RELABEL positive (`relabel([(1, 10), (2, 20), (3, 30)])` on W0).
def fixture_W42_result : CodeState := {
  Q := [10, 20, 30],
  rows := [
    { id := 0, sector := Sector.X, support := [10, 20] },
    { id := 1, sector := Sector.X, support := [20, 30] },
    { id := 10000, sector := Sector.Z, support := [10, 20, 30] }
  ],
  used := [0, 1, 10000]
}

def fixture_W43_initial : CodeState := fixture_W0_initial

-- W44/W45: E-DECOUPLE positive and refusal.
def fixture_W44_initial : CodeState := {
  Q := [0, 1],
  rows := [
    { id := 0, sector := Sector.X, support := [0, 1] },
    { id := 10000, sector := Sector.Z, support := [0, 1] }
  ],
  used := [0, 10000]
}

def fixture_W44_result : CodeState := {
  Q := [0, 1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [0, 1, 2, 3] },
    { id := 10000, sector := Sector.Z, support := [0, 1] },
    { id := 1, sector := Sector.X, support := [2] },
    { id := 2, sector := Sector.X, support := [3] }
  ],
  used := [0, 10000, 1, 2]
}

def fixture_W45_initial : CodeState := fixture_W44_initial

-- W46/W47: E-GRAFT positive and refusal.
def fixture_W46_initial : CodeState := {
  Q := [0, 1, 2, 3, 4],
  rows := [
    { id := 0, sector := Sector.X, support := [0, 1] },
    { id := 1, sector := Sector.X, support := [0, 2, 3, 4] },
    { id := 10000, sector := Sector.Z, support := [0, 1, 2] },
    { id := 10001, sector := Sector.Z, support := [3, 4] }
  ],
  used := [0, 1, 10000, 10001]
}

def fixture_W46_result : CodeState := {
  Q := [1, 2, 3, 4],
  rows := [
    { id := 10000, sector := Sector.Z, support := [1, 2] },
    { id := 10001, sector := Sector.Z, support := [3, 4] },
    { id := 2, sector := Sector.X, support := [1, 2, 3, 4] }
  ],
  used := [0, 1, 10000, 10001, 2]
}

def fixture_W47_initial : CodeState := fixture_W46_initial

-- W48/W49: C-COLUMN-CNOT positive and refusal.
def fixture_W48_initial : CodeState := fixture_W0_initial

def fixture_W48_result : CodeState := {
  Q := [1, 2, 3],
  rows := [
    { id := 0, sector := Sector.X, support := [1] },
    { id := 1, sector := Sector.X, support := [2, 3] },
    { id := 10000, sector := Sector.Z, support := [2, 3] }
  ],
  used := [0, 1, 10000]
}

def fixture_W49_initial : CodeState := fixture_W0_initial

-- W50: E-LOCAL-HADAMARD positive (split subset).
def fixture_W50_initial : CodeState := {
  Q := [0, 1, 2, 3, 4, 5],
  rows := [
    { id := 10000, sector := Sector.Z, support := [0, 1, 3, 4] },
    { id := 10001, sector := Sector.Z, support := [1, 2] },
    { id := 10002, sector := Sector.Z, support := [3, 4] },
    { id := 10003, sector := Sector.Z, support := [4, 5] }
  ],
  used := [10000, 10001, 10002, 10003]
}

def fixture_W50_result : CodeState := {
  Q := [0, 1, 2, 3, 4, 5],
  rows := [
    { id := 10000, sector := Sector.X, support := [0, 1] },
    { id := 10001, sector := Sector.X, support := [1, 2] },
    { id := 10002, sector := Sector.Z, support := [3, 4] },
    { id := 10003, sector := Sector.Z, support := [4, 5] }
  ],
  used := [10000, 10001, 10002, 10003]
}
end CodeCalculus
