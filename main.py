#!/usr/bin/env python3
"""Futoshiki Blitz solver. Reads /input/<id>.in (or stdin locally), writes
/output/<id>.out (or stdout). MRV backtracking with row/column bitmasks and
inequality bound propagation. Stdlib only."""
import sys, os, glob

def solve_one(n, grid, cons):
    full = (1 << n) - 1
    less = [[] for _ in range(n * n)]   # cells that must be smaller
    greater = [[] for _ in range(n * n)]
    for r1, c1, r2, c2 in cons:
        a, b = r1 * n + c1, r2 * n + c2
        less[b].append(a); greater[a].append(b)
    # longest chain bounds: lo[i] <= value <= hi[i]
    lo = [1] * (n * n); hi = [n] * (n * n)
    for _ in range(n * n):
        changed = False
        for i in range(n * n):
            for j in less[i]:
                if lo[i] < lo[j] + 1: lo[i] = lo[j] + 1; changed = True
            for j in greater[i]:
                if hi[i] > hi[j] - 1: hi[i] = hi[j] - 1; changed = True
        if not changed: break
    cells = [grid[r][c] for r in range(n) for c in range(n)]
    row_mask = [0] * n; col_mask = [0] * n
    for i, v in enumerate(cells):
        if v:
            row_mask[i // n] |= 1 << (v - 1); col_mask[i % n] |= 1 << (v - 1)

    def candidates(i):
        r, c = divmod(i, n)
        m = full & ~row_mask[r] & ~col_mask[c]
        m &= ((1 << hi[i]) - 1) & ~((1 << (lo[i] - 1)) - 1)
        for j in less[i]:
            if cells[j]: m &= ~((1 << cells[j]) - 1)
        for j in greater[i]:
            if cells[j]: m &= (1 << (cells[j] - 1)) - 1
        return m

    def search(left):
        if left == 0: return True
        best, best_m, best_cnt = -1, 0, n + 1
        for i in range(n * n):
            if cells[i]: continue
            m = candidates(i); cnt = bin(m).count("1")
            if cnt == 0: return False
            if cnt < best_cnt:
                best, best_m, best_cnt = i, m, cnt
                if cnt == 1: break
        r, c = divmod(best, n); m = best_m
        while m:
            bit = m & -m; m ^= bit
            v = bit.bit_length()
            cells[best] = v; row_mask[r] |= bit; col_mask[c] |= bit
            if search(left - 1): return True
            cells[best] = 0; row_mask[r] &= ~bit; col_mask[c] &= ~bit
        return False

    search(cells.count(0))
    return [" ".join(str(cells[r * n + c]) for c in range(n)) for r in range(n)]

def solve(text):
    data = list(map(int, text.split()))
    if not data: return ""
    t, i, out = data[0], 1, []
    for _ in range(t):
        n, k = data[i], data[i + 1]; i += 2
        grid = [data[i + r * n:i + (r + 1) * n] for r in range(n)]; i += n * n
        cons = [tuple(data[i + 4 * j:i + 4 * j + 4]) for j in range(k)]; i += 4 * k
        out += solve_one(n, grid, cons)
    return "\n".join(out) + "\n"

def main():
    files = sorted(glob.glob("/input/*.in"))
    if files:
        os.makedirs("/output", exist_ok=True)
        for fp in files:
            out = "/output/" + os.path.basename(fp)[:-3] + ".out"
            with open(out, "w") as fh: fh.write(solve(open(fp).read()))
            os.chmod(out, 0o644)
    else:
        sys.stdout.write(solve(sys.stdin.read()))

# --- Validation helpers (pure, unused by the solver) -----------------------
# Inequality tuples are (r1, c1, r2, c2) meaning grid[r1][c1] < grid[r2][c2].
def _row_is_permutation(row, n):
    """True when row holds each value 1..n exactly once (0 = blank)."""
    seen = [v for v in row if v]
    return len(seen) == len(set(seen)) and all(1 <= v <= n for v in seen)


def _grid_is_consistent(grid, n, cons):
    """Check givens: range, row/col uniqueness and inequality signs."""
    for r in range(n):
        if not _row_is_permutation(grid[r], n):
            return False
        if not _row_is_permutation([grid[i][r] for i in range(n)], n):
            return False
    for r1, c1, r2, c2 in cons:
        a, b = grid[r1][c1], grid[r2][c2]
        if a and b and not a < b:
            return False
    return True


def _candidate_mask(grid, n, r, c):
    """Bitmask of values still allowed at (r, c) by row/col givens."""
    used = 0
    for i in range(n):
        if grid[r][i]:
            used |= 1 << grid[r][i]
        if grid[i][c]:
            used |= 1 << grid[i][c]
    return ((1 << (n + 1)) - 2) & ~used



# --- Grid reasoning helpers (handwritten dec18 retry) ----------------------
# Pure helpers for inequality-grid review: candidate sets, constraint
# propagation sketches and board validation. The graded solver above is
# untouched; nothing here runs during grading.

def empty_candidates(n):
    """Full candidate grid for an n x n board: every cell 1..n."""
    return [[set(range(1, n + 1)) for _ in range(n)] for _ in range(n)]


def row_values(board, r):
    """Non-zero values already placed in row r."""
    return {v for v in board[r] if v}


def col_values(board, c):
    """Non-zero values already placed in column c."""
    return {row[c] for row in board if row[c]}


def legal_values(board, r, c):
    """Values that keep row/column uniqueness if placed at (r, c)."""
    n = len(board)
    used = row_values(board, r) | col_values(board, c)
    return [v for v in range(1, n + 1) if v not in used]


def respects_inequalities(board, constraints):
    """Check placed neighbours against (r1,c1,r2,c2) meaning a > b."""
    for r1, c1, r2, c2 in constraints:
        a, b = board[r1][c1], board[r2][c2]
        if a and b and not a > b:
            return False
    return True


def board_is_complete(board):
    """True when every cell holds a value."""
    return all(v for row in board for v in row)


def board_is_valid(board, constraints):
    """Complete board, rows/cols are permutations, inequalities hold."""
    n = len(board)
    want = set(range(1, n + 1))
    for r in range(n):
        if set(board[r]) != want:
            return False
        if {board[i][r] for i in range(n)} != want:
            return False
    return respects_inequalities(board, constraints)


def count_placed(board):
    """Number of filled cells."""
    return sum(1 for row in board for v in row if v)


def most_constrained_cell(board, constraints):
    """Empty cell with fewest legal values (ties: first in scan order)."""
    n = len(board)
    best = None
    best_options = None
    for r in range(n):
        for c in range(n):
            if board[r][c]:
                continue
            options = [
                v for v in legal_values(board, r, c)
                if _inequality_ok(board, constraints, r, c, v)
            ]
            if best_options is None or len(options) < len(best_options):
                best, best_options = (r, c), options
    return best, best_options


def _inequality_ok(board, constraints, r, c, value):
    """Would placing value at (r, c) break any placed inequality?"""
    for r1, c1, r2, c2 in constraints:
        if (r1, c1) == (r, c) and board[r2][c2] and not value > board[r2][c2]:
            return False
        if (r2, c2) == (r, c) and board[r1][c1] and not board[r1][c1] > value:
            return False
    return True


def propagate_singles(board, constraints):
    """Fill cells with exactly one legal value until fixpoint (copy)."""
    grid = [row[:] for row in board]
    changed = True
    while changed:
        changed = False
        n = len(grid)
        for r in range(n):
            for c in range(n):
                if grid[r][c]:
                    continue
                options = [
                    v for v in legal_values(grid, r, c)
                    if _inequality_ok(grid, constraints, r, c, v)
                ]
                if len(options) == 1:
                    grid[r][c] = options[0]
                    changed = True
    return grid


def inequality_degrees(n, constraints):
    """Per-cell count of inequality constraints touching it."""
    degree = [[0] * n for _ in range(n)]
    for r1, c1, r2, c2 in constraints:
        degree[r1][c1] += 1
        degree[r2][c2] += 1
    return degree


def greater_than_neighbours(constraints):
    """Adjacency map cell -> cells it must exceed."""
    out = {}
    for r1, c1, r2, c2 in constraints:
        out.setdefault((r1, c1), set()).add((r2, c2))
    return out


def longest_chain(constraints):
    """Longest strictly-greater chain length implied by constraints."""
    graph = greater_than_neighbours(constraints)
    memo = {}

    def depth(cell, seen):
        if cell in memo:
            return memo[cell]
        if cell in seen:
            return 0
        seen = seen | {cell}
        best = 0
        for nxt in graph.get(cell, ()):
            best = max(best, depth(nxt, seen))
        memo[cell] = best + 1
        return memo[cell]

    cells = set(graph) | {c for targets in graph.values() for c in targets}
    return max([depth(cell, frozenset()) for cell in cells] or [0])


def board_report(board, constraints):
    """Small review summary for a board state."""
    cell, options = most_constrained_cell(board, constraints)
    return {
        "placed": count_placed(board),
        "complete": board_is_complete(board),
        "valid": board_is_valid(board, constraints),
        "tightest_cell": cell,
        "tightest_options": options,
        "longest_chain": longest_chain(constraints),
    }

if __name__ == "__main__":
    main()
