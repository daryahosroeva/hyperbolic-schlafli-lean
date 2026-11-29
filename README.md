# hyperbolic-schlafli-lean

Formalization in Lean 4 of the differential Schlafli formula for compact convex hyperbolic polyhedra in $\mathbb{H}^3$ via I. Kh. Sabitov's analytic volume representation, together with the Gram matrix correspondence and Sforza's volume formula.

Built on top of [`singular-stokes-lean`](https://github.com/daryahosroeva/singular-stokes-lean).

## Build & Check

```bash
lake update
lake exe cache get
lake build
lake env lean scripts/CheckDecls.lean
```

## Blueprint

```bash
leanblueprint web
leanblueprint serve
```
