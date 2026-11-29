# hyperbolic-schlafli-lean

Formalization in Lean 4 of the differential Schlafli formula for compact convex hyperbolic polyhedra in $\mathbb{H}^3$ via I. Kh. Sabitov's analytic volume representation, together with the Gram matrix correspondence and Sforza's volume formula.

Built on top of [`singular-stokes-lean`](https://github.com/daryahosroeva/singular-stokes-lean).

## Scope & Verification Status

The formalization spans **33 Lean modules** (**478 public/protected declarations**, **179 private declarations**) with **0 `sorry`** and **0 custom axioms**, and is linked to the Lean blueprint (`blueprint/src/content.tex`) via **298 verified `\lean{...}` references**[cite: 2, 10]:

- **Models, Hyperplanes & Isometries (`HyperbolicSchlafli/Model/`):** Poincaré upper half-space $\mathbb{R}^3_+$, Sabitov's exact 2-form $\omega = z^{-2}\,dx \wedge dy$, hyperboloid model $\mathcal{H}^3$, Klein ball model $\mathbb{K}^3$, oriented hyperbolic planes, dihedral angles, and $\operatorname{Isom}^+(\mathbb{H}^3)$ invariance[cite: 2, 10].
- **Tetrahedron Schläfli Formula (`HyperbolicSchlafli/Tetrahedron/`):** open space $\mathcal{U} \subset (\mathbb{R}^3_+)^4$ of non-degenerate compact tetrahedra, reduction to standard position, singular 2-cube and 3-cube parametrizations, $\partial V / \partial q$ contour contributions (vertical faces and hemisphere intersection), 12-vector geodesic tangent basis, and the differential Schläfli formula on $\mathcal{U}$[cite: 2, 10].
- **Convex Polyhedra (`HyperbolicSchlafli/Polyhedron/`):** Klein-model convexity, vertex-preserving cone triangulation, volume additivity and internal face cancellation, angle sums around edges ($2\pi$, $\pi$, $\theta_e$), internal edge cancellation, and the Schläfli formula for smooth combinatorially-constant families (including edge subdivisions and non-convex fixed-type triangulated families)[cite: 2, 10].
- **Gram Matrix, Jacobi Identity, Sforza & Regular Tetrahedron (`HyperbolicSchlafli/GramSforza/`):** Gram matrix and cofactors, determinant sign and edge-length formulas, Jacobi's complementary minor identity, coordinate-to-Gram dictionary, Sforza's integral volume formula for curvature $K < 0$, and the regular hyperbolic tetrahedron ($1/3 < \cos A < 1/2$)[cite: 2, 10].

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
