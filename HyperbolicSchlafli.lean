/-
Copyright (c) 2026 Daria. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Daria
-/
import HyperbolicSchlafli.Model.UpperHalfSpace
import HyperbolicSchlafli.Model.HyperboloidModel
import HyperbolicSchlafli.Model.KleinModel
import HyperbolicSchlafli.Model.Hyperplanes
import HyperbolicSchlafli.Model.Isometries
import HyperbolicSchlafli.Tetrahedron.Space
import HyperbolicSchlafli.Tetrahedron.StandardPosition
import HyperbolicSchlafli.Tetrahedron.HemisphereParams
import HyperbolicSchlafli.Tetrahedron.CubeParam
import HyperbolicSchlafli.Tetrahedron.VolumeDerivSplit
import HyperbolicSchlafli.Tetrahedron.EdgeVertical
import HyperbolicSchlafli.Tetrahedron.EdgeIntersection
import HyperbolicSchlafli.Tetrahedron.PartialQ
import HyperbolicSchlafli.Tetrahedron.Schlafli
import HyperbolicSchlafli.Polyhedron.AbstractComplex
import HyperbolicSchlafli.Polyhedron.EdgeCancellation
import HyperbolicSchlafli.Polyhedron.ConvexPolyhedron
import HyperbolicSchlafli.Polyhedron.ConeTriangulation
import HyperbolicSchlafli.Polyhedron.SchlafliPolyhedron
import HyperbolicSchlafli.GramSforza.GramMatrix
import HyperbolicSchlafli.GramSforza.JacobiIdentity
import HyperbolicSchlafli.GramSforza.GramHyperboloid
import HyperbolicSchlafli.GramSforza.SabitovToGram
import HyperbolicSchlafli.GramSforza.Sforza
import HyperbolicSchlafli.GramSforza.RegularTetrahedron

/-!
# HyperbolicSchlafli

Root module re-exporting all chapters of the formalization.
-/
