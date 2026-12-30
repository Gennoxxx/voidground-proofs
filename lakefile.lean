import Lake
open Lake DSL

package «vacuum-manifold» where
  version := v!"4.30.0"

@[default_target]
lean_lib VacuumManifold where
  roots := #[`VacuumManifold, `VacuumManifoldCore]
