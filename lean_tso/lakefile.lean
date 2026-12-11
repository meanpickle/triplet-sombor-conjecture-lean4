import Lake
open Lake DSL

package «lean_tso» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

@[default_target]
lean_lib «TripletSombor» where
  roots := #[`TripletSombor]
