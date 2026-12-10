import Lake
open Lake DSL

package meshcheck where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib MeshCheck

lean_exe meshcheck where
  root := `MeshCheck.Main

lean_exe binary64dump where
  root := `Tools.Binary64Dump

lean_exe profile where
  root := `Tools.Profile
