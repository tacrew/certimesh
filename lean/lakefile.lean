-- SPDX-License-Identifier: GPL-3.0-or-later
import Lake
open Lake DSL

package certimesh where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @ "v4.36.0"

@[default_target]
lean_lib Certimesh

lean_exe certimesh where
  root := `Certimesh.Main

lean_exe binary64dump where
  root := `Tools.Binary64Dump

lean_exe profile where
  root := `Tools.Profile
