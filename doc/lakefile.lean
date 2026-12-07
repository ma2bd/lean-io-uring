import Lake
open Lake DSL

/-!
The manual is a **sibling** Lake package: it requires the `lean-io-uring` development by local
path (`".."`), while the development requires nothing of `doc/`. `lake build` at the repository
root is therefore untouched by Verso or its dependencies.
-/

-- Verso comes from the `ma2bd/verso` fork at `mb/keyboard-page-navigation-v4.36.0`:
-- upstream's `v4.36.0` tag plus arrow-key page navigation and
-- `verso.docstring.showPropDefs`/`showTypeDefs` (displaying the defining body of `Prop`-
-- and `Type`-valued definitions in `{docstring}`).
require verso from git "https://github.com/ma2bd/verso"
  @ "mb/keyboard-page-navigation-v4.36.0"
require «lean-io-uring» from ".."

package doc where
  reservoir := false
  leanOptions := #[
    ⟨`pp.rawOnError, true⟩,
    ⟨`weak.warningAsError, true⟩,
    ⟨`weak.verso.docstring.allowMissing, false⟩,
    ⟨`weak.verso.docstring.showPropDefs, true⟩,
    ⟨`weak.verso.docstring.showTypeDefs, true⟩
  ]

lean_lib Doc where
  roots := #[`Doc]

@[default_target]
lean_exe doc where
  root := `Main
  supportInterpreter := true
