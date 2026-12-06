import Lake
open Lake DSL

/-!
The manual is a **sibling** Lake package: it requires the `lean-io-uring` development by local
path (`".."`), while the development requires nothing of `doc/`. `lake build` at the repository
root is therefore untouched by Verso or its dependencies.
-/

require verso from git "https://github.com/ma2bd/verso"
  @ "mb/keyboard-page-navigation"
require «lean-io-uring» from ".."

package doc where
  leanOptions := #[
    ⟨`pp.rawOnError, true⟩,
    ⟨`weak.verso.docstring.allowMissing, true⟩,
    ⟨`weak.verso.docstring.showPropDefs, true⟩,
    ⟨`weak.verso.docstring.showTypeDefs, true⟩
  ]

lean_lib Doc where
  roots := #[`Doc]

@[default_target]
lean_exe doc where
  root := `Main
  supportInterpreter := true
