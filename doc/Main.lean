import VersoManual
import Doc

open Verso.Genre.Manual

private def syntaxCss : String := r#"
:root {
  --verso-code-color: #1f2328;
  --verso-code-keyword-color: #cf222e;
  --verso-code-const-color: #0550ae;
  --verso-code-var-color: #953800;
  --verso-code-hover-bg-color: #ddf4ff;
}
.hl.lean .token.sort {
  color: #8250df;
}
.hl.lean .token.literal,
.hl.lean .token.char {
  color: #0a3069;
}
.hl.lean .token.number {
  color: #0550ae;
}
.hl.lean .token.comment {
  color: #57606a;
  font-style: italic;
}
"#

def config : Config where
  extraCss := ({} : Std.HashSet CSS).insert ⟨syntaxCss⟩

def main := manualMain (%doc Doc) (config := { config with })
