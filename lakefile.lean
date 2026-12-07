import Lake
open System Lake DSL

package «lean-io-uring» where
  version := v!"0.1.0"
  license := "MIT OR Apache-2.0"
  leanOptions := #[
    ⟨`weak.warningAsError, true⟩
  ]

lean_lib «Uring» where
  -- Precompile modules only if needed; default native compilation links extern_lib

target uring_shim.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "uring_shim.o"
  let srcJob ← inputTextFile <| pkg.dir / "c" / "uring_shim.c"
  let weakArgs := #["-I", (← getLeanIncludeDir).toString]
  let args := #["-O2", "-fPIC", "-Wall", "-Wextra", "-std=c11", "-D_GNU_SOURCE"]
  buildO oFile srcJob weakArgs args "cc" getLeanTrace

extern_lib liburing_shim pkg := do
  let ffiO ← uring_shim.o.fetch
  let name := nameToStaticLib "uring_shim"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

@[default_target]
lean_exe uring_m0_test where
  root := `Main

lean_exe urcp where
  srcDir := "examples"
  root := `Urcp

lean_exe http_echo where
  srcDir := "examples"
  root := `HttpEcho
