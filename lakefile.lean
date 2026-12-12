import Lake
open System Lake DSL

package «io-uring» where
  version := v!"0.2.0"
  description := "A verified post-POSIX Linux io_uring asynchronous I/O subsystem for Lean 4"
  keywords := #["io_uring", "async", "io", "linux", "systems", "verification", "concurrency"]
  homepage := "https://ma2bd.github.io/lean-io-uring/"
  license := "MIT OR Apache-2.0"
  licenseFiles := #["LICENSE-MIT", "LICENSE-APACHE"]
  readmeFile := "README.md"
  reservoir := true
  testDriver := "uring_m0_test"
  leanOptions := #[
    ⟨`weak.warningAsError, true⟩
  ]

lean_lib «Uring» where
  -- Runtime library root (strictly excludes `Uring.Spec.*` proof modules)
  roots := #[`Uring]

lean_lib «UringSpec» where
  -- Pure formal specifications & mechanized proofs (zero `@[extern]` / `Uring.FFI` imports)
  roots := #[`UringSpec]
  globs := #[.one `UringSpec, .submodules `Uring.Spec]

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

lean_exe http_echo_libuv where
  srcDir := "examples"
  root := `HttpEchoLibuv
