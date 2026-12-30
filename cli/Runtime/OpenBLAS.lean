import cli.Runtime.Emit

/-! Declarations for the pinned sequential LP64 provider. Only numerical
programs need the archive, the header check or the process-wide snapshot. -/
namespace Vastitas.Runtime.OpenBLAS
open IR

def version := "OpenBLAS 0.3.34"

/-- This translation unit has no definitions. A disagreement with the
generated calls is a compilation error before the executable is installed. -/
def assertions : String :=
  "#include <cblas.h>\n#include <pthread.h>\n#include <float.h>\n" ++
  s!"_Static_assert(__builtin_strcmp(OPENBLAS_VERSION, \" {version} \") == 0, \"GEMM requires {version} headers\");\n" ++
  r#"
_Static_assert(sizeof(blasint) == 4 && (blasint)-1 < 0, "OpenBLAS LP64 integer ABI required");
extern char *openblas_get_config(void);
extern int openblas_get_parallel(void);
#ifdef OPENBLAS_USE64BITINT
#error "OpenBLAS LP64 integer ABI required"
#endif
_Static_assert(OPENBLAS_SEQUENTIAL == 0 && CblasColMajor == 102 && CblasNoTrans == 111 &&
    CblasTrans == 112 && CblasConjTrans == 113 && CblasConjNoTrans == 114 &&
    sizeof(enum CBLAS_ORDER) == 4 && sizeof(enum CBLAS_TRANSPOSE) == 4, "CBLAS enum ABI");
_Static_assert(FLT_RADIX == 2 && FLT_MANT_DIG == 24 && DBL_MANT_DIG == 53 &&
    sizeof(float) == 4 && sizeof(double) == 8, "binary32 and binary64 required");
_Static_assert(sizeof(openblas_complex_float) == 8 && _Alignof(openblas_complex_float) <= 4 &&
    sizeof(openblas_complex_double) == 16 && _Alignof(openblas_complex_double) <= 8, "complex ABI");
#ifdef __APPLE__
_Static_assert(sizeof(pthread_once_t) == 16 && _PTHREAD_ONCE_SIG_init == 0x30B1BCBA, "Darwin once ABI");
#else
_Static_assert(sizeof(pthread_once_t) == 4 && PTHREAD_ONCE_INIT == 0, "Linux once ABI");
#endif
"# ++ String.join ([("s","float"),("d","double"),("c","void"),("z","void")].map fun (name,t) =>
    let coefficient := if t == "void" then "const void *" else t
    s!"extern void cblas_{name}gemm(enum CBLAS_ORDER, enum CBLAS_TRANSPOSE, enum CBLAS_TRANSPOSE, " ++
    s!"blasint, blasint, blasint, {coefficient}, const {t} *, blasint, const {t} *, blasint, " ++
    s!"{coefficient}, {t} *, blasint);\n")

def gemm (t : Ty) (pair : Bool) :=
  let code := if t == .f32 then (if pair then "c" else "s") else (if pair then "z" else "d")
  "cblas_" ++ code ++ "gemm"

def imports : List Sig :=
  [foreignFn "openblas_get_config" [] ro, foreignFn "openblas_get_parallel" [] .i32,
   foreignFn "pthread_once" [rw,ro] .i32, foreignFn "strnlen" [ro,.i64] .i64,
   foreignFn "strncpy" [wo,ro,.i64] wo, foreignFn "strncmp" [ro,ro,.i64] .i32,
   foreignFn "strstr" [ro,ro] ro] ++
  [Ty.f32,.f64].flatMap fun t => [false,true].map fun pair =>
    let coeff := if pair then Ty.ptr .read (2*t.size) else t
    foreignFn (gemm t pair) (List.replicate 6 .i32 ++ [coeff,ro,.i32,ro,.i32,coeff,rw,.i32]) .void

private def snapshot := E.stream .configuration

/-- OpenBLAS rewrites its own global buffer on every query. Publish a copy
once, including on failure. Never change the provider's thread settings. -/
private def initializeProvider := helper "vg_initialize" [] .void do
  let config ← save (.call "openblas_get_config" [])
  whenE config.isNull done
  whenE ((E.call "strnlen" [config,256]).eq 256) done
  discard <| save (.call "strncpy" [snapshot,config,256])
  put (.stream .configured) 1
  let wanted := version ++ " "
  whenE ((E.call "strncmp" [snapshot,.string wanted,n wanted.utf8ByteSize]).ne (n32 0)) done
  whenE (E.call "strstr" [snapshot,.string "USE64BITINT"]).isNull.negated done
  whenE (E.call "strstr" [snapshot,.string " USE_LOCKING "]).isNull done
  whenE ((E.call "openblas_get_parallel" []).eq (n32 0)) (put (.stream .compatible) 1)
  done

private def configuration := fn "vgemm_configuration" [] ro do
  reject (E.backendOnce.ne (n32 0)) (.null ro)
  reject (((E.stream .configured).get 0).eq 0) (.null ro)
  ret snapshot

private def backend := fn "vgemm_backend_check" [] .i32 do
  reject (E.backendOnce.ne (n32 0)) (n32 9)
  ret (.mux (((E.stream .compatible).get 0).eq 1) (n32 0) (n32 9))

def functions := [initializeProvider,configuration,backend]

end Vastitas.Runtime.OpenBLAS
