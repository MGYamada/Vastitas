import shutil
import tempfile
from pathlib import Path
import unittest

import check_llvm_connection as connection

FUNCTIONS = """#[unsafe(no_mangle)]
static vllvm_sys_LLVMContextCreate: unsafe extern "C" fn() -> LLVMContextRef = LLVMContextCreate;
#[unsafe(no_mangle)]
static vllvm_sys_LLVMVerifyModule: unsafe extern "C" fn(LLVMModuleRef, LLVMVerifierFailureAction, *mut *mut c_char) -> LLVMBool = LLVMVerifyModule;
"""
SOURCE = connection.HEADER + "const _: () = assert!(LLVMRelocMode::LLVMRelocPIC as u32 == 2);\n" + FUNCTIONS


class ConnectionTests(unittest.TestCase):
    def test_a_connection_that_only_names_functions_is_accepted(self):
        self.assertEqual(connection.functions(SOURCE), ["LLVMContextCreate", "LLVMVerifyModule"])

    def test_wrapping_keeps_types_and_exact_function_targets(self):
        wrapped = SOURCE.replace("LLVMModuleRef, LLVMVerifierFailureAction, *mut *mut c_char",
                                 "\n    LLVMModuleRef,\n    LLVMVerifierFailureAction,\n    *mut *mut c_char,\n")
        wrapped = wrapped.replace(" = LLVMContextCreate;", " =\n    LLVMContextCreate;")
        wrapped = wrapped.replace("LLVMContextCreate: unsafe", "LLVMContextCreate:\n    unsafe")
        self.assertEqual(connection.functions(wrapped), connection.functions(SOURCE))
        for old, new in [("    LLVMModuleRef,", "    LLVMModuleRef;"),
                         ("    LLVMModuleRef,", "    /* hidden */ LLVMModuleRef,"),
                         ("    LLVMContextCreate;", "    LLVMDisposeModule;")]:
            with self.subTest(new=new), self.assertRaises(ValueError):
                connection.functions(wrapped.replace(old, new))

    def test_every_other_text_is_rejected(self):
        for name, old, new in [
            ("other function", "= LLVMContextCreate;", "= LLVMGetGlobalContext;"),
            ("own function", "= LLVMContextCreate;", "= create;"),
            ("closure", "= LLVMContextCreate;", "= || LLVMContextCreate();"),
            ("block", "= LLVMContextCreate;", "= { LLVMContextCreate };"),
            ("other type", "fn(LLVMModuleRef,", "fn(Module,"),
            ("mutable", "static vllvm_sys_LLVMContextCreate", "static mut vllvm_sys_LLVMContextCreate"),
            ("import", "use std::ffi", "use std::fs;\nuse std::ffi"),
            ("pass builder", "transforms::pass_builder::*,", "transforms::*,"),
            ("function", FUNCTIONS, FUNCTIONS + "fn helper() {}\n"),
            ("comment", FUNCTIONS, FUNCTIONS + "// more\n"),
            ("assertion", "as u32 == 2)", "as u32 == value())"),
            ("repeated function", FUNCTIONS, FUNCTIONS + FUNCTIONS),
            ("no function", FUNCTIONS, ""),
        ]:
            with self.subTest(name):
                self.assertIn(old, SOURCE)
                with self.assertRaises(ValueError):
                    connection.functions(SOURCE.replace(old, new))

    def test_the_package_has_one_pinned_dependency_and_no_rust(self):
        tracked = connection.ROOT / "llvm/connection"
        connection.check_package(tracked)
        for name, change in [
            ("source", lambda d: (d / "lib.rs").write_text("")),
            ("build script", lambda d: self.edit(d, 'publish = false', 'publish = false\nbuild = "build.rs"')),
            ("another root file", lambda d: self.edit(d, 'path = "lib.rs"', 'path = "../other.rs"')),
            ("another kind", lambda d: self.edit(d, '["staticlib"]', '["staticlib", "cdylib"]')),
            ("range", lambda d: self.edit(d, '"=231.0.1"', '"231.0.1"')),
            ("dependency", lambda d: self.edit(d, "[dependencies]", '[dependencies]\nlibc = "0.2"')),
            ("linking", lambda d: self.edit(d, '"no-llvm-linking"]', '"force-dynamic"]')),
            ("unlocked dependency", lambda d: self.edit(d, ' "regex-lite",\n', ' "regex-lite",\n "other",\n', "Cargo.lock")),
            ("unused locked package", lambda d: self.edit(d, ' "regex-lite",\n', "", "Cargo.lock")),
            ("other registry", lambda d: self.edit(d, 'version = "231.0.1"\nsource = "registry+https://github.com/',
                                                   'version = "231.0.1"\nsource = "git+https://github.com/', "Cargo.lock")),
            ("no checksum", lambda d: self.edit(d, 'checksum = "21cdb31b', 'checked = "21cdb31b', "Cargo.lock")),
            ("build dependency", lambda d: self.edit(d, "[workspace]", '[build-dependencies]\ncc = "1"\n\n[workspace]')),
        ]:
            with self.subTest(name), tempfile.TemporaryDirectory() as temporary:
                copy = Path(temporary) / "connection"
                shutil.copytree(tracked, copy)
                change(copy)
                with self.assertRaises(ValueError):
                    connection.check_package(copy)

    def edit(self, directory, old, new, name="Cargo.toml"):
        path = directory / name
        text = path.read_text()
        self.assertIn(old, text)
        path.write_text(text.replace(old, new))


if __name__ == "__main__":
    unittest.main()
