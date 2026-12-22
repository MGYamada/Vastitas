"""Drift between the kernel's and the frontend's tables of indexed primitives."""
import unittest

import check_primitive_table as table


def primitive(op, *fields):
    return {"op": op, "fields": [{"name": n, "kind": k} for n, k in fields]}


class PrimitiveTableTests(unittest.TestCase):
    KERNEL = [primitive("dim", ("domain", "object_type")),
              primitive("apply", ("map_family", "path"), ("point_family", "path"))]

    def test_equal_tables_agree_in_any_order_of_the_operations(self):
        self.assertEqual(table.compare(self.KERNEL, self.KERNEL), [])
        self.assertEqual(table.compare(self.KERNEL, self.KERNEL[::-1]), [])

    def test_every_difference_is_named(self):
        dim, apply = self.KERNEL
        cases = [
            ([dim], "the frontend does not read apply(map_family: path, point_family: path)"),
            ([dim, apply, primitive("extra")], "the kernel does not admit extra()"),
            # The order, the names and the kinds of the fields are the wire's.
            ([dim, primitive("apply", ("point_family", "path"), ("map_family", "path"))],
             "the frontend writes apply(point_family: path, map_family: path)"),
            ([primitive("dim", ("object", "object_type")), apply], "the frontend writes dim(object: object_type)"),
            ([primitive("dim", ("domain", "path")), apply], "the frontend writes dim(domain: path)"),
            ([dim, dim, apply], "the frontend has `dim` more than once"),
            ([], "the frontend's table is empty"),
        ]
        for frontend, message in cases:
            with self.subTest(message=message):
                errors = table.compare(self.KERNEL, frontend)
                self.assertEqual(len(errors), 1, errors)
                self.assertIn(message, errors[0])


if __name__ == "__main__":
    unittest.main()
