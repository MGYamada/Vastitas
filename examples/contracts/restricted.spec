fn sort(xs: List<Int>) -> List<Int>
  requires { nonempty(xs) }
  ensures { sorted(result) };
