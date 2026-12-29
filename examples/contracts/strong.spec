fn sort(xs: List<Int>) -> List<Int>
  requires { true }
  ensures { sorted(result) && permutation(xs, result) };
