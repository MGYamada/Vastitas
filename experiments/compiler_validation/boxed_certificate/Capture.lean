import VastitasOracle.Capture

/-! The capture worker of the public verification modes, for the reference
verifier. -/
def main : List String → IO Unit := VastitasOracle.Capture.run
