-- This module serves as the root of the `LeanTrial` library.
-- Import modules here that should be built as part of the library.
import LeanTrial.Basic

example (n : Nat) : 0 + n = n :=
  Nat.zero_add n
