import Reference.QuicRoom

open Quic.Room

-- Derived from the 24-byte list header, the published count and the step's reserve.
example : available 24 0 0 = 0 := by decide
example : available 24 0 24 = 0 := by decide
example : available 47 0 24 = 0 := by decide
example : available 48 0 24 = 0 := by decide
example : available 49 0 24 = 1 := by decide
example : available 128 80 24 = 0 := by decide
example : available 128 79 24 = 1 := by decide
example : available 128 79 0 = 25 := by decide
example : available 18446744073709551615 0 24 = 18446744073709551567 := by decide
