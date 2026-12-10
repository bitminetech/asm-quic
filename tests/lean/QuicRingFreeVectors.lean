import Reference.QuicRingFree

open Quic.RingFree

example : available 0 0 = 0 := by decide
example : available 0 1 = 1 := by decide
example : available 1 1 = 0 := by decide
example : available 2 1 = 0 := by decide
example : available 0x7fffffffffffffff 0x8000000000000000 = 1 := by decide
example : available 0xffffffffffffffff 0xffffffffffffffff = 0 := by decide
example : available 0xfffffffffffffffe 0xffffffffffffffff = 1 := by decide
