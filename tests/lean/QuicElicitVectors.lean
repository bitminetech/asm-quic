import Reference.QuicElicit

open Quic.Elicit

def cases : List (BitVec 64 × BitVec 64) :=
  [(0, 6), (1, 7), (2, 6), (4, 6), (6, 6),
   (0x8000000000000001, 0x8000000000000007),
   (0xfffffffffffffff9, 0xffffffffffffffff),
   (0xffffffffffffffff, 0xffffffffffffffff)]

example : status = 0 ∧ cases.all (fun (before, after) => mark before == after) = true := by
  decide +kernel
