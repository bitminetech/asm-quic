import Reference.QuicStreamResetAcked

open Quic.StreamResetAcked

-- Expected words follow the S_FLAGS and SF_FIN_ACKED requirements.
def cases : List (BitVec 64 × BitVec 64) :=
  [(0, 64), (1, 65), (32, 96), (64, 64), (128, 192),
   (0x8000000000000001, 0x8000000000000041),
   (0xffffffffffffffbf, 0xffffffffffffffff),
   (0xffffffffffffffff, 0xffffffffffffffff)]

example : status = 0 ∧ cases.all (fun (before, after) => mark before == after) = true := by
  decide +kernel

example (flags : BitVec 64) : (mark flags).getLsbD 6 = true := by
  change (flags ||| 64).getLsbD 6 = true
  rw [BitVec.getLsbD_or, show (64 : BitVec 64).getLsbD 6 = true by decide +kernel]
  exact Bool.or_true _

example (flags : BitVec 64) : (mark flags &&& 0xffffffffffffffbf) =
    (flags &&& 0xffffffffffffffbf) := by
  change (flags ||| 64) &&& 0xffffffffffffffbf = flags &&& 0xffffffffffffffbf
  rw [BitVec.and_or_distrib_right,
    show (64 : BitVec 64) &&& 0xffffffffffffffbf = 0 by decide +kernel]
  exact BitVec.or_zero
