import Proofs.QuicStreamTellShift

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.StreamTell.Registered
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem subvalid written wordAt wordPreserved)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxHeartbeats 2000000

def shortened (b : Buffers) (m : Bytes) (x : Segment) (n : Nat) :=
  written m (blockPtr b x+16) (BitVec.ofNat 64 (x.data.length-n))

def trimmed (b : Buffers) (m : Bytes) (x : Segment) (n : Nat) :=
  written (shortened b m x n) (blockPtr b x+8) (BitVec.ofNat 64 x.offset+BitVec.ofNat 64 n)

def retained (b : Buffers) (m : Bytes) (x : Segment) (n : Nat) :=
  copiedBytes (compact b x n) (x.data.length-n) (trimmed b m x n)

variable {p : Profile} {b : Buffers} {m t initial : Bytes} {x : Segment} {n start : Nat}
    {q : Request} {s : State} {slots : List (Nat × Address)}

theorem shrink {k : Nat} (fit : n ≤ k) :
    BitVec.ofNat 64 k - BitVec.ofNat 64 n = BitVec.ofNat 64 (k-n) := by
  have eq : BitVec.ofNat 64 (k-n) + BitVec.ofNat 64 n = BitVec.ofNat 64 k := by
    rw [← BitVec.ofNat_add,Nat.sub_add_cancel fit]
  exact (congrArg (fun v => v - BitVec.ofNat 64 n) eq.symm).trans (BitVec.add_sub_cancel _ _)

theorem Installed.afterShorten (bank : Installed p b (shortened b m x n) t slots)
    (g : Geometry p b) (span : BlockSpan b x)
    (offset : wordAt m (blockPtr b x+8) = BitVec.ofNat 64 x.offset) :
    wordAt t (blockPtr b x+8) = BitVec.ofNat 64 x.offset := by
  erw [sameWord g.state (span.field g (d := 8) (by decide)) (bank.state g),shortened,wordPreserved]
  · exact offset
  · right
    exact Nat.le_of_eq (by
      have a : (blockPtr b x+8).toNat = (blockPtr b x).toNat+8 := span.fieldNat g (d := 8) (by decide)
      have c : (blockPtr b x+16).toNat = (blockPtr b x).toNat+16 := span.fieldNat g (d := 16) (by decide)
      erw [a,c])

theorem PublishedList.retain (lst : PublishedList b initial m start q s)
    (g : Geometry p b) (span : BlockSpan b x) (lt : n < x.data.length) :
    PublishedList b initial (retained b m x n) start q s := by
  have one := lst.store (s' := s) g (span.field g (d := 16) (by decide))
    (BitVec.ofNat 64 (x.data.length-n)) rfl rfl
  have two := one.store (s' := s) g (span.field g (d := 8) (by decide))
    (BitVec.ofNat 64 x.offset + BitVec.ofNat 64 n) rfl rfl
  apply two.advance g _ rfl rfl
  intro v miss
  exact if_neg (fun hit => miss (submem (span.compact g lt).dst hit))

end Quic.StreamTell.Registered
