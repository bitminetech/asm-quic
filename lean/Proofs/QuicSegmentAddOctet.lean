import Proofs.QuicSegmentAddFields

namespace Quic.SegmentAdd.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

def putOctet (m : Bytes) (ptr : Address) (x : UInt8) : Bytes :=
  (Write.mk ptr.toNat 1 x.toNat).apply m

theorem putOctet.eq (m : Bytes) (ptr : Address) (x : UInt8) :
    putOctet m ptr x ptr.toNat = x := by
  simp [putOctet,Write.apply,EthLib.Base.ByteOrder.toLE,Vector.getD]

theorem putOctet.ne (m : Bytes) (ptr : Address) (x : UInt8) {i : Nat} (h : i ≠ ptr.toNat) :
    putOctet m ptr x i = m i := by
  unfold putOctet Write.apply;dsimp only;rw [if_neg (by omega)]

end Quic.SegmentAdd.Registered
