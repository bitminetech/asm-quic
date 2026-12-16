import Proofs.QuicDetectLossLookupAreas

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem : Bytes} {i : Nat} {item : Expected.Slot}

def slotPtr (p : Buffers) (item : Expected.Slot) := p.state + BitVec.ofNat 64 item.offset

theorem Input.slotField (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (j : Nat) (fit : j+8 ≤ 128) (al : j%8 = 0) :
    Field p (slotPtr p item + BitVec.ofNat 64 j) (item.offset+j) := by
  have ring := a.occupied valid atSlot
  have pos := (ring.slots atSlot).1
  have ⟨align,bound⟩ := (ring.slot_inside i).1
  refine ⟨?_,by omega,by omega⟩
  rw [slotPtr,BitVec.ofNat_add,BitVec.add_assoc]

theorem cursor_add (i : Nat) :
    BitVec.ofNat 64 i + 1 = BitVec.ofNat 64 (i+1) := by rw [BitVec.ofNat_add];rfl

end Quic.DetectLoss.Registered
