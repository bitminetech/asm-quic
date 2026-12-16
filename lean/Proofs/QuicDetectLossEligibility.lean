import Proofs.QuicDetectLossReadSlot

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem : Bytes} {item : Expected.Slot} {i : Nat} {pkt : Packet} {ack : Nat}

def packetNumberW (a : Input mem p) (item : Expected.Slot) :=
  readWord (stateBytes mem p) item.offset
def packetTimeW (a : Input mem p) (item : Expected.Slot) :=
  readWord (stateBytes mem p) (item.offset+8)
def spaceBits (info : Address) := info >>> 16 &&& 255

theorem Input.packetValues (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (live : item.live = some pkt) :
    (spaceBits (infoW a item)).toNat = pkt.space ∧ (packetNumberW a item).toNat = pkt.number ∧
    (packetTimeW a item).toNat = pkt.timeSent := by
  have data := ((a.occupied valid atSlot).slots atSlot).2
  unfold slotData at data
  rw [live] at data
  obtain ⟨_,number,sent,space,_⟩ := data
  refine ⟨?_,number.symm,sent.symm⟩
  rw [space,spaceBits,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  change ((infoW a item).toNat / 2^16) &&& (2^8 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod];rfl

theorem Input.ackValue (a : Input mem p) (valid : a.x.space ≤ 2)
    (someAck : a.x.largestAcked = some ack) :
    (ackNumber (stateBytes mem p) a.c a.x).toNat = ack := by
  have eq : optional (ackNumber (stateBytes mem p) a.c a.x) = some ack :=
    (a.data valid).largest.trans someAck
  generalize ackNumber (stateBytes mem p) a.c a.x = w at eq ⊢
  unfold optional at eq
  split at eq
  · cases eq
  · exact Option.some.inj eq

theorem ignored_result (x : Expected.Input) (atSlot : x.occupied[i]? = some item)
    (live : item.live = some pkt) (someAck : x.largestAcked = some ack)
    (ignored : pkt.space ≠ x.space ∨ ack < pkt.number) :
    retireSlot x item = false ∧ deadline x (i+1) = deadline x i := by
  have skip : eligible x.space ack pkt = false := by
    rcases ignored with other|newer
    · simp [eligible,other]
    · simp [eligible,Nat.not_le_of_lt newer]
  simp [retireSlot,live,clearSlot,someAck,skip,deadline,prefixResult_succ x i item atSlot,appendSlotResult]

end Quic.DetectLoss.Registered
