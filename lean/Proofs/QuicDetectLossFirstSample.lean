import Proofs.QuicDetectLossPacketFlags

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem m : Bytes} {item : Expected.Slot} {i : Nat} {pkt : Packet}

def firstW (a : Input mem p) := readWord (stateBytes mem p) (a.c+2288)

theorem Progress.firstSampleWord {a : Input mem p}
    (h : Progress p.extent a.c a.x (stateBytes mem p) i m) (valid : a.x.space ≤ 2) :
    readWord m (a.c+2288) = firstW a :=
  (Progress.stable (a := a) h valid).field valid _ (.inr (.inr ⟨by omega,by omega⟩))

theorem Input.afterFirstSample (a : Input mem p) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) (live : item.live = some pkt) :
    (packetTimeW a item).toNat ≤ (firstW a).toNat ↔
      a.x.firstRTT.any (· < pkt.timeSent) = false := by
  have stamp := (a.packetValues valid atSlot live).2.2
  have first : optional (firstW a) = a.x.firstRTT := (a.data valid).first
  rw [← first,optional]
  split
  · rename_i none
    have fits := (packetTimeW a item).isLt
    unfold timerNone at none
    exact iff_of_true (by omega) rfl
  · rw [stamp];simp

end Quic.DetectLoss.Registered
