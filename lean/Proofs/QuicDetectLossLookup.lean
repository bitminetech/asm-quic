import Proofs.QuicDetectLossScanState
import Expected.QuicRecordAtContract

namespace Quic.DetectLoss.Registered
open Quic.Baseline (Address)
open Quic.HeapAlloc (Bytes)
open Quic.RangesAdd (readWord)

variable {p : Buffers} {mem m : Bytes} {i : Nat} {item : Expected.Slot}

def lookupInput (m : Bytes) (c i : Nat) : RecordAt.Registered.Input :=
  ⟨readWord m (c+2192),readWord m (c+2200),readWord m (c+2208),BitVec.ofNat 64 i⟩

structure Lookup (w : RecordAt.Registered.Input) (item : Expected.Slot) : Prop where
  layout : RecordAt.RingLayout w.ringBase w.head w.capacity w.index
  position : RecordAt.Registered.Position w
  word : w.word = BitVec.ofNat 64 item.offset

theorem Stable.lookup {a : Input mem p} (h : Stable a i m) (valid : a.x.space ≤ 2)
    (atSlot : a.x.occupied[i]? = some item) : Lookup (lookupInput m a.c i) item := by
  have ring := a.occupied valid atSlot
  have pos := (ring.slots atSlot).1
  have lt := (List.getElem?_eq_some_iff.mp atSlot).1
  have idx := a.indexFits valid (Nat.le_of_lt lt)
  have base := ring.base
  have cap := ring.capacity
  have hd := ring.head
  have count := ring.count
  have fit : p.extent < 2^64 := a.size ▸ (readWord (stateBytes mem p) 0).isLt
  obtain ⟨al,room⟩ := ring.fits
  unfold lookupInput
  rw [h.field valid _ (by omega),h.field valid _ (by omega),h.field valid _ (by omega)]
  constructor
  · constructor <;> dsimp only <;> simp only [base,cap,hd,idx]
    · exact ring.bound
    · exact ring.first
    · omega
    · exact al
    · rw [Nat.mul_comm];omega
  · exact .scan a.x.occupied.length (by dsimp only;rw [idx];exact lt)
      (by dsimp only;rw [cap];exact count)
  · change BitVec.ofNat 64 ((readWord (stateBytes mem p) (a.c+2192)).toNat +
      ((readWord (stateBytes mem p) (a.c+2208)).toNat + (BitVec.ofNat 64 i).toNat) %
        (readWord (stateBytes mem p) (a.c+2200)).toNat * 128) = _
    rw [base,hd,idx,cap,pos,Ring.slot,Nat.mul_comm 128]

end Quic.DetectLoss.Registered
