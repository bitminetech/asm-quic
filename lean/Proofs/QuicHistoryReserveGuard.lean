import Expected.QuicHistoryReserveBaseline
import Proofs.QuicHeapAllocRegion
import Proofs.QuicHistoryReserveEdges
import Proofs.QuicHistoryReserveConn

namespace Quic.HistoryReserve.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc.Registered (inside offset_nat inside_offset offset_in)
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {p : Profile} {d : Data p} {r q : Region} {a : Address} {w : Nat}

open Quic.HeapAlloc
attribute [local irreducible] readLE

theorem oversized (d : Data p) (fit : d.key.g.slots < 2^64) :
    (word d.a.readByte 952).toNat < (BitVec.ofNat 64 d.key.g.slots).toNat ↔
      d.a.heap.bytes < d.a.requestSlots := by
  have := heapLimit d
  rw [heapWord,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt fit]
  <;> rfl

theorem slotsEmpty (d : Data p) (fit : d.key.g.slots < 2^64) :
    BitVec.ofNat 64 d.key.g.slots = 0 ↔ d.a.requestSlots = 0 :=
  wordEq fit (by decide : 0 < 2^64)

theorem inputConn (d : Data p) : inside d.b.input d.b.request 8 := by
  have h := inside_offset d.valid.request (d := 0) (w := 8) (by change _ ≤ 16;decide) (by decide)
  change inside d.b.input (Offset d.b.request 0) 8 at h
  simpa [Offset] using h

theorem inputCount (d : Data p) : inside d.b.input (Offset d.b.request 8) 8 :=
  inside_offset d.valid.request (d := 8) (w := 8) (by change _ ≤ 16;decide) (by decide)

theorem inputEven (d : Data p) : (Offset d.b.request 8).toNat % 8 = 0 := by
  have e : (Offset d.b.request 8).toNat = d.b.request.toNat+8 :=
    offset_nat d.valid.request (d := 8) (w := 8) (Nat.le_refl _) (by decide)
  rw [e]
  have := d.valid.aligned.2.1
  omega

end Quic.HistoryReserve.Registered
