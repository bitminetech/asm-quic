import Proofs.QuicOnLossTimerDetectorStable
import Proofs.QuicOnLossTimerPeriodGeometry
import Proofs.QuicOnLossTimerCursor

namespace Quic.OnLossTimer.Registered
open Quic.HeapAlloc (Bytes readLE)
open Quic.Baseline (Address)
open Quic.SetLossTimer (Space)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.DetectLoss.Registered (Input Ring Storage stateBytes requestBytes Effect)
open Quic.RangesAdd (readWord)

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

variable {p : Profile} {b : Buffers} {q : Space} {initial mem m : Bytes}
variable {x : DetectLoss.Expected.Input} {r : Ring}

structure DetectArgs (p : Profile) (b : Buffers) (q : Space) (initial mem : Bytes) : Prop where
  view : View b mem initial
  offset : wordAt mem (b.work p) = BitVec.ofNat 64 b.conn
  index : wordAt mem (b.work p + 8) = q.id

theorem DetectArgs.conn (g : Geometry p b) (h : DetectArgs p b q initial mem) :
    DetectLoss.Registered.connectionOffset (requestBytes mem (detector p b)) = b.conn := by
  change (readWord (Quic.OnLossTimer.Registered.view mem (b.work p)) 0).toNat = _
  rw [StreamAdvance.wordLE,read_view,Nat.add_zero]
  have small : b.conn < 2^64 := by
    have top : b.state.toNat+b.extent ≤ 2^64 := g.state
    have := g.slot
    omega
  rw [show BitVec.ofNat 64 (readLE mem (b.work p).toNat 8) = _ from h.offset,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]

theorem DetectArgs.space (g : Geometry p b) (h : DetectArgs p b q initial mem) :
    (readWord (requestBytes mem (detector p b)) 8).toNat = q.id.toNat := by
  change (readWord (Quic.OnLossTimer.Registered.view mem (b.work p)) 8).toNat = _
  rw [StreamAdvance.wordLE,read_view,show (b.work p).toNat + 8 = (b.work p + 8).toNat by
    rw [g.work_nat,g.next_nat,Nat.add_assoc]]
  exact congrArg BitVec.toNat h.index

def portable (g : Geometry p b) (h : DetectArgs p b q initial mem)
    (data : LossInput p b q x r initial) : DetectorData p b q x r (nodeData b mem) :=
  data _ (h.view.region g.state (.inr rfl))

def detectorInput (g : Geometry p b) (h : DetectArgs p b q initial mem)
    (data : LossInput p b q x r initial) : Input mem (detector p b) :=
  let d := portable g h data
  { x := x, ring := r, c := b.conn, conn := h.conn g, space := (h.space g).trans d.space.symm
    header := d.header, size := d.size, full := ⟨g.connAlign,g.slot⟩, table := d.table,
    index := d.index, afterHeader := g.afterHeader, live := d.live,
    data := fun _ => d.data, handler := fun _ prev pos lost => d.handler prev pos lost }

theorem detectorStorage (g : Geometry p b) (h : DetectArgs p b q initial mem)
    (data : LossInput p b q x r initial) : Storage (detectorInput g h data) :=
  (portable g h data).heap

theorem detectorValid (d : DetectorData p b q x r m) : x.space ≤ 2 := by
  rw [d.space]
  cases q <;> decide

theorem detectorShape (g : Geometry p b) (h : DetectArgs p b q initial mem)
    (data : LossInput p b q x r initial)
    (effect : Effect b.extent b.conn x (nodeData b mem) m) :
    RingShape b r x.occupied.length m := by
  let d := portable g h data
  have kept (i : Nat) (lo : 2192 ≤ i) (hi : i ≤ 2216) :
      readWord m (b.conn+i) = readWord (nodeData b mem) (b.conn+i) :=
    Effect.ringWord (a := detectorInput g h data) effect (detectorValid d) _
      (Nat.add_le_add_left lo b.conn) (by change b.conn+i+8 ≤ b.conn+2224;omega)
  exact ⟨(congrArg BitVec.toNat (kept 2192 (by decide) (by decide))).trans d.ring.base,
    (congrArg BitVec.toNat (kept 2200 (by decide) (by decide))).trans d.ring.capacity,
    (congrArg BitVec.toNat (kept 2208 (by decide) (by decide))).trans d.ring.head,
    (congrArg BitVec.toNat (kept 2216 (by decide) (by decide))).trans d.ring.countWord,
    d.ring.limit,d.ring.first,d.ring.fits,d.ring.later,d.ring.bound⟩

end Quic.OnLossTimer.Registered
