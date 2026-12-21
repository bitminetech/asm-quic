import Proofs.QuicConnTellPrefix

namespace Quic.ConnTell.Registered
open Quic.StreamTell (Notice)
open Quic.StreamTell.Registered (byteRun)
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (written wordAt subvalid submem)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

def openedList (b : Buffers) (m : Bytes) (q : Request) (c : Cursor) :=
  let record := actionRecord b c.count
  withKey b (written (posted b m 3 c.count 216) (record+16) q.connection) record q

def closedList (b : Buffers) (m : Bytes) (q : Request) (c : Cursor) (known : Bool) :=
  let record := actionRecord b c.count
  let action := posted b m (if known then 5 else 4) c.count 48
  let base := if known then written action (record+16) q.connection else action
  written (written (written base (record+24) q.tag) (record+32) q.reason) (record+40) q.error

variable {b : Buffers} {p : Profile} {m t : Bytes} {count n d : Nat}
    {q : Request} {c : Cursor} {xs : List UInt8}

theorem sliceRun (g : Geometry p b) (fit : d+8 ≤ 2520) :
    byteRun m (b.connection+BitVec.ofNat 64 d).toNat (slice (localBytes b m) (b.layout.conn+d) n) := by
  intro i h
  have eq : (b.connection+BitVec.ofNat 64 d).toNat = b.connection.toNat+d :=
    offset_nat (subvalid g.state g.connInside) fit (by decide)
  simp only [eq,g.connection_nat,slice,List.getElem_map,List.getElem_range,localBytes,Nat.add_assoc]

theorem loadedSlices (g : Geometry p b) (rq : readRequest b m = q) (r : Address) :
    q.address.length = 32 ∧ byteRun m (socketMove b r).src.toNat q.address ∧ byteRun m (keyMove b r).src.toNat q.key := by
  subst q
  simp only [socketMove,keyMove,readRequest]
  refine ⟨by simp [slice],?_,?_⟩
  · exact sliceRun g (d := 40) (by decide)
  · exact sliceRun g (d := 2392) (by decide)

theorem ListReady.exactOpening (data : ListReady b m c.count 216) (g : Geometry p b)
    (rq : readRequest b m = q) (key : q.key.length ≤ 128) :
    RecordPrefix b m (openedList b m q c) c.count 216 216 (connected q) := by
  let r := actionRecord b c.count
  have area := data.recordRoom g
  obtain ⟨addr,socket,peer⟩ := loadedSlices g rq r
  have h1 := (data.startRecord g 3).word data g (by decide) q.connection
  have h2 := h1.word data g (by decide) q.tag
  have h3 := h2.word data g (by decide) (q.role ^^^ 1)
  have h4 := h3.word data g (by decide) q.socket
  have h5 := h4.copy data g (socketMove b r) (area.socket g) (by decide)
    (data.atField g (d := 48) (by decide)) addr socket
  have h6 := h5.word data g (by decide) (BitVec.ofNat 64 q.key.length)
  have h7 := h6.copy (ys := q.key) data g (keyMove b r) (area.key g key) (by change 88+_ ≤ 216;omega)
    (data.atField g (d := 88) (by decide)) rfl peer
  have total : 88+q.key.length+(128-q.key.length) = 216 := by omega
  have last := h7.pad (128-q.key.length) (show 88+q.key.length+(128-q.key.length) ≤ 216 by omega)
  change RecordPrefix _ _ _ _ _ (88+q.key.length+(128-q.key.length)) _ at last
  rw [total] at last
  exact last

theorem zeroHandle : List.replicate 8 (0 : UInt8) = Notice.le 0 := by decide +kernel

theorem ListReady.exactClosing (data : ListReady b m c.count 48) (g : Geometry p b)
    (q : Request) (known : Bool) :
    RecordPrefix b m (closedList b m q c known) c.count 48 48 (closed q known) := by
  cases known
  · have h1 := (data.startRecord g 4).pad 8 (by decide)
    rw [zeroHandle] at h1
    have h2 := h1.word data g (by decide) q.tag
    have h3 := h2.word data g (by decide) q.reason
    exact h3.word data g (by decide) q.error
  · have h1 := (data.startRecord g 5).word data g (by decide) q.connection
    have h2 := h1.word data g (by decide) q.tag
    have h3 := h2.word data g (by decide) q.reason
    exact h3.word data g (by decide) q.error

theorem RecordPrefix.withFlags (h : RecordPrefix b m t count n n xs) (g : Geometry p b)
    (data : ListReady b m count n) (flags : Address) :
    byteRun (written t (b.connection+72) flags) (actionRecord b count).toNat xs := by
  apply h.bytes.keep
  intro i lo hi
  have cap := data.enough
  have end' := g.list
  change b.actions.toNat+b.capacity ≤ 2^64 at end'
  have pos := data.position g
  have := h.length
  let v := BitVec.ofNat 64 i
  have eq : v.toNat = i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hit : b.list.Contains v := by
    change b.actions.toNat ≤ v.toNat ∧ v.toNat < b.actions.toNat+b.capacity
    omega
  have same := writeStateList (t := t) g (g.connRead (d := 72) (by decide) (by decide)) flags v hit
  rw [eq] at same
  exact same

end Quic.ConnTell.Registered
