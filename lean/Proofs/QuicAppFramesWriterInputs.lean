import Proofs.QuicAppFramesDataStart

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile Load)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.StreamRead (address)

set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {prior now : Word}
    {header payload : Nat → Prop} {job : Stream} {s : State} {calls : Calls p} {layout : WriterMap p}
    {x : Slot} {xs : List Slot} {slots : List (Nat × Address)}

def writerStart (p : Profile) := bodyStart p + writerOffset p

def requestWords (p : Profile) (b : Buffers) (s : State) (job : Stream) : List (Nat × Address) :=
  [(writerStart p+32,BitVec.ofNat 64 ((b.q.skip+s.wire.length)%8)),
   (writerStart p+24,BitVec.ofNat 64 (s.room b.q)),
   (writerStart p+16,b.gate.spaceFlags.toBitVec),
   (writerStart p+8,BitVec.ofNat 64 b.connOffset),
   (writerStart p+0,BitVec.ofNat 64 (b.streamOffset job.source.slot))]

theorem Installed.requestRead (h : Installed p b m t (requestWords p b s job ++ slots))
    (g : Geometry p b) (current : Views now t)
    {d : Nat} {v : Address} (mem : (writerStart p+d,v) ∈ requestWords p b s job) :
    now (localPtr p b (writerOffset p) + BitVec.ofNat 64 d) = v := by
  have hit := List.mem_append_left slots mem
  have loc : localPtr p b (writerOffset p) + BitVec.ofNat 64 d = cell p b (writerStart p+d) := by
    rw [localPtr,cell,writerStart,BitVec.add_assoc,← BitVec.ofNat_add]
  rw [loc,current _ (h.cellValid g hit)]
  exact h.value _ _ hit

theorem Installed.writerInputs (h : Installed p b m t (requestWords p b s job ++ slots))
    (g : Geometry p b) (current : Views now t) (hx : StreamSlot job ∈ b.slots)
    (data : DataView p b orig m s (StreamSlot job :: xs)) (calls : Calls p) (layout : WriterMap p) :
    StreamOut.Registered.Inputs (writer b calls layout s job) now := by
  have state {v : Address} (span : inside b.state v 8) : now v = wordAt m v := by
    rw [current _ (subvalid g.state span)]
    exact sameWord g.state span (fun _ => h.state g)
  have fields : Assigned (b.stream job.source.slot) now job.source job.flags job.losses :=
    (g.slotWords (x := StreamSlot job) hx (prior := wordAt m) (orig := m) (fun _ _ => rfl) current
      (fun _ hit => h.state g (submem (g.streamRange (x := StreamSlot job) hx) hit))).assigned data.chain.2.1
  have arg {d : Nat} {v : Address} := h.requestRead g current (d := d) (v := v)
  have pkt (d : Nat) (fit : d+8 ≤ 160) :
      now (b.packet+BitVec.ofNat 64 d) = wordAt m (b.packet+BitVec.ofNat 64 d) := by
    have span := inside_offset g.record fit (by decide)
    have valid : (b.packet+BitVec.ofNat 64 d).toNat+8 ≤ 2^64 := subvalid g.record span
    rw [current _ valid]
    exact sameWord g.record span (fun _ => h.record g)
  have conn (d : Nat) (fit : d+8 ≤ 2520) := state (g.connectionRead fit)
  have bound : b.arena.toNat+b.q.arena ≤ 2^64 := g.state
  have table := g.tableEnd
  have fit := g.conn
  have endSlot : b.streamOffset job.source.slot + 352 ≤ b.q.arena := g.streamEnd (x := StreamSlot job) hx
  have gate := data.gate
  have off := arg (d := 0) (v := BitVec.ofNat 64 (b.streamOffset job.source.slot)) (by apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;exact List.mem_cons_self)
  simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at off
  refine ⟨(congrArg BitVec.toNat (state g.startWord)).trans data.size,
    (congrArg BitVec.toNat (state (indexTable g))).trans data.table,
    fields.generation,fields.id,fields.streamFlags,fields.code,fields.head,fields.base,fields.written,
    fields.sent,fields.tx,⟨fields.lost.count,fields.lost.first,fields.lost.stop⟩,fields.rx,
    ?_,?_,?_,?_,?_,(pkt 40 (by decide)).trans gate.flags,(pkt 48 (by decide)).trans gate.used,
    (congrArg BitVec.toNat (conn 2112 (by decide))).trans data.limit,
    (congrArg BitVec.toNat (conn 2120 (by decide))).trans data.charged,
    (conn 2216 (by decide)).trans gate.count,(conn 2200 (by decide)).trans gate.capacity,
    (conn 2224 (by decide)).trans gate.flight,(conn 2232 (by decide)).trans gate.window⟩
  · exact (congrArg BitVec.toNat off).trans (Nat.mod_eq_of_lt
      (by omega : b.streamOffset job.source.slot < 2^64))
  · exact (congrArg BitVec.toNat (arg (d := 8) (v := BitVec.ofNat 64 b.connOffset)
      (by apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;exact List.mem_cons_self))).trans (Nat.mod_eq_of_lt (by omega : b.connOffset < 2^64))
  · exact (arg (d := 16) (v := b.gate.spaceFlags.toBitVec) (by apply List.mem_cons_of_mem;apply List.mem_cons_of_mem;exact List.mem_cons_self)).trans
      (congrArg UInt64.toBitVec gate.constant.symm)
  · have small : s.room b.q < 2^64 := by have := b.q.roomBound;unfold State.room;omega
    exact (congrArg BitVec.toNat (arg (d := 24) (v := BitVec.ofNat 64 (s.room b.q))
      (by apply List.mem_cons_of_mem;exact List.mem_cons_self))).trans (Nat.mod_eq_of_lt small)
  · have small : (b.q.skip+s.wire.length)%8 < 2^64 := by omega
    exact (congrArg BitVec.toNat (arg (d := 32) (v := BitVec.ofNat 64 ((b.q.skip+s.wire.length)%8))
      (by exact List.mem_cons_self))).trans (Nat.mod_eq_of_lt small)

theorem Installed.keep (h : Installed p b m t slots) (data : DataKeep p b orig m) :
    DataKeep p b orig t :=
  fun v hit => (h.outside v hit.2.2.2.2).trans (data v hit)

theorem Installed.packetView (h : Installed p b m t slots) (g : Geometry p b)
    (image : PacketView b m s.packet) : PacketView b t s.packet := by
  intro i hi
  have live : b.record.Contains (address b.packet i) :=
    offset_in g.record (includes (Nat.le_refl 160)) hi
  exact (congrArg UInt8.toBitVec (h.record g live)).trans (image i hi)

end Quic.AppFrames.Registered
