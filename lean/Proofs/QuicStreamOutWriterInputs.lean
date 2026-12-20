import Proofs.QuicStreamOutDataStart

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.StreamRead (address)

def finWord (fin : Bool) : Address := if fin then 1 else 0

def requestWords (p : Profile) (b : Buffers) (s : State) (job : Transfer) : List (Nat × Address) :=
  [(bodyStart p+56,BitVec.ofNat 64 ((b.q.skip+s.wire.length)%8)),
   (bodyStart p+48,BitVec.ofNat 64 (s.room b.q)),
   (bodyStart p+40,b.gate.spaceFlags.toBitVec),
   (bodyStart p+32,BitVec.ofNat 64 b.connOffset),
   (bodyStart p+24,b.q.slot.toBitVec.setWidth 64),
   (bodyStart p+16,BitVec.ofNat 64 job.count),
   (bodyStart p+8,finWord job.fin),
   (bodyStart p+0,BitVec.ofNat 64 job.offset)]

variable {p : Profile} {b : Buffers} {calls : Calls p} {layout : WriterMap p}
    {s : State} {job : Transfer} {orig m t : Bytes} {prior now : Word}
    {slots : List (Nat × Address)}

theorem Installed.stateRead (h : Installed p b m t slots) (g : Geometry p b)
    (old : Views prior orig) (current : Views now t) (data : DataView p b orig m s)
    {d : Nat} (safe : d+8 ≤ 48 ∨ (56 ≤ d ∧ d+8 ≤ 104) ∨ (112 ≤ d ∧ d+8 ≤ 128)) :
    now (address b.stream d) = prior (address b.stream d) := by
  have span := g.streamRead (i := d) (by omega)
  have valid : (address b.stream d).toNat + 8 ≤ 2^64 := subvalid g.state span
  rw [current _ valid,old _ valid]
  exact (sameWord g.state span (fun _ => h.state g)).trans (data.keep.stream g safe)

theorem Installed.requestRead (h : Installed p b m t (requestWords p b s job ++ slots))
    (g : Geometry p b) (current : Views now t)
    {d : Nat} {v : Address} (mem : (bodyStart p+d,v) ∈ requestWords p b s job) :
    now (localPtr p b 0 + BitVec.ofNat 64 d) = v := by
  have hit := List.mem_append_left slots mem
  have loc : localPtr p b 0 + BitVec.ofNat 64 d = cell p b (bodyStart p+d) := by
    rw [localPtr,cell,Nat.add_zero,BitVec.add_assoc,BitVec.ofNat_add]
  rw [loc,current _ (h.cellValid g hit)]
  exact h.value _ _ hit

theorem Installed.writerInputs (h : Installed p b m t (requestWords p b s job ++ slots))
    (g : Geometry p b) (old : Views prior orig) (current : Views now t)
    (fields : Inputs b prior) (data : DataView p b orig m s) (count : job.count < 2^64)
    (calls : Calls p) (layout : WriterMap p) :
    StreamFrame.Registered.Inputs (writer b calls layout s job) now := by
  have size : now b.arena = prior b.arena := by
    have fit : 8 ≤ b.q.arena := by have := g.position;have := g.streamEnd;omega
    have span : HeapFree.Registered.inside b.state b.arena 8 := includes fit
    have valid : b.arena.toNat+8 ≤ 2^64 := subvalid g.state span
    rw [current _ valid,old _ valid]
    exact (sameWord g.state span (fun _ => h.state g)).trans (data.keep.size g)
  have stream {d : Nat} := h.stateRead g old current data (d := d)
  have gen := stream (d := 0) (by decide)
  simp only [address,BitVec.ofNat_eq_ofNat,BitVec.add_zero] at gen
  have arg {d : Nat} {v : Address} := h.requestRead g current (d := d) (v := v)
  have pkt (d : Nat) (fit : d+8 ≤ 160) :
      now (b.packet+BitVec.ofNat 64 d) = wordAt m (b.packet+BitVec.ofNat 64 d) := by
    have span := Quic.HeapAlloc.Registered.inside_offset g.record fit (by decide)
    have valid : (b.packet+BitVec.ofNat 64 d).toNat+8 ≤ 2^64 := subvalid g.record span
    rw [current _ valid]
    exact sameWord g.record span (fun _ => h.record g)
  have conn (d : Nat) (fit : d+8 ≤ 2240) :
      now (b.connection+BitVec.ofNat 64 d) = wordAt m (b.connection+BitVec.ofNat 64 d) := by
    have span := g.connectionRead fit
    rw [current _ (subvalid g.state span)]
    exact sameWord g.state span (fun _ => h.state g)
  have gate := data.gate g
  have connBound : b.connOffset < 2^64 := by
    have bound : b.arena.toNat+b.q.arena ≤ 2^64 := g.state
    have := g.conn
    have := g.position
    have := g.streamEnd
    omega
  have fin := arg (d := 8) (v := finWord job.fin) (by simp [requestWords])
  have off := arg (d := 0) (v := BitVec.ofNat 64 job.offset) (by simp [requestWords])
  simp only [BitVec.ofNat_eq_ofNat,BitVec.add_zero] at off
  refine ⟨(congrArg BitVec.toNat size).trans fields.size,
    (congrArg (BitVec.setWidth 32) gen).trans fields.generation,
    (stream (d := 32) (by decide)).trans fields.id,
    (congrArg BitVec.toNat (stream (d := 72) (by decide))).trans fields.head,
    (congrArg BitVec.toNat (stream (d := 88) (by decide))).trans fields.base,
    (congrArg BitVec.toNat (stream (d := 96) (by decide))).trans fields.written,
    off,fin,?_,?_,?_,?_,?_,?_,(pkt 40 (by decide)).trans gate.flags,
    (pkt 48 (by decide)).trans gate.used,(conn 2216 (by decide)).trans gate.count,
    (conn 2200 (by decide)).trans gate.capacity,(conn 2224 (by decide)).trans gate.flight,
    (conn 2232 (by decide)).trans gate.window⟩
  · exact (congrArg BitVec.toNat (arg (d := 16) (v := BitVec.ofNat 64 job.count)
      (by simp [requestWords]))).trans (Nat.mod_eq_of_lt count)
  · exact arg (d := 24) (by simp [requestWords,writer,request])
  · exact (congrArg BitVec.toNat (arg (d := 32) (v := BitVec.ofNat 64 b.connOffset)
      (by simp [requestWords]))).trans (Nat.mod_eq_of_lt connBound)
  · exact (arg (d := 40) (v := b.gate.spaceFlags.toBitVec) (by simp [requestWords])).trans
      (congrArg UInt64.toBitVec gate.constant.symm)
  · have small : s.room b.q < 2^64 := by have := b.q.roomBound;unfold State.room;omega
    exact (congrArg BitVec.toNat (arg (d := 48) (v := BitVec.ofNat 64 (s.room b.q))
      (by simp [requestWords]))).trans (Nat.mod_eq_of_lt small)
  · have small : (b.q.skip+s.wire.length)%8 < 2^64 := by omega
    exact (congrArg BitVec.toNat (arg (d := 56) (v := BitVec.ofNat 64 ((b.q.skip+s.wire.length)%8))
      (by simp [requestWords]))).trans (Nat.mod_eq_of_lt small)

end Quic.StreamOut.Registered
