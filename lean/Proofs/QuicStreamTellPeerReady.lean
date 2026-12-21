import Proofs.QuicStreamTellReleaseReady
import Proofs.QuicStreamTellNotify

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes Heap Block readLE blockBytes headerBytes fixedBytes heapUsedField)
open Quic.HeapFree (allocatedBlock allocatedBlock_spec payloadOffset)
open Quic.StreamFree.Registered (written wordAt)
open Quic.StreamDropRx (readLE_agree view_read heapAfterRelease release_preserves_other_block)

set_option maxHeartbeats 2500000

variable {p : Profile} {b : Buffers} {m t u : Bytes} {q : Request} {s : State}
    {x : Segment} {xs : List Segment} {tx : List Nat} {n off : Nat} {a : Block}
    {h : Heap (localBytes b m) b.extent} {k : Heap (localBytes b t) b.extent}

set_option maxRecDepth 50000

variable {initial : Bytes} {start : Nat} {top : StreamFree.Shape}

def peerLimit (q : Request) (s : State) := min (2^60) (q.maxStreams + (s.peerDone + 1))

def incremented (s : State) := {s with peerDone := s.peerDone + 1}

def bumped (b : Buffers) (m : Bytes) (s : State) :=
  written m (b.connection+2176) (BitVec.ofNat 64 (s.peerDone+1))

def raised (b : Buffers) (m : Bytes) (q : Request) (s : State) :=
  written (written (bumped b m s) (b.connection+2168) (BitVec.ofNat 64 (peerLimit q s)))
    (b.connection+72) (s.credit.connection.flags ||| 256)

def peerBytes (b : Buffers) (m : Bytes) (q : Request) (s : State) :=
  if s.peerMax < peerLimit q s then raised b m q s else bumped b m s

theorem peerWord {n : Nat} (h : n ≤ 2^60) : (BitVec.ofNat 64 n).toNat = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))

theorem peerSum (q : Request) (s : State) :
    BitVec.ofNat 64 q.maxStreams + BitVec.ofNat 64 (s.peerDone+1) =
      BitVec.ofNat 64 (q.maxStreams+(s.peerDone+1)) := (BitVec.ofNat_add ..).symm

theorem peerLimitBound (q : Request) (s : State) : peerLimit q s ≤ 2^60 := Nat.min_le_left _ _

theorem compareCap (windows : q.maxStreams ≤ 2^60) (count : s.peerDone ≤ 2^60) :
    (BitVec.ofNat 64 (q.maxStreams+(s.peerDone+1))).toNat ≤ (1152921504606846976 : Word).toNat ↔
      q.maxStreams+(s.peerDone+1) ≤ 2^60 := by
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  rfl

theorem comparePeer (q : Request) (max : s.peerMax ≤ 2^60) :
    (BitVec.ofNat 64 (peerLimit q s)).toNat ≤ (BitVec.ofNat 64 s.peerMax).toNat ↔
      ¬s.peerMax < peerLimit q s := by
  rw [peerWord (peerLimitBound _ _),peerWord max];omega

theorem Snapshot.storeDone (src : Snapshot b m q s) (g : Geometry p b) :
    Snapshot b (written m (b.connection+2176) (BitVec.ofNat 64 (s.peerDone+1))) q
      (incremented s) := by
  have place := g.connAddr (d := 2176) (by decide)
  have := g.fixed
  have := g.conn
  have := g.slot
  constructor
  · unfold streamHandle
    erw [localOther _ _ place (by omega)]
    exact src.stream
  · unfold connHandle
    erw [localOther _ _ place (by omega)]
    exact src.conn
  · exact (localOtherWord (i := 128) _ _ place (by omega)).trans src.windowsS
  · exact (localOtherWord (i := 120) _ _ place (by omega)).trans src.windowsC
  · exact (localOtherWord (i := 136) _ _ place (by omega)).trans src.limit
  · exact (localOtherWord (i := (b.layout.stream+48)) _ _ place (by omega)).trans src.flag
  · exact (localOtherWord (i := (b.layout.stream+56)) _ _ place (by omega)).trans src.code
  · exact (localOtherWord (i := (b.layout.stream+112)) _ _ place (by omega)).trans src.acked
  · exact (localOtherWord (i := (b.layout.stream+312)) _ _ place (by omega)).trans src.cursor
  · exact (localOtherWord (i := (b.layout.stream+328)) _ _ place (by omega)).trans src.finalSize
  · exact (localOtherWord (i := (b.layout.stream+336)) _ _ place (by omega)).trans src.streamMax
  · exact (localOtherWord (i := (b.layout.stream+344)) _ _ place (by omega)).trans src.ackTold
  · exact (localOtherWord (i := (b.layout.conn+72)) _ _ place (by omega)).trans src.connFlags
  · exact (localOtherWord (i := (b.layout.conn+2128)) _ _ place (by omega)).trans src.connMax
  · exact (localOtherWord (i := (b.layout.conn+2144)) _ _ place (by omega)).trans src.consumed
  · exact (localOtherWord (i := (b.layout.conn+2168)) _ _ place (by omega)).trans src.peerMax
  · exact localStore _ _ place

theorem Snapshot.storePeerMax (src : Snapshot b m q s) (g : Geometry p b) (n : Nat) :
    Snapshot b (written m (b.connection+2168) (BitVec.ofNat 64 n)) q
      ({s with peerMax := n}) := by
  have place := g.connAddr (d := 2168) (by decide)
  have := g.fixed
  have := g.conn
  have := g.slot
  constructor
  · unfold streamHandle
    erw [localOther _ _ place (by omega)]
    exact src.stream
  · unfold connHandle
    erw [localOther _ _ place (by omega)]
    exact src.conn
  · exact (localOtherWord (i := 128) _ _ place (by omega)).trans src.windowsS
  · exact (localOtherWord (i := 120) _ _ place (by omega)).trans src.windowsC
  · exact (localOtherWord (i := 136) _ _ place (by omega)).trans src.limit
  · exact (localOtherWord (i := (b.layout.stream+48)) _ _ place (by omega)).trans src.flag
  · exact (localOtherWord (i := (b.layout.stream+56)) _ _ place (by omega)).trans src.code
  · exact (localOtherWord (i := (b.layout.stream+112)) _ _ place (by omega)).trans src.acked
  · exact (localOtherWord (i := (b.layout.stream+312)) _ _ place (by omega)).trans src.cursor
  · exact (localOtherWord (i := (b.layout.stream+328)) _ _ place (by omega)).trans src.finalSize
  · exact (localOtherWord (i := (b.layout.stream+336)) _ _ place (by omega)).trans src.streamMax
  · exact (localOtherWord (i := (b.layout.stream+344)) _ _ place (by omega)).trans src.ackTold
  · exact (localOtherWord (i := (b.layout.conn+72)) _ _ place (by omega)).trans src.connFlags
  · exact (localOtherWord (i := (b.layout.conn+2128)) _ _ place (by omega)).trans src.connMax
  · exact (localOtherWord (i := (b.layout.conn+2144)) _ _ place (by omega)).trans src.consumed
  · exact localStore _ _ place
  · exact (localOtherWord (i := (b.layout.conn+2176)) _ _ place (by omega)).trans src.peerDone

theorem ReleaseReady.bump (ok : ReleaseReady b initial m start q s tx top) (g : Geometry p b) :
    ReleaseReady b initial (bumped b m s) start q (incremented s) tx top := by
  have := g.conn
  have := g.slot
  exact ok.word g (g.connAddr (d := 2176) (by decide)) (by omega)
    (by unfold Editable;intros;omega) (by omega) _ (ok.fields.storeDone g) rfl rfl rfl

theorem ReleaseReady.raise (ok : ReleaseReady b initial (bumped b m s) start q (incremented s) tx top)
    (g : Geometry p b) (more : s.peerMax < peerLimit q s) :
    ReleaseReady b initial (raised b m q s) start q (replenish q s) tx top := by
  have := g.conn
  have := g.slot
  have one := ok.word g (g.connAddr (d := 2168) (by decide)) (by omega)
    (by unfold Editable;intros;omega) (by omega) _ (ok.fields.storePeerMax g (peerLimit q s)) rfl rfl rfl
  have two := one.word g (g.connAddr (d := 72) (by decide)) (by omega)
    (by unfold Editable;intros;omega) (by omega) _
    (one.fields.storeConnFlags g (s.credit.connection.flags ||| 256)) rfl rfl rfl
  simp only [replenish]
  unfold peerLimit at more
  rw [if_pos more]
  exact two

end Quic.StreamTell.Registered
