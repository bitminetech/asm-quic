import Proofs.QuicPacketBuildHeaderView

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written submem subvalid)
open Quic.StreamRead (address)
open Quic.AppFrames.Registered (Slot SlotWords Views)

variable {p : Profile} {b : Buffers} {m t : Bytes} {prior now : Word}
    {slots : List (Nat × Address)} {xs : List UInt8} {gap n : Nat}
    {r : Address} {targets : FrameTargets} {header payload : Nat → Prop}

open Quic.AppFrames.Registered (byteView)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot)
variable {u orig : Bytes} {head : Header} {res : Result}

set_option maxHeartbeats 1000000

theorem Geometry.referenceValid (g : Geometry p b) (m : Bytes) :
    Valid (readRequest b m) (initial b) := by
  refine ⟨g.start,g.space,?_,g.keyPhase,g.number,?_,?_⟩
  · simpa only [readRequest,request,snapshot,List.length_map,List.length_range] using g.cid
  · simpa only [readRequest,request,frames,initial,snapshot,List.length_map,List.length_range] using g.crypto
  · exact g.ranges

theorem Geometry.capacity (g : Geometry p b) (m : Bytes) :
    b.start + (answer b m).head.size + (answer b m).frames.app.wire.length ≤ 1184 := by
  have bound : b.start + (answer b m).head.size + (answer b m).frames.app.wire.length + 16 ≤ 1200 :=
    (g.referenceValid m).capacity
  omega

open Quic.AppFrames.Registered (entry Updated)

theorem changedVisit (req : AppFrames.Request) (v : StreamOut.QueueView)
    (i : UInt32) (s : AppFrames.State) (ys : List Slot) (outside : ∀ y ∈ ys, y.index ≠ i) :
    ((ys.map (entry v)).foldl (AppFrames.visit req) s).changed i = s.changed i := by
  induction ys generalizing s with
  | nil => rfl
  | cons x ys ih =>
    rw [List.map_cons,List.foldl_cons,ih _ (fun y hy => outside y (List.mem_cons_of_mem _ hy))]
    have miss := outside x List.mem_cons_self
    cases x with
    | unassigned => rfl
    | assigned q f ls =>
      have ne : i ≠ q.slot := Ne.symm miss
      simp only [entry,AppFrames.visit,if_neg ne]

theorem changedControls (req : AppFrames.Request) (s : AppFrames.State) :
    (AppFrames.controls req s).changed = s.changed := by
  have step (q : AppFrames.State) (c : AppFrames.Control) :
      (AppFrames.control req q c).changed = q.changed := by
    unfold AppFrames.control
    split <;> rfl
  simp only [AppFrames.controls,List.foldl_cons,List.foldl_nil,step]

theorem noChange (a : FramesOut.Registered.Buffers) (m : Bytes) (i : UInt32)
    (outside : ∀ y ∈ a.slots, y.index ≠ i) (s : FramesOut.State) (start : s.app.changed i = none) :
    (FramesOut.reference (FramesOut.Registered.readRequest a m) s).app.changed i = none := by
  let req := FramesOut.Registered.readRequest a m
  have ack (q : FramesOut.State) : (FramesOut.ack req q).app.changed = q.app.changed := by
    unfold FramesOut.ack
    dsimp only
    split <;> rfl
  have crypto (q : FramesOut.State) : (FramesOut.crypto req q).app.changed = q.app.changed := by
    unfold FramesOut.crypto
    split <;> rfl
  have ping (q : FramesOut.State) : (FramesOut.ping req q).app.changed = q.app.changed := by
    unfold FramesOut.ping
    split
    · rfl
    · split <;> rfl
  have app (q : FramesOut.State) (h : q.app.changed i = none) :
      (FramesOut.application req q).app.changed i = none := by
    unfold FramesOut.application
    split
    · let r := FramesOut.appInput req q
      let state := AppFrames.initial q.app.flags q.app.pending q.app.connSent q.app.gate q.app.packet
      have eq := changedVisit r (FramesOut.Registered.view a (wordAt m) (byteView m)) i
        (AppFrames.controls r state) a.slots outside
      rw [changedControls] at eq
      exact eq
    · exact h
  change (FramesOut.reference req s).app.changed i = none
  unfold FramesOut.reference
  split
  · unfold FramesOut.closing
    split <;> exact start
  · rw [ping]
    apply app
    rw [crypto,ack,start]

structure FrameData (b : Buffers) (orig t : Bytes) (res : Result) : Prop where
  header : HeaderView b orig t res.head
  spaceFlags : wordAt t b.sprec = res.frames.app.gate.spaceFlags.toBitVec
  ackCount : wordAt t (b.sprec + 40) = res.frames.ackCount.toBitVec
  ackAt : wordAt t (b.sprec + 48) = res.frames.ackAt.toBitVec
  cryptoSent : wordAt t (b.sprec + 384) = res.frames.sent.toBitVec
  flags : wordAt t (b.connection + 72) = res.frames.app.flags.toBitVec
  retire : wordAt t (b.connection + 224) = (res.frames.app.retirement b.q).toBitVec
  charged : (wordAt t (b.connection + 2120)).toNat = res.frames.app.connSent
  streams : ∀ i u, res.frames.app.changed i = some u →
    (∃ x ∈ b.slots, x.index = i) ∧ Updated (b.stream i) (wordAt t) u
  packet : ∀ i < 160, packetAt b (byteView t) i = res.frames.app.packet i
  number : wordAt t (b.sprec + 8) = b.number.toBitVec
  output : snapshot (byteView t) (b.atByte res.head.size) res.frames.app.wire.length = res.frames.app.wire

theorem FrameReply.data (h : FrameReply p b r targets m t u) (g : Geometry p b)
    (head : HeaderWritten p b m t slots xs gap) (s : Selected b m xs gap)
    (fields : Inputs b prior) (old : Views prior m) : FrameData b m u (answer b m) := by
  have done := h.delivered
  refine ⟨?_,done.spaceFlags,done.ackCount,done.ackAt,done.cryptoSent,done.flags,done.retire,
    done.charged,?_,done.packet,h.number g head fields old,?_⟩
  · rw [s.head]
    apply (head.view g).transfer
    intro i hi
    have bound : i < payloadStart b := by rw [← s.cursor];exact hi
    exact congrArg UInt8.ofBitVec (done.leading i bound)
  · intro i delta eq
    refine ⟨?_,done.streams i delta eq⟩
    apply Classical.byContradiction
    intro miss
    have outside : ∀ y ∈ b.slots, y.index ≠ i := fun y hy bad => miss ⟨y,hy,bad⟩
    rw [s.frames (p := p) (r := r) (targets := targets),noChange _ _ i outside _ rfl] at eq
    contradiction
  · rw [s.head,completeSize,byteAddr]
    have pos : b.start + sizeWithPN xs gap = payloadStart b := s.cursor
    rw [pos]
    exact done.output

end Quic.PacketBuild.Registered
