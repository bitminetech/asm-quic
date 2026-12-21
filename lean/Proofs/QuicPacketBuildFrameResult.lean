import Proofs.QuicPacketBuildFrameExact
import Proofs.QuicPacketBuildHeaderModel
import Proofs.QuicFramesOutAppSaved

namespace Quic.FramesOut.Registered

theorem Exact.delivery {s z : State} (h : Exact s z) {b : Buffers} {prior byte : Byte} {word : Word}
    (done : Delivery b prior s 0 word byte) : Delivery b prior z 0 word byte := by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,done.leading⟩
  · rw [← h.app.gate];exact done.spaceFlags
  · rw [← h.count];exact done.ackCount
  · rw [← h.deadline];exact done.ackAt
  · rw [← h.sent];exact done.cryptoSent
  · rw [← h.app.flags];exact done.flags
  · have ret : s.app.retirement b.q = z.app.retirement b.q := by
      simp only [AppFrames.State.retirement,h.app.pending]
    rw [← ret];exact done.retire
  · rw [← h.app.conn];exact done.charged
  · rw [← h.app.changed];exact done.streams
  · exact fun i hi => (done.packet i hi).trans (h.app.packet i hi)
  · rw [← h.wire];exact done.report
  · rw [← h.wire];exact done.output

end Quic.FramesOut.Registered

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

open Quic.StreamOut.Registered (regionByte)
open Quic.AppFrames.Registered (byteView)

set_option maxHeartbeats 1200000
set_option maxRecDepth 40000

theorem Loans.toFrames (h : Loans b prior header payload) :
    FramesOut.Registered.Loans (frameBuf p b n r targets) prior header payload := by
  have pass {i} (keep : stable b i) : FramesOut.Registered.stable (frameBuf p b n r targets) i :=
    fun z hz => keep z (List.mem_cons_of_mem _ hz)
  exact ⟨h.reader,fun i hi j hj => pass (h.headers i hi j hj),fun i hi => pass (h.payload i hi),
    fun i hi => pass (h.crypto i hi),h.privateCrypto⟩

theorem HeaderWritten.cryptoBytes (h : HeaderWritten p b m t slots xs gap) (g : Geometry p b) :
    StreamRead.snapshot (byteView t) b.source b.cryptoSize =
      StreamRead.snapshot (byteView m) b.source b.cryptoSize := by
  unfold StreamRead.snapshot
  apply List.map_congr_left
  intro i hi
  have lt := List.mem_range.mp hi
  have bound := (g.extent (by omega)).2
  have pos : address b.source i = address b.arena (b.cryptoOffset+i) := by
    simp only [Buffers.source,address,BitVec.add_assoc,BitVec.ofNat_add]
  rw [pos]
  exact h.state g _ (regionByte g.state (i := b.cryptoOffset+i) (by change _ < b.q.arena;omega))

theorem Selected.head (s : Selected b m xs gap) :
    (answer b m).head = completeHeader b xs gap := s.headerEq

theorem Selected.frames (s : Selected b m xs gap) :
    (answer b m).frames =
      FramesOut.reference (FramesOut.Registered.readRequest (frameBuf p b (payloadStart b) r targets) m)
        (prepare (readRequest b m) (initial b) (completeHeader b xs gap)) := by
  change (reference (readRequest b m) (initial b)).frames = _
  rw [reference,s.headerEq,← s.cursor]
  rfl

theorem Geometry.freshGate (g : Geometry p b) :
    b.gate = {b.gate with packetFlags := 0,referenceCount := 0} := by
  have a := g.emptyFlags
  have c := g.emptyRefs
  generalize b.gate = gate at a c ⊢
  cases gate
  simp only at a c
  simp only [a,c,MayElicit.Input.mk.injEq,and_true,true_and]

theorem HeaderWritten.frameResult (h : HeaderWritten p b m t slots xs gap)
    (g : Geometry p b) (s : Selected b m xs gap)
    (child : FramesOut.Registered.Geometry p (frameBuf p b (payloadStart b) r targets))
    (old : Views prior m) (loans : Loans b prior header payload) :
    FramesOut.Registered.Exact
      (FramesOut.Registered.answer (frameBuf p b (payloadStart b) r targets) t)
      (answer b m).frames := by
  let a := frameBuf p b (payloadStart b) r targets
  have keep : FramesOut.Registered.ArenaStable a m t := fun i hi _ =>
    h.state g _ (regionByte g.state hi)
  have before : FramesOut.Registered.Loans a prior header payload := loans.toFrames
  have ownership := before.original child old
  have start : FramesOut.Registered.Exact (FramesOut.Registered.initial a (byteView t))
      (prepare (readRequest b m) (initial b) (completeHeader b xs gap)) :=
    ⟨⟨⟨rfl,rfl,rfl,g.freshGate,h.prepared g,rfl,rfl⟩,rfl,rfl,rfl⟩,rfl⟩
  have challenge : wordAt t (a.connection+2376) = wordAt m (a.connection+2376) :=
    h.same g (prior := wordAt m) (now := wordAt t) (fun _ _ => rfl) (fun _ _ => rfl) _
      (g.connectionRead (i := 2376) (by decide))
  rw [s.frames (p := p) (r := r) (targets := targets)]
  exact start.run child ownership keep challenge (h.cryptoBytes g)

end Quic.PacketBuild.Registered
