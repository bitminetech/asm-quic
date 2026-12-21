import Expected.QuicFramesOutARM64AckCall
import Proofs.QuicFramesOutARM64AckSetup
import Proofs.QuicFramesOutARM64Launch
import Proofs.QuicFramesOutAckPermissions

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

structure AtAck (a : Invocation os) (s : Arm64.State) : Prop
    extends Launched a (bytes a.initial.mem) (ackSlots os.profile a.b (dataSlots a)) .ack s where
  spaceArg : reg s 0 = a.b.sprec
  request : reg s 1 = scratchAt os.profile a.b 0
  state : reg s 2 = a.b.output
  out : reg s 3 = scratchAt os.profile a.b 24

theorem launchAck (e : Loaded l a) (c : Children Arm64.State)
    (h : Opened a s 176) :
    ∃ t, Route engine os.profile a.b c
      ((ackSetupLog os.profile a.b).map Observation.step ++ [.step (callEvent a.b .ack)]) s t ∧
        AtAck a t ∧ ∃ u, Active a u (callOffset .ack) 0 ∧
          t = invoke a.b .ack u := by
  obtain ⟨u,prep,act,bank,ar,off,sel,out⟩ := ackSetup e h
  obtain ⟨path,arrived⟩ := launch .ack e act bank
  exact ⟨_,.append (.block prep (ackSetupScope e)) (.block path (callScope e .ack)),
    ⟨arrived,ar,off,sel,out⟩,u,act,rfl⟩

theorem ackLocation (a : Invocation os) :
    a.b.entry + 212 = a.b.entry + BitVec.ofNat 64 (Call.ack.next os.profile) := by
  cases os <;> rfl

theorem ackLocated (e : Loaded l a) (z : AckImage a) :
    AckFrame.Registered.Located (a.calls (ackSite os.profile)) z.calls
      (ackBuffers os.profile a.b (a.b.entry + 212)) :=
  ⟨Call.ack.target e.located,resume_eq e .ack,z.target⟩

theorem AtAck.linked (h : AtAck a s) (e : Loaded l a) :
    AckFrame.Registered.callerBinding (a.calls (ackSite os.profile))
      (ackBuffers os.profile a.b (a.b.entry + 212)) s.mem.read8
      (fun v n => s.mem.canExec v n = true) := by
  have im : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (h.frame.text e).linked
  apply ackLinked e.geometry e.incoming.1 e.located e.link im
  intro v n hit
  exact (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans (e.executable _ _ hit)

theorem AtAck.inputs (h : AtAck a s) (e : Loaded l a)
    {f : AckFrame.Interval} {rs : List AckFrame.Interval} (shape : a.b.ranges = f::rs) :
    AckFrame.Registered.Inputs (ackBuffers os.profile a.b (a.b.entry + 212))
      (bytes s.mem) (ackJob a.b f rs) :=
  h.bank.ackInputs e.geometry (fun v fit => Quic.TPWrite.ARM64.read_word _ _ fit) e.fields shape _

end Quic.FramesOut.ARM64
