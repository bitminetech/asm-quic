import Expected.QuicFramesOutRISCV64AckCall
import Proofs.QuicFramesOutRISCV64AckSetup
import Proofs.QuicFramesOutRISCV64Launch
import Proofs.QuicFramesOutAckPermissions

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

structure AtAck (a : Invocation) (s : RAMMachine) : Prop
    extends Launched a (bytes a a.initial) (ackSlots .linuxRV a.b (dataSlots a)) .ack s where
  spaceArg : HasWord s 10 (a.b.sprec)
  request : HasWord s 11 (scratchAt .linuxRV a.b 0)
  state : HasWord s 12 a.b.output
  out : HasWord s 13 (scratchAt .linuxRV a.b 24)

theorem launchAck (e : Loaded l a) (z : AckImage a) (c : Children RAMMachine)
    (h : Opened l a s 142) :
    ∃ t, Route engine .linuxRV a.b c
      ((ackSetupLog a.b).map Observation.step ++ [.step (callEvent a.b .ack)]) s t ∧
        AtAck a t ∧ ∃ u, Active l a u (callOffset .ack) 0 ∧
          t = callStep l.actualEntry (callOffset .ack) (a.b.child .ack) u := by
  obtain ⟨u,prep,act,bank,ar,off,sel,out⟩ := ackSetup e h
  obtain ⟨path,arrived⟩ := launch .ack e act bank z.aligned
  exact ⟨_,.append (.block prep (ackSetupScope e)) (.block path (callScope e .ack)),
    ⟨arrived,ar.callKeep (by decide),off.callKeep (by decide),sel.callKeep (by decide),out.callKeep (by decide)⟩,u,act,rfl⟩

theorem ackLocation (a : Invocation) :
    a.b.entry + 170 = a.b.entry + BitVec.ofNat 64 (Call.ack.next .linuxRV) := by
  rfl

theorem ackLocated (e : Loaded l a) (z : AckImage a) :
    AckFrame.Registered.Located (a.calls (ackSite .linuxRV)) z.calls
      (ackBuffers .linuxRV a.b (a.b.entry + 170)) :=
  ⟨Call.ack.target e.located,resume_eq e .ack,z.target⟩

theorem AtAck.linked (h : AtAck a s) (e : Loaded l a) :
    AckFrame.Registered.callerBinding (a.calls (ackSite .linuxRV))
      (ackBuffers .linuxRV a.b (a.b.entry + 170)) (mappedRead a.physical s)
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  have im : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hit := e.geometry.site (d := i) hi
    have fixed := h.frame.platform.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    erw [fixed];rfl
  apply ackLinked e.geometry e.incoming.1 e.located e.link im
  intro v n hit i hi
  exact (e.executable _ (offset_in e.geometry.code hit hi))

theorem AtAck.inputs (h : AtAck a s) (e : Loaded l a)
    {f : AckFrame.Interval} {rs : List AckFrame.Interval} (shape : a.b.ranges = f::rs) :
    AckFrame.Registered.Inputs (ackBuffers .linuxRV a.b (a.b.entry + 170))
      (bytes a s) (ackJob a.b f rs) :=
  h.bank.ackInputs e.geometry (fun v fit => mappedWord fit rfl) e.fields shape _

end Quic.FramesOut.RISCV64
