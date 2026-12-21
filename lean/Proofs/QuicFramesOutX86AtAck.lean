import Expected.QuicFramesOutX86AckCall
import Proofs.QuicFramesOutX86AckSetup
import Proofs.QuicFramesOutX86Launch
import Proofs.QuicFramesOutAckPermissions

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

structure AtAck (a : Invocation os) (s : Cpu) : Prop
    extends Launched a (bytes a.initial.mem) (ackSlots os.profile a.b (dataSlots a)) .ack s where
  spaceArg : s.regs.rdi = a.b.sprec
  request : s.regs.rsi = scratchAt os.profile a.b 0
  state : s.regs.rdx = a.b.output
  out : s.regs.rcx = scratchAt os.profile a.b 24

theorem launchAck (e : Loaded l a) (z : AckImage a) (c : Children Cpu)
    (h : Opened a s 183) :
    ∃ t, Route engine os.profile a.b c
      ((ackSetupLog os.profile a.b).map Observation.step ++ [.step (callEvent os.profile a.b .ack)]) s t ∧
        AtAck a t ∧ ∃ u, Active a u (callOffset .ack) 0 ∧
          t = invoke a.b .ack u := by
  obtain ⟨u,prep,act,bank,ar,off,sel,out⟩ := ackSetup e h
  obtain ⟨path,arrived⟩ := launch .ack e act bank (z.executable _ (show (ackText os.profile a.b).Contains (a.b.child .ack) from
    ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (show 0 < (AckFrame.Registered.fetchImage os.profile).length by cases os <;> decide)⟩)).2
  exact ⟨_,.append (.block prep (ackSetupScope e)) (.block path (callScope e .ack)),
    ⟨arrived,ar,off,sel,out⟩,u,act,rfl⟩

theorem ackLocation (a : Invocation os) :
    a.b.entry + 236 = a.b.entry + BitVec.ofNat 64 (Call.ack.next os.profile) := by
  cases os <;> rfl

theorem ackLocated (e : Loaded l a) (z : AckImage a) :
    AckFrame.Registered.Located (a.calls (ackSite os.profile)) z.calls
      (ackBuffers os.profile a.b (a.b.entry + 236)) :=
  ⟨Call.ack.target e.located,resume_eq e .ack,z.target⟩

theorem AtAck.linked (h : AtAck a s) (e : Loaded l a) :
    AckFrame.Registered.callerBinding (a.calls (ackSite os.profile))
      (ackBuffers os.profile a.b (a.b.entry + 236)) s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  have im : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (h.frame.text e).wrapper
  apply ackLinked e.geometry e.incoming.1 e.located e.link im
  intro v n hit i hi
  exact (e.executable _ (offset_in e.geometry.code hit hi)).1

theorem AtAck.inputs (h : AtAck a s) (e : Loaded l a)
    {f : AckFrame.Interval} {rs : List AckFrame.Interval} (shape : a.b.ranges = f::rs) :
    AckFrame.Registered.Inputs (ackBuffers os.profile a.b (a.b.entry + 236))
      (bytes s.mem) (ackJob a.b f rs) :=
  h.bank.ackInputs e.geometry (fun v fit => Quic.TPWrite.X86_64.read_word _ _ fit) e.fields shape _

end Quic.FramesOut.X86_64
