import Expected.QuicFramesOutX86PendingCall
import Proofs.QuicFramesOutX86PendingSetup
import Proofs.QuicFramesOutX86Launch
import Proofs.QuicFramesOutPendingGeometry
import Proofs.QuicAppPendingX86_64Run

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

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)

structure AtPending (a : Invocation os) (s : Cpu) : Prop
    extends Launched a (bytes a.initial.mem) (pendingSlots os.profile a.b (dataSlots a)) .pending s where
  state : s.regs.rdi = a.b.arena
  offset : s.regs.rsi = scratchAt os.profile a.b 0
  selector : s.regs.rdx = scratchAt os.profile a.b 8
  out : s.regs.rcx = scratchAt os.profile a.b 16

theorem enterPending (e : Loaded l a) (z : PendingImage a) (c : Children Cpu)
    (h : Opened a s 128) :
    ∃ t, Route engine os.profile a.b c
      ((pendingSetupLog os.profile a.b).map Observation.step ++ [.step (callEvent os.profile a.b .pending)]) s t ∧
        AtPending a t ∧ ∃ u, Active a u (callOffset .pending) 0 ∧
          t = invoke a.b .pending u := by
  obtain ⟨u,prep,act,bank,ar,off,sel,out⟩ := pendingSetup e h.1 h.2
  obtain ⟨path,arrived⟩ := launch .pending e act bank ((z.executable _ (by simp [Call.kind,Region.Contains,pendingText,show Quic.Expected.AppPending.Baseline.imageExtent os.profile = 286 by cases os <;> rfl])).2)
  exact ⟨_,.append (.block prep (pendingSetupScope e)) (.block path (callScope e .pending)),
    ⟨arrived,ar,off,sel,out⟩,u,act,rfl⟩

theorem queryEntry (e : Loaded l a) : (queryLoad a).actualEntry = a.b.child .pending := by
  have eq := (Call.pending.target e.located).symm
  cases os <;> exact eq

theorem queryReturn (e : Loaded l a) : returnPC (queryLoad a) = resume a.b .pending := by
  have eq := (resume_eq e .pending).symm
  cases os <;> exact eq

theorem queryLocation (a : Invocation os) :
    resume a.b .pending = a.b.entry + BitVec.ofNat 64 (Call.pending.next os.profile) := by
  cases os <;> rfl

theorem queryViews (_a : Invocation os) (s : Cpu) :
    Views (read64 s.mem.read) (bytes s.mem) := by
  intro v fit
  rw [← Quic.AppPending.X86_64.read64_bytes s.mem]
  exact Quic.TPWrite.X86_64.read_word _ _ fit

theorem AtPending.reads (h : AtPending a s) (e : Loaded l a) :
    PendingReads a.b (a.initial.mem.readSize .q) s.mem.read :=
  h.bank.pendingReads e.geometry (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit) (queryViews a s)

theorem AtPending.key (h : AtPending a s) (e : Loaded l a) :
    Quic.Expected.AppPending.X86_64.key (pendingOS os) (queryLoad a) (pendingArgs os.profile a.b)
      (a.b.slots.map pendingIndex) s =
        pendingKey os.profile a.b (resume a.b .pending) (a.initial.mem.readSize .q) := by
  unfold Quic.Expected.AppPending.X86_64.key
  rw [queryEntry e,queryReturn e,h.sp]
  exact (h.reads e).key e.geometry e.fields (h.bank.pendingArgsRead e.geometry (queryViews a s)) _

end Quic.FramesOut.X86_64
