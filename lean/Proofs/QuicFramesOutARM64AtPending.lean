import Expected.QuicFramesOutARM64PendingCall
import Proofs.QuicFramesOutARM64PendingSetup
import Proofs.QuicFramesOutARM64Launch
import Proofs.QuicFramesOutPendingGeometry
import Proofs.QuicAppPendingARM64Run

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

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)

structure AtPending (a : Invocation os) (s : Arm64.State) : Prop
    extends Launched a (bytes a.initial.mem) (pendingSlots os.profile a.b (dataSlots a)) .pending s where
  state : reg s 0 = a.b.arena
  offset : reg s 1 = scratchAt os.profile a.b 0
  selector : reg s 2 = scratchAt os.profile a.b 8
  out : reg s 3 = scratchAt os.profile a.b 16

theorem enterPending (e : Loaded l a) (c : Children Arm64.State)
    (h : Opened a s 140) :
    ∃ t, Route engine os.profile a.b c
      ((pendingSetupLog os.profile a.b).map Observation.step ++ [.step (callEvent a.b .pending)]) s t ∧
        AtPending a t ∧ ∃ u, Active a u (callOffset .pending) 0 ∧
          t = invoke a.b .pending u := by
  obtain ⟨u,prep,act,bank,ar,off,sel,out⟩ := pendingSetup e h.1 h.2
  obtain ⟨path,arrived⟩ := launch .pending e act bank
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

theorem queryViews (_a : Invocation os) (s : Arm64.State) :
    Views (read64 s.mem.read8) (bytes s.mem) := by
  intro v fit
  rw [← Quic.AppPending.ARM64.read64_bytes s.mem]
  exact Quic.TPWrite.ARM64.read_word _ _ fit

theorem AtPending.reads (h : AtPending a s) (e : Loaded l a) :
    PendingReads a.b (a.initial.mem.read64) s.mem.read8 :=
  h.bank.pendingReads e.geometry (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit) (queryViews a s)

theorem AtPending.key (h : AtPending a s) (e : Loaded l a) :
    Quic.Expected.AppPending.ARM64.key (pendingOS os) (queryLoad a) (pendingArgs os.profile a.b)
      (a.b.slots.map pendingIndex) s =
        pendingKey os.profile a.b (resume a.b .pending) (a.initial.mem.read64) := by
  unfold Quic.Expected.AppPending.ARM64.key
  rw [queryEntry e,queryReturn e,h.sp]
  exact (h.reads e).key e.geometry e.fields (h.bank.pendingArgsRead e.geometry (queryViews a s)) _

end Quic.FramesOut.ARM64
