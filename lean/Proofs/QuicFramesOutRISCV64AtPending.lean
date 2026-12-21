import Expected.QuicFramesOutRISCV64PendingCall
import Proofs.QuicFramesOutRISCV64PendingSetup
import Proofs.QuicFramesOutRISCV64Launch
import Proofs.QuicFramesOutPendingGeometry
import Proofs.QuicAppPendingRISCV64Portable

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

open Quic.Expected.AppPending.Baseline (returnPC publicInputs)
open Quic.Expected.AppPending (read64)

structure AtPending (a : Invocation) (s : RAMMachine) : Prop
    extends Launched a (bytes a a.initial) (pendingSlots .linuxRV a.b (dataSlots a)) .pending s where
  state : HasWord s 10 (a.b.arena)
  offset : HasWord s 11 (scratchAt .linuxRV a.b 0)
  selector : HasWord s 12 (scratchAt .linuxRV a.b 8)
  out : HasWord s 13 (scratchAt .linuxRV a.b 16)

theorem enterPending (e : Loaded l a) (z : PendingImage a) (c : Children RAMMachine)
    (h : Opened l a s 116) :
    ∃ t, Route engine .linuxRV a.b c
      ((pendingSetupLog a.b).map Observation.step ++ [.step (callEvent a.b .pending)]) s t ∧
        AtPending a t ∧ ∃ u, Active l a u (callOffset .pending) 0 ∧
          t = callStep l.actualEntry (callOffset .pending) (a.b.child .pending) u := by
  obtain ⟨u,prep,act,bank,ar,off,sel,out⟩ := pendingSetup e h.1 h.2
  obtain ⟨path,arrived⟩ := launch .pending e act bank z.aligned
  exact ⟨_,.append (.block prep (pendingSetupScope e)) (.block path (callScope e .pending)),
    ⟨arrived,ar.callKeep (by decide),off.callKeep (by decide),sel.callKeep (by decide),out.callKeep (by decide)⟩,u,act,rfl⟩

theorem queryEntry (e : Loaded l a) : (queryLoad a).actualEntry = a.b.child .pending := by
  have eq := (Call.pending.target e.located).symm
  exact eq

theorem queryReturn (e : Loaded l a) : returnPC (queryLoad a) = resume a.b .pending := by
  have eq := (resume_eq e .pending).symm
  exact eq

theorem queryLocation (a : Invocation) :
    resume a.b .pending = a.b.entry + BitVec.ofNat 64 (Call.pending.next .linuxRV) := by
  rfl

theorem queryViews (a : Invocation) (s : RAMMachine) :
    Views (read64 (mappedRead a.physical s)) (bytes a s) := by
  intro v fit
  change read64 (mapping a s).byteAt v = _
  rw [← Quic.AppPending.RISCV64.read64_bytes (mapping a s)]
  exact mappedWord fit rfl

theorem AtPending.reads (h : AtPending a s) (e : Loaded l a) :
    PendingReads a.b (fun v => mappedBytes (mapping a a.initial) v 8) (mappedRead a.physical s) :=
  h.bank.pendingReads e.geometry (fun _ fit => mappedWord fit rfl) (queryViews a s)

theorem AtPending.key (h : AtPending a s) (e : Loaded l a) (z : PendingImage a) :
    Quic.Expected.AppPending.RISCV64.key (queryLoad a) (pendingArgs .linuxRV a.b)
      (a.b.slots.map pendingIndex) (queryMachine z s) =
        pendingKey .linuxRV a.b (resume a.b .pending) (fun v => mappedBytes (mapping a a.initial) v 8) := by
  have sp : Quic.Expected.AppPending.RISCV64.wordReg (queryMachine z s).cpu .x2 = childSP .linuxRV a.b := reg2 h.sp
  unfold Quic.Expected.AppPending.RISCV64.key
  rw [queryEntry e,queryReturn e,sp]
  exact (h.reads e).key e.geometry e.fields (h.bank.pendingArgsRead e.geometry (queryViews a s)) _

end Quic.FramesOut.RISCV64
