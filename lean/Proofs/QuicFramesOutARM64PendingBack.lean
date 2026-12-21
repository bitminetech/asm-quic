import Proofs.QuicFramesOutARM64PendingRun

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


variable {t : Arm64.State}

theorem pendingBack (act : Active a s (callOffset .pending) 0) (e : Loaded l a) :
    let u := invoke a.b .pending s
    AtPending a u → PendingEvidence a u t → Opened a t 168 := by
  intro u h done
  have g := e.geometry
  have addr : scratchAt os.profile a.b 16 = cell os.profile a.b 16 := by
    cases os <;> rfl
  have wr : writes os.profile a.b (scratchAt os.profile a.b 16) 8 :=
    .inr (.inr (.inr (.inr (g.sharedWord (by decide)))))
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := pendingValue a.b (bytes a.initial.mem)) wr done.mem
  have pc : t.pc = a.b.entry + BitVec.ofNat 64 168 := done.abi.1.trans (queryReturn e)
  rw [addr] at mem
  have bank := h.bank.drop.drop.push (i := 16) (w := pendingValue a.b (bytes a.initial.mem)) g
    (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have keep := done.abi.2.2.2.1
  have vec : t.vregs = u.vregs := done.abi.2.2.2.2
  have sp : t.sp = u.sp := done.abi.2.2.1
  exact ⟨⟨frame,pc,sp.trans act.sp,
    (keep 27 (by decide)).trans act.arena,
    (keep 23 (by decide)).trans act.packet,
    (keep 19 (by decide)).trans act.connection,
    (keep 21 (by decide)).trans act.cursor,
    (keep 22 (by decide)).trans act.limit,
    (keep 24 (by decide)).trans act.start,
    (keep 25 (by decide)).trans act.report,
    (keep 26 (by decide)).trans act.sprec,
    (keep 20 (by decide)).trans act.space,
    done.abi.2.1,vec.trans act.vectors,(keep 18 (by decide)).trans act.platform⟩,bank.drop⟩

end Quic.FramesOut.ARM64
