import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Save

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}


def stacked (c : Call os) :=
  ((save c (save c c.s 0) 1).writeReg64 .sp (fp c.d.b)).advancePC

theorem stackFirst (c : Call os) :
    Route c c.s [cpu c.d.key 0 (some (.write,fp c.d.b,16))] (stacked c) ∧
      Saving c 2 1 (stacked c) := by
  have view : View c c.d.a.readByte 0 c.s := MemoryView.init c.data.state
  have frame : Frame c c.s := ⟨fun _ _ _ => rfl,fun _ => rfl,fun _ _ p => p⟩
  obtain ⟨v,f⟩ := saveOne view frame (by decide)
  obtain ⟨vv,ff⟩ := saveOne v f (by decide)
  have pc : c.s.pc = address c.d.b.entry 0 := by rw [c.pc];simp [address]
  have align : c.s.spAligned = true := by
    apply Quic.DerSigGet.ARM64.spAlignedOf
    rw [c.sp,c.d.valid.aligned.2.2,profileStack]
  have base : c.s.sp + (-128#64) = fp c.d.b := by rw [c.sp,← BitVec.sub_eq_add_neg];rfl
  have fst : savedAt c.d 0 = fp c.d.b := by rw [saveAddr];simp [Offset]
  have snd : savedAt c.d 1 = fp c.d.b + 8 := by rw [saveAddr];rfl
  have permission (i : Nat) (hi : i+8 ≤ 128) :=
    c.grants.stackWrite _ _ (onStack c hi (by decide))
  have lo := permission 0 (by decide)
  have hi := permission 8 (by decide)
  simp [Offset] at lo
  change c.s.mem.canWrite (fp c.d.b+8) 8 = true at hi
  have fit := onStack c (i := 0) (w := 16) (by decide) (by decide)
  simp [Offset] at fit
  refine ⟨tick (i := 0) (op := .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-128)))
    (by decide) pc c.live c.grants.caller (by decide +kernel) ?_ (.inr fit) ?_,vv,ff,c.live,rfl,?_⟩
  · change Event.caller c.s.pc (some (.write,c.s.sp + (-128#64),16)) = _
    rw [base,pc];rfl
  · change (if !c.s.spAligned then _ else _) = _
    rw [align]
    change (if !(c.s.mem.canWrite (c.s.sp + (-128#64)) 8 && c.s.mem.canWrite (c.s.sp + (-128#64) + 8) 8) then _ else _) = _
    rw [base,lo,hi]
    change (((c.s.setMem ((c.s.mem.write64 (c.s.sp + -128#64) (reg c.s 29)).write64 (c.s.sp + -128#64 + 8) (reg c.s 30))).writeReg64 .sp (c.s.sp + -128#64)).advancePC) = _
    unfold stacked save
    rw [base,fst,snd];rfl
  · change c.s.pc+4 = _
    rw [pc,nextAddress]

end Quic.HistoryReserve.ARM64
