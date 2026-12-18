import Proofs.QuicFrameCloseX86DrainReady
import Expected.QuicFrameCloseX86DrainLease
import Proofs.QuicFrameCloseDrainLink
namespace Quic.FrameClose.X86_64

open X86
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem drainFixed (e : Loaded load a) (h : DrainReady a s) :
    Immutable os.profile a.b s.mem.read a.initial.mem.read := by
  intro v hv
  have safe := e.geometry.codeProtected hv
  exact h.held.frame v (fun hit => hit.elim safe.1 safe.2)

theorem timerAddress (e : Loaded load a) :
    Quic.ConnDrain.X86_64.timerBase a.b.drain = a.b.timer := by
  have atLink : (Quic.ConnDrain.Linked.sites (timerProfile os.profile)).drain + 96 =
      (Quic.ConnDrain.Linked.sites (timerProfile os.profile)).timer := by
    cases os <;> decide +kernel
  rw [e.located.drain,e.located.timer]
  unfold Quic.ConnDrain.X86_64.timerBase ConnDrain.Linked.Load.base ConnDrain.Linked.Load.timer
  rw [← atLink]
  ac_rfl

theorem periodAddress (e : Loaded load a) :
    Quic.CloseTimer.X86_64.ptoBase a.b.timer = a.b.period := by
  have atLink : (Quic.ConnDrain.Linked.sites (timerProfile os.profile)).timer - 304 =
      (Quic.ConnDrain.Linked.sites (timerProfile os.profile)).pto := by
    cases os <;> decide +kernel
  rw [e.located.timer,e.located.period]
  unfold Quic.CloseTimer.X86_64.ptoBase ConnDrain.Linked.Load.timer ConnDrain.Linked.Load.pto
  rw [← atLink]
  simp only [BitVec.sub_eq_add_neg];ac_rfl

theorem drainRegion (a : Invocation os) : a.b.drainCode ∈ a.b.images os.profile := by
  simp [Buffers.images]

theorem drainSize (a : Invocation os) : (Quic.ConnDrain.X86_64.image (Quic.ConnDrain.X86_64.short (timerProfile os.profile))).length ≤ a.b.drainCode.size := by
  change (Quic.ConnDrain.X86_64.image (Quic.ConnDrain.X86_64.short (timerProfile os.profile))).length ≤ 96
  cases os <;> decide +kernel

theorem drainExtent (e : Loaded load a) :
    a.b.drain.toNat + (Quic.ConnDrain.X86_64.image (Quic.ConnDrain.X86_64.short (timerProfile os.profile))).length ≤ 2^64 := by
  exact Nat.le_trans (Nat.add_le_add_left (drainSize a) _) (e.geometry.executable (drainRegion a))

theorem timerRegion (a : Invocation os) : a.b.timerCode ∈ a.b.images os.profile := by
  simp [Buffers.images]

theorem timerSize (a : Invocation os) : Quic.CloseTimer.X86_64.byteImage.length ≤ a.b.timerCode.size := by
  change Quic.CloseTimer.X86_64.byteImage.length ≤ 144
  decide +kernel

theorem timerExtent (e : Loaded load a) :
    a.b.timer.toNat + Quic.CloseTimer.X86_64.byteImage.length ≤ 2^64 := by
  exact Nat.le_trans (Nat.add_le_add_left (timerSize a) _) (e.geometry.executable (timerRegion a))

theorem periodRegion (a : Invocation os) : a.b.periodCode ∈ a.b.images os.profile := by
  simp [Buffers.images]

theorem periodSize (a : Invocation os) : Quic.PTOPeriodUncapped.X86_64.byteImage.length ≤ a.b.periodCode.size := by
  change Quic.PTOPeriodUncapped.X86_64.byteImage.length ≤ 128
  decide +kernel

theorem periodExtent (e : Loaded load a) :
    a.b.period.toNat + Quic.PTOPeriodUncapped.X86_64.byteImage.length ≤ 2^64 := by
  exact Nat.le_trans (Nat.add_le_add_left (periodSize a) _) (e.geometry.executable (periodRegion a))

theorem drainReturn (e : Loaded load a) (h : DrainReady a s) :
    s.mem.readSize .q s.regs.rsp = a.calls.drain.returnPC := by
  rw [← e.located.resume,h.sp,h.link]
  cases os <;> rfl

theorem drainStack (h : DrainReady a s) :
    s.regs.rsp = a.b.childSP os.profile := by
  rw [h.sp,frame_eq _ os]
  unfold Buffers.childSP
  rw [show os.profile.stack = 8 by cases os <;> rfl]
  rfl

end Quic.FrameClose.X86_64
