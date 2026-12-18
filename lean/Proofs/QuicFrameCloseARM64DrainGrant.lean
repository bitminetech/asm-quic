import Proofs.QuicFrameCloseARM64DrainReady
import Expected.QuicFrameCloseARM64DrainLease
import Proofs.QuicFrameCloseDrainLink
namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

theorem drainFixed (e : Loaded load a) (h : DrainReady a s) :
    Immutable os.profile a.b s.mem.read8 a.initial.mem.read8 := by
  intro v hv
  have safe := e.geometry.codeProtected hv
  exact MemoryFrame.outside h.held.frame v (fun hit => hit.elim safe.1 safe.2)

theorem timerAddress (e : Loaded load a) :
    Quic.ConnDrain.ARM64.timerBase a.b.drain = a.b.timer := by
  have atLink : (Quic.ConnDrain.Linked.sites (timerProfile os.profile)).drain + 128 =
      (Quic.ConnDrain.Linked.sites (timerProfile os.profile)).timer := by
    cases os <;> decide +kernel
  rw [e.located.drain,e.located.timer]
  unfold Quic.ConnDrain.ARM64.timerBase ConnDrain.Linked.Load.base ConnDrain.Linked.Load.timer
  rw [← atLink]
  ac_rfl

theorem periodAddress (e : Loaded load a) :
    Quic.CloseTimer.ARM64.ptoBase a.b.timer = a.b.period := by
  have atLink : (Quic.ConnDrain.Linked.sites (timerProfile os.profile)).timer - 384 =
      (Quic.ConnDrain.Linked.sites (timerProfile os.profile)).pto := by
    cases os <;> decide +kernel
  rw [e.located.timer,e.located.period]
  unfold Quic.CloseTimer.ARM64.ptoBase ConnDrain.Linked.Load.timer ConnDrain.Linked.Load.pto
  rw [← atLink]
  simp only [BitVec.sub_eq_add_neg];ac_rfl

theorem drainRegion (a : Invocation os) : a.b.drainCode ∈ a.b.images os.profile := by
  simp [Buffers.images]

theorem drainSize (a : Invocation os) : (4 * Quic.ConnDrain.ARM64.words.length) ≤ a.b.drainCode.size := by
  change (4 * Quic.ConnDrain.ARM64.words.length) ≤ 96
  decide +kernel

theorem drainExtent (e : Loaded load a) :
    a.b.drain.toNat + (4 * Quic.ConnDrain.ARM64.words.length) ≤ 2^64 := by
  exact Nat.le_trans (Nat.add_le_add_left (drainSize a) _) (e.geometry.executable (drainRegion a))

theorem timerRegion (a : Invocation os) : a.b.timerCode ∈ a.b.images os.profile := by
  simp [Buffers.images]

theorem timerSize (a : Invocation os) : (4 * Quic.CloseTimer.ARM64.words.length) ≤ a.b.timerCode.size := by
  change (4 * Quic.CloseTimer.ARM64.words.length) ≤ 144
  decide +kernel

theorem timerExtent (e : Loaded load a) :
    a.b.timer.toNat + (4 * Quic.CloseTimer.ARM64.words.length) ≤ 2^64 := by
  exact Nat.le_trans (Nat.add_le_add_left (timerSize a) _) (e.geometry.executable (timerRegion a))

theorem periodRegion (a : Invocation os) : a.b.periodCode ∈ a.b.images os.profile := by
  simp [Buffers.images]

theorem periodSize (a : Invocation os) : (4 * Quic.PTOPeriodUncapped.ARM64.words.length) ≤ a.b.periodCode.size := by
  change (4 * Quic.PTOPeriodUncapped.ARM64.words.length) ≤ 128
  decide +kernel

theorem periodExtent (e : Loaded load a) :
    a.b.period.toNat + (4 * Quic.PTOPeriodUncapped.ARM64.words.length) ≤ 2^64 := by
  exact Nat.le_trans (Nat.add_le_add_left (periodSize a) _) (e.geometry.executable (periodRegion a))

theorem drainReturn (e : Loaded load a) (h : DrainReady a s) :
    reg s 30 = a.calls.drain.returnPC := by
  rw [← e.located.resume,h.link]
  cases os <;> rfl

theorem drainStack (h : DrainReady a s) :
    s.sp = a.b.childSP os.profile := by
  rw [h.held.sp,frame_eq _ os]
  unfold Buffers.childSP
  rw [show os.profile.stack = 0 by cases os <;> rfl]
  simp

end Quic.FrameClose.ARM64
