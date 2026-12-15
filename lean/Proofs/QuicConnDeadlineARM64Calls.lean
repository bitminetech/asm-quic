import Proofs.QuicConnDeadlineData
import Proofs.QuicConnDeadlineARM64Issue
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)


theorem timers {pc prior : Address} (k : Flow c s pc prior) :
    c.d.t = c.d.project (s.mem.read64) := by
  refine projection _ _ _ c.timers ?_ c.loans
  exact fun r mem a fit => k.mem.read64 _ (c.loans.immutable mem fit)

theorem call0 {prior : Address} (k : Flow c s (c.d.entry+40) prior) :
    ∃ t, Route c s (block c.d.toArgs 0 ++ c.d.events os.profile 0 c.d.t.now prior) t ∧
      Back c t (c.d.entry+52) (WakeAt.deadline c.d.t.now prior) := by
  have link : c.d.resume os.profile 0 = c.d.entry+52 := by
    cases os <;> change c.d.entry + 48 + 4 = _ <;> rw [BitVec.add_assoc] <;> rfl
  refine issue 0 10 (.gpr 20) 208 (-74080) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (destination c.d 48 (-74080) (by cases os <;> decide +kernel)) link.symm rfl k ?_ ?_
  · have h : s.readReg64 (.gpr 20) = c.d.node := k.node
    rw [h]
    cases os <;> rfl
  · exact congrArg Timers.now (timers k).symm

theorem call1 {prior : Address} (k : Flow c s (c.d.entry+56) prior) :
    ∃ t, Route c s (block c.d.toArgs 1 ++ c.d.events os.profile 1 c.d.t.loss prior) t ∧
      Back c t (c.d.entry+68) (WakeAt.deadline c.d.t.loss prior) := by
  have link : c.d.resume os.profile 1 = c.d.entry+68 := by
    cases os <;> change c.d.entry + 64 + 4 = _ <;> rw [BitVec.add_assoc] <;> rfl
  refine issue 1 14 (.gpr 19) 2304 (-74096) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (destination c.d 64 (-74096) (by cases os <;> decide +kernel)) link.symm rfl k ?_ ?_
  · have h : s.readReg64 (.gpr 19) = c.d.conn := k.conn
    rw [h]
    cases os <;> rfl
  · exact congrArg Timers.loss (timers k).symm

theorem call2 {prior : Address} (k : Flow c s (c.d.entry+68) prior) :
    ∃ t, Route c s (block c.d.toArgs 2 ++ c.d.events os.profile 2 c.d.t.idle prior) t ∧
      Back c t (c.d.entry+80) (WakeAt.deadline c.d.t.idle prior) := by
  have link : c.d.resume os.profile 2 = c.d.entry+80 := by
    cases os <;> change c.d.entry + 76 + 4 = _ <;> rw [BitVec.add_assoc] <;> rfl
  refine issue 2 17 (.gpr 19) 2312 (-74108) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (destination c.d 76 (-74108) (by cases os <;> decide +kernel)) link.symm rfl k ?_ ?_
  · have h : s.readReg64 (.gpr 19) = c.d.conn := k.conn
    rw [h]
    cases os <;> rfl
  · exact congrArg Timers.idle (timers k).symm

theorem call3 {prior : Address} (k : Flow c s (c.d.entry+80) prior) :
    ∃ t, Route c s (block c.d.toArgs 3 ++ c.d.events os.profile 3 c.d.t.close prior) t ∧
      Back c t (c.d.entry+92) (WakeAt.deadline c.d.t.close prior) := by
  have link : c.d.resume os.profile 3 = c.d.entry+92 := by
    cases os <;> change c.d.entry + 88 + 4 = _ <;> rw [BitVec.add_assoc] <;> rfl
  refine issue 3 20 (.gpr 19) 2336 (-74120) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (destination c.d 88 (-74120) (by cases os <;> decide +kernel)) link.symm rfl k ?_ ?_
  · have h : s.readReg64 (.gpr 19) = c.d.conn := k.conn
    rw [h]
    cases os <;> rfl
  · exact congrArg Timers.close (timers k).symm

theorem call4 {prior : Address} (k : Flow c s (c.d.entry+92) prior) :
    ∃ t, Route c s (block c.d.toArgs 4 ++ c.d.events os.profile 4 c.d.t.ping prior) t ∧
      Back c t (c.d.entry+104) (WakeAt.deadline c.d.t.ping prior) := by
  have link : c.d.resume os.profile 4 = c.d.entry+104 := by
    cases os <;> change c.d.entry + 100 + 4 = _ <;> rw [BitVec.add_assoc] <;> rfl
  refine issue 4 23 (.gpr 19) 2344 (-74132) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (destination c.d 100 (-74132) (by cases os <;> decide +kernel)) link.symm rfl k ?_ ?_
  · have h : s.readReg64 (.gpr 19) = c.d.conn := k.conn
    rw [h]
    cases os <;> rfl
  · exact congrArg Timers.ping (timers k).symm

theorem call5 {prior : Address} (k : Flow c s (c.d.entry+104) prior) :
    ∃ t, Route c s (block c.d.toArgs 5 ++ c.d.events os.profile 5 c.d.t.previous prior) t ∧
      Back c t (c.d.entry+116) (WakeAt.deadline c.d.t.previous prior) := by
  have link : c.d.resume os.profile 5 = c.d.entry+116 := by
    cases os <;> change c.d.entry + 112 + 4 = _ <;> rw [BitVec.add_assoc] <;> rfl
  refine issue 5 26 (.gpr 19) 2008 (-74144) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (destination c.d 112 (-74144) (by cases os <;> decide +kernel)) link.symm rfl k ?_ ?_
  · have h : s.readReg64 (.gpr 19) = c.d.conn := k.conn
    rw [h]
    cases os <;> rfl
  · exact congrArg Timers.previous (timers k).symm

theorem call6 {prior : Address} (k : Flow c s (c.d.entry+116) prior) :
    ∃ t, Route c s (block c.d.toArgs 6 ++ c.d.events os.profile 6 c.d.t.ack prior) t ∧
      Back c t (c.d.entry+128) (WakeAt.deadline c.d.t.ack prior) := by
  have link : c.d.resume os.profile 6 = c.d.entry+128 := by
    cases os <;> change c.d.entry + 124 + 4 = _ <;> rw [BitVec.add_assoc] <;> rfl
  refine issue 6 29 (.gpr 19) 1384 (-74156) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (destination c.d 124 (-74156) (by cases os <;> decide +kernel)) link.symm rfl k ?_ ?_
  · have h : s.readReg64 (.gpr 19) = c.d.conn := k.conn
    rw [h]
    cases os <;> rfl
  · exact congrArg Timers.ack (timers k).symm

theorem call7 {prior : Address} (k : Flow c s (c.d.entry+164) prior)
    (computed : s.mem.read64 (c.d.base+48) = c.d.t.handshake) :
    ∃ t, Route c s ((block c.d.toArgs 7).drop 6 ++ c.d.events os.profile 7 c.d.t.handshake prior) t ∧
      Back c t (c.d.entry+176) (WakeAt.deadline c.d.t.handshake prior) := by
  have link : c.d.resume os.profile 7 = c.d.entry+176 := by
    cases os <;> change c.d.entry + 172 + 4 = _ <;> rw [BitVec.add_assoc] <;> rfl
  refine issue 7 41 (.sp) 48 (-74204) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (destination c.d 172 (-74204) (by cases os <;> decide +kernel)) link.symm rfl k ?_ ?_
  · have h : s.readReg64 (.sp) = c.d.base := k.sp
    rw [h]
    cases os <;> rfl
  · cases os <;> exact computed

end Quic.ConnDeadline.ARM64
