import Proofs.QuicConnDeadlineData
import Proofs.QuicConnDeadlineX86_64Issue
import Proofs.QuicConnDeadlineGrants
namespace Quic.ConnDeadline.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)


theorem timers {pc prior : Address} (k : Flow c s pc prior) :
    c.d.t = c.d.project (s.mem.readSize .q) := by
  refine projection _ _ _ c.timers ?_ c.loans
  exact fun r mem a fit => k.mem.read64 _ (c.loans.immutable mem fit)

theorem call0 {prior : Address} (k : Flow c s (c.d.entry+24) prior) :
    ∃ t, Route c s (block c.d.toArgs 0 ++ c.d.events os.profile 0 c.d.t.now prior) t ∧
      Back c t (c.d.entry+39) (WakeAt.deadline c.d.t.now prior) := by
  have link : c.d.resume os.profile 0 = c.d.entry+39 := by
    cases os <;> change c.d.entry + 34 + 5 = _ <;> rw [BitVec.add_assoc] <;> rfl
  rw [← link]
  refine issue 0 9 {base := some .rbp, disp := 208} 7 (-74919) (by decide)
    rfl rfl rfl rfl rfl ?_ ?_ rfl k rfl ?_ ?_ (savedInput c.loans _ (by cases os <;> rfl))
  · rw [link]; exact destination c.d 39 (-74919) (by cases os <;> decide +kernel)
  · rw [link];change c.d.entry + 34 + 5 = _;rw [BitVec.add_assoc];rfl
  · simp [Ea.offset,Regs.get,k.node,Args.candidate] <;> first | rfl | cases os <;> rfl
  · exact congrArg Timers.now (timers k).symm

theorem call1 {prior : Address} (k : Flow c s (c.d.entry+44) prior) :
    ∃ t, Route c s (block c.d.toArgs 1 ++ c.d.events os.profile 1 c.d.t.loss prior) t ∧
      Back c t (c.d.entry+59) (WakeAt.deadline c.d.t.loss prior) := by
  have link : c.d.resume os.profile 1 = c.d.entry+59 := by
    cases os <;> change c.d.entry + 54 + 5 = _ <;> rw [BitVec.add_assoc] <;> rfl
  rw [← link]
  refine issue 1 13 {base := some .rbx, disp := 2304} 7 (-74939) (by decide)
    rfl rfl rfl rfl rfl ?_ ?_ rfl k rfl ?_ ?_ (savedInput c.loans _ (by cases os <;> rfl))
  · rw [link]; exact destination c.d 59 (-74939) (by cases os <;> decide +kernel)
  · rw [link];change c.d.entry + 54 + 5 = _;rw [BitVec.add_assoc];rfl
  · simp [Ea.offset,Regs.get,k.conn,Args.candidate] <;> first | rfl | cases os <;> rfl
  · exact congrArg Timers.loss (timers k).symm

theorem call2 {prior : Address} (k : Flow c s (c.d.entry+59) prior) :
    ∃ t, Route c s (block c.d.toArgs 2 ++ c.d.events os.profile 2 c.d.t.idle prior) t ∧
      Back c t (c.d.entry+74) (WakeAt.deadline c.d.t.idle prior) := by
  have link : c.d.resume os.profile 2 = c.d.entry+74 := by
    cases os <;> change c.d.entry + 69 + 5 = _ <;> rw [BitVec.add_assoc] <;> rfl
  rw [← link]
  refine issue 2 16 {base := some .rbx, disp := 2312} 7 (-74954) (by decide)
    rfl rfl rfl rfl rfl ?_ ?_ rfl k rfl ?_ ?_ (savedInput c.loans _ (by cases os <;> rfl))
  · rw [link]; exact destination c.d 74 (-74954) (by cases os <;> decide +kernel)
  · rw [link];change c.d.entry + 69 + 5 = _;rw [BitVec.add_assoc];rfl
  · simp [Ea.offset,Regs.get,k.conn,Args.candidate] <;> first | rfl | cases os <;> rfl
  · exact congrArg Timers.idle (timers k).symm

theorem call3 {prior : Address} (k : Flow c s (c.d.entry+74) prior) :
    ∃ t, Route c s (block c.d.toArgs 3 ++ c.d.events os.profile 3 c.d.t.close prior) t ∧
      Back c t (c.d.entry+89) (WakeAt.deadline c.d.t.close prior) := by
  have link : c.d.resume os.profile 3 = c.d.entry+89 := by
    cases os <;> change c.d.entry + 84 + 5 = _ <;> rw [BitVec.add_assoc] <;> rfl
  rw [← link]
  refine issue 3 19 {base := some .rbx, disp := 2336} 7 (-74969) (by decide)
    rfl rfl rfl rfl rfl ?_ ?_ rfl k rfl ?_ ?_ (savedInput c.loans _ (by cases os <;> rfl))
  · rw [link]; exact destination c.d 89 (-74969) (by cases os <;> decide +kernel)
  · rw [link];change c.d.entry + 84 + 5 = _;rw [BitVec.add_assoc];rfl
  · simp [Ea.offset,Regs.get,k.conn,Args.candidate] <;> first | rfl | cases os <;> rfl
  · exact congrArg Timers.close (timers k).symm

theorem call4 {prior : Address} (k : Flow c s (c.d.entry+89) prior) :
    ∃ t, Route c s (block c.d.toArgs 4 ++ c.d.events os.profile 4 c.d.t.ping prior) t ∧
      Back c t (c.d.entry+104) (WakeAt.deadline c.d.t.ping prior) := by
  have link : c.d.resume os.profile 4 = c.d.entry+104 := by
    cases os <;> change c.d.entry + 99 + 5 = _ <;> rw [BitVec.add_assoc] <;> rfl
  rw [← link]
  refine issue 4 22 {base := some .rbx, disp := 2344} 7 (-74984) (by decide)
    rfl rfl rfl rfl rfl ?_ ?_ rfl k rfl ?_ ?_ (savedInput c.loans _ (by cases os <;> rfl))
  · rw [link]; exact destination c.d 104 (-74984) (by cases os <;> decide +kernel)
  · rw [link];change c.d.entry + 99 + 5 = _;rw [BitVec.add_assoc];rfl
  · simp [Ea.offset,Regs.get,k.conn,Args.candidate] <;> first | rfl | cases os <;> rfl
  · exact congrArg Timers.ping (timers k).symm

theorem call5 {prior : Address} (k : Flow c s (c.d.entry+104) prior) :
    ∃ t, Route c s (block c.d.toArgs 5 ++ c.d.events os.profile 5 c.d.t.previous prior) t ∧
      Back c t (c.d.entry+119) (WakeAt.deadline c.d.t.previous prior) := by
  have link : c.d.resume os.profile 5 = c.d.entry+119 := by
    cases os <;> change c.d.entry + 114 + 5 = _ <;> rw [BitVec.add_assoc] <;> rfl
  rw [← link]
  refine issue 5 25 {base := some .rbx, disp := 2008} 7 (-74999) (by decide)
    rfl rfl rfl rfl rfl ?_ ?_ rfl k rfl ?_ ?_ (savedInput c.loans _ (by cases os <;> rfl))
  · rw [link]; exact destination c.d 119 (-74999) (by cases os <;> decide +kernel)
  · rw [link];change c.d.entry + 114 + 5 = _;rw [BitVec.add_assoc];rfl
  · simp [Ea.offset,Regs.get,k.conn,Args.candidate] <;> first | rfl | cases os <;> rfl
  · exact congrArg Timers.previous (timers k).symm

theorem call6 {prior : Address} (k : Flow c s (c.d.entry+119) prior) :
    ∃ t, Route c s (block c.d.toArgs 6 ++ c.d.events os.profile 6 c.d.t.ack prior) t ∧
      Back c t (c.d.entry+134) (WakeAt.deadline c.d.t.ack prior) := by
  have link : c.d.resume os.profile 6 = c.d.entry+134 := by
    cases os <;> change c.d.entry + 129 + 5 = _ <;> rw [BitVec.add_assoc] <;> rfl
  rw [← link]
  refine issue 6 28 {base := some .rbx, disp := 1384} 7 (-75014) (by decide)
    rfl rfl rfl rfl rfl ?_ ?_ rfl k rfl ?_ ?_ (savedInput c.loans _ (by cases os <;> rfl))
  · rw [link]; exact destination c.d 134 (-75014) (by cases os <;> decide +kernel)
  · rw [link];change c.d.entry + 129 + 5 = _;rw [BitVec.add_assoc];rfl
  · simp [Ea.offset,Regs.get,k.conn,Args.candidate] <;> first | rfl | cases os <;> rfl
  · exact congrArg Timers.ack (timers k).symm

theorem call7 {prior : Address} (k : Flow c s (c.d.entry+166) prior)
    (computed : s.mem.readSize .q (c.d.base+8) = c.d.t.handshake) :
    ∃ t, Route c s ((block c.d.toArgs 7).drop 4 ++ c.d.events os.profile 7 c.d.t.handshake prior) t ∧
      Back c t (c.d.entry+178) (WakeAt.deadline c.d.t.handshake prior) := by
  have link : c.d.resume os.profile 7 = c.d.entry+178 := by
    cases os <;> change c.d.entry + 173 + 5 = _ <;> rw [BitVec.add_assoc] <;> rfl
  rw [← link]
  refine issue 7 37 {base := some .rsp} 4 (-75058) (by decide)
    rfl rfl rfl rfl rfl ?_ ?_ rfl k rfl ?_ ?_ (savedInput c.loans _ (by cases os <;> rfl))
  · rw [link]; exact destination c.d 178 (-75058) (by cases os <;> decide +kernel)
  · rw [link];change c.d.entry + 173 + 5 = _;rw [BitVec.add_assoc];rfl
  · simp [Ea.offset,Regs.get,k.sp,Args.candidate,atByte,tempOffset] <;> first | rfl | cases os <;> rfl
  · cases os <;> exact computed

end Quic.ConnDeadline.X86_64
