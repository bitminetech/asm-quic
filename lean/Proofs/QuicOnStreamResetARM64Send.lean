import Proofs.QuicOnStreamResetARM64Branch
import Proofs.QuicOnStreamResetARM64Dispatch

namespace Quic.OnStreamReset.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame spAligned_of_mod)
open Quic.Lookup.ARM64 (reg)
variable (c)

open Quic.HeapAlloc.ARM64 (addCarry)
set_option linter.unusedSimpArgs false

theorem resetTarget : c.d.entry + 60 + 20 = c.d.reset.actualEntry := by
  rw [c.d.reset.entryIdentity,c.d.resetOrigin,c.d.resetSlide,← c.d.pc,c.d.l.entryIdentity,c.d.origin]
  cases os <;> simp only [Slot.ARM64.OS.profile,Linked.entry,Linked.cleanup] <;> bv_omega

theorem resetLink : c.d.buffers.ret = c.d.entry + 64 := by
  change atByte c.d.reset.actualCall os.profile.callLength = _
  rw [resetCall]
  cases os <;> change c.d.entry+60+4 = _ <;> rw [BitVec.add_assoc] <;> rfl

theorem resetStack : c.d.buffers.sp = c.d.base := by
  cases os <;> exact BitVec.sub_zero _

def argState (t : State) := set (tested c t) 0 c.d.d.b.state
def argOffset (t : State) := set (argState c t) 1 (c.d.base+16)
def argEvent (t : State) := set (argOffset c t) 2 c.d.event
def argError (t : State) := set (argEvent c t) 2 (c.d.event+24)
def send (t : State) := ((argError c t).writeReg64 .lr (c.d.entry+64)).setPC c.d.reset.actualEntry
def sendTrace : List Obs := [(c.d.entry+44,some (c.d.base+24,8),none),(c.d.entry+48,none,none),
  (c.d.entry+52,some (c.d.base+32,8),none),(c.d.entry+56,none,none),(c.d.entry+60,none,none)]

theorem fetchStack {i j : Nat} {r : BitVec 5} {off v : Address} (hi : i < words.length)
    (pc : s.pc = address c.d.entry i) (live : s.status = .Running)
    (f : Kept c s) (sp : s.sp = c.d.base)
    (op : instruction i = .ldr .W64 .X64 false (.gpr r) (.Offset .sp off))
    (idx : off = BitVec.ofNat 64 j) (fit : j+8 ≤ ownSize os.profile)
    (word : s.mem.read64 (c.d.base+off) = v) :
    Route c s [(address c.d.entry i,some (c.d.base+off,8),none)] (set s r v) := by
  have slot := c.loans.localRead fit
  unfold atByte at slot
  rw [← idx] at slot
  have read := f.readable _ _ (c.read c.d.stack (by simp) _ _ slot)
  refine tick hi pc live f op ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · change (s.pc,some (s.sp+off,8),none) = (_ : Obs)
    rw [pc,sp]
  · have align := spAligned_of_mod s (sp.symm ▸ stackAligned c)
    change (if !s.spAligned then _ else _) = _
    rw [align]
    change (if !(s.mem.canRead (s.sp+off) 8) then _ else
      (s.writeReg64 (.gpr r) (s.mem.read64 (s.sp+off))).advancePC) = _
    rw [sp,read,word];rfl
  · intro a w e;cases e;exact .inl slot

theorem sendRun (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) :
    Route c (tested c t) (sendTrace c) (send c t) ∧ Arrival c.d (send c t) := by
  have abi : Lookup.ARM64.ABI (invoked c) t := h.run.abi
  have sp : t.sp = c.d.base := abi.2.2.1
  have f := Private.kept (after c h)
  have atTest : (tested c t).pc = c.d.entry+44 := by change splitPC c = _;rw [splitPC,if_neg yes]
  have a := fetchStack c (s := tested c t) (i := 11) (r := 0) (off := 24) (j := 24)
    (by decide) atTest abi.1 f sp (by decide +kernel) rfl (by cases os <;> decide) (reloaded c h).2.2.1
  have pc1 : (argState c t).pc = c.d.entry+48 := by
    change (tested c t).pc+4 = _; rw [atTest,BitVec.add_assoc];rfl
  have b : Route c (argState c t) [(c.d.entry+48,none,none)] (argOffset c t) := by
    refine quiet (i := 12) (op := .addSubImm .W64 .ADD (.gpr 1) .sp 16 false)
      (by decide) pc1 abi.1 f (by decide +kernel) rfl ?_
    change set _ 1 (AddWithCarry64 t.sp ((16 : BitVec 12).zeroExtend 64) false).1 = _
    rw [sp,addCarry];rfl
  have pc2 : (argOffset c t).pc = c.d.entry+52 := by
    change (argState c t).pc+4 = _;rw [pc1,BitVec.add_assoc];rfl
  have d := fetchStack c (s := argOffset c t) (i := 13) (r := 2) (off := 32) (j := 32)
    (by decide) pc2 abi.1 f sp (by decide +kernel) rfl (by cases os <;> decide) (reloaded c h).2.2.2
  have pc3 : (argEvent c t).pc = c.d.entry+56 := by
    change (argOffset c t).pc+4 = _;rw [pc2,BitVec.add_assoc];rfl
  have e : Route c (argEvent c t) [(c.d.entry+56,none,none)] (argError c t) := by
    refine quiet (i := 14) (op := .addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 24 false)
      (by decide) pc3 abi.1 f (by decide +kernel) rfl ?_
    change set _ 2 (AddWithCarry64 c.d.event ((24 : BitVec 12).zeroExtend 64) false).1 = _
    rw [addCarry];rfl
  have pc4 : (argError c t).pc = c.d.entry+60 := by
    change (argEvent c t).pc+4 = _;rw [pc3,BitVec.add_assoc];rfl
  have g : Route c (argError c t) [(c.d.entry+60,none,none)] (send c t) := by
    refine quiet (i := 15) (op := .bl 20) (by decide) pc4 abi.1 f (by decide +kernel) rfl ?_
    change ((argError c t).writeReg64 .lr ((argError c t).pc+4)).setPC ((argError c t).pc+20) = _
    rw [pc4,resetTarget,BitVec.add_assoc];rfl
  refine ⟨.cons a (.cons b (.cons d (.cons e g))),rfl,sp.trans (resetStack c).symm,rfl,
    (outputEq c).symm,rfl,abi.1,(resetLink c).symm,?_,?_⟩
  · change t.sp.toNat % 16 = 0
    rw [sp];exact stackAligned c
  · exact c.services _ (after c h).perm (after c h).outside

end Quic.OnStreamReset.ARM64
