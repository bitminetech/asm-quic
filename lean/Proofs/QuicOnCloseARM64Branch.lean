import Proofs.QuicOnCloseARM64Reload

namespace Quic.OnClose.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame spAligned_of_mod)
open Quic.Lookup.ARM64 (reg)
variable (c)

def splitPC := if c.d.d.v.answer = 0 then c.d.entry+104 else c.d.entry+44
def pair (t : State) :=
  ((t.writeReg64 (.gpr 9) c.d.d.v.answer).writeReg64 (.gpr 10) c.d.d.b.state).advancePC
def tested (t : State) := (pair c t).setPC (splitPC c)
def testTrace : List Obs := [(c.d.entry+36,some (c.d.base+16,16),none),(c.d.entry+40,none,none)]

theorem testRun (h : Back c t es) : Route c t (testTrace c) (tested c t) := by
  have abi : Lookup.ARM64.ABI (invoked c) t := h.run.abi
  have pc : t.pc = c.d.entry+36 := abi.2.1.trans (linkEq c)
  have sp : t.sp = c.d.base := abi.2.2.1
  have f := Private.kept (after c h)
  have sz : ownSize os.profile = 48 := by cases os <;> rfl
  have lo : t.mem.canRead (c.d.base+16) 8 = true :=
    f.readable _ _ (c.read _ (by simp) _ _ (c.loans.localRead (i := 16) (by omega)))
  have hi : t.mem.canRead (c.d.base+24) 8 = true :=
    f.readable _ _ (c.read _ (by simp) _ _ (c.loans.localRead (i := 24) (by omega)))
  have first : Route c t [(c.d.entry+36,some (c.d.base+16,16),none)] (pair c t) := by
    refine tick (i := 9) (op := .ldp .W64 false (.gpr 9) (.gpr 10) (.Offset .sp 16))
      (by decide) pc abi.1 f (by decide +kernel) ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change (t.pc,some (t.sp+16,16),none) = (_ : Obs)
      rw [pc,sp]
    · have align : t.spAligned = true := spAligned_of_mod t (sp.symm ▸ stackAligned c)
      have pos : c.d.base + 16 + 8 = c.d.base + 24 := by rw [BitVec.add_assoc];rfl
      change (if !t.spAligned then _ else _) = _
      rw [align]
      change (if !(t.mem.canRead (t.sp+16) 8 && t.mem.canRead (t.sp+16+8) 8) then _ else
        ((t.writeReg64 (.gpr 9) (t.mem.read64 (t.sp+16))).writeReg64 (.gpr 10)
          (t.mem.read64 (t.sp+16+8))).advancePC) = _
      rw [sp,pos,lo,hi,resultWord c h,(reloaded c h).2.2.1]
      rfl
    · intro a w e
      cases e
      exact .inl (c.loans.localRead (i := 16) (by omega))
  have pc' : (pair c t).pc = c.d.entry+40 := by
    change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  refine .cons first (quiet (i := 10) (op := .cbz .W64 false (.gpr 9) 64)
    (by decide) pc' abi.1 f (by decide +kernel) rfl ?_)
  change (if c.d.d.v.answer == 0 then (pair c t).setPC ((pair c t).pc+64)
    else (pair c t).setPC ((pair c t).pc+4)) = _
  simp only [beq_iff_eq,pc',BitVec.add_assoc,tested,splitPC]
  split <;> rfl

end Quic.OnClose.ARM64
