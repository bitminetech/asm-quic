import Proofs.QuicOnCloseARM64Reason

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

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
variable (c)

open Quic.HeapAlloc.ARM64 (addCarry)
open Quic.StreamDropRx.ARM64 (spAligned_of_mod)

theorem closeDestination : c.d.entry+100+(-33780) = c.d.close.base := by
  rw [closeTarget,← c.d.pc,c.d.l.entryIdentity,c.d.origin]
  cases os <;> simp only [Slot.ARM64.OS.profile,Linked.entry,Linked.transition] <;> bv_omega

theorem closeResume : c.d.close.returnPC = c.d.entry+104 := by
  rw [ConnClose.Linked.Load.returnPC,closeCall]
  cases os <;> change c.d.entry+100+4 = _ <;> rw [BitVec.add_assoc] <;> rfl

def slotArg (s : State) := set s 0 c.d.conn
def clockArg (s : State) := set (slotArg c s) 1 c.d.clock
def requestArg (s : State) := set (clockArg c s) 2 c.d.event
def errorArg (s : State) := set (requestArg c s) 2 c.d.codeWord
def reasonArg (s : State) := set (errorArg c s) 3 (c.d.base+16)
def forward (s : State) := ((reasonArg c s).writeReg64 .lr (c.d.entry+104)).setPC c.d.close.base
def argsTrace : List Obs :=
  [(c.d.entry+80,none,none),(c.d.entry+84,none,none),(c.d.entry+88,some (c.d.base+32,8),none),
    (c.d.entry+92,none,none),(c.d.entry+96,none,none),(c.d.entry+100,none,none)]

theorem argsRun (f : Kept c s) (pc : s.pc = c.d.entry+80) (live : s.status = .Running)
    (sp : s.sp = c.d.base) (conn : reg s 11 = c.d.conn) (state : reg s 10 = c.d.d.b.state)
    (event : s.mem.read64 (c.d.base+32) = c.d.event) :
    Route c s (argsTrace c) (forward c s) := by
  have a : Route c s [(c.d.entry+80,none,none)] (slotArg c s) := by
    refine quiet (i := 20) (op := .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 11) .LSL 0)
      (by decide) pc live f (by decide +kernel) rfl ?_
    rw [moveReg,conn];rfl
  have p1 : (slotArg c s).pc = c.d.entry+84 := by change s.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have b : Route c (slotArg c s) [(c.d.entry+84,none,none)] (clockArg c s) := by
    refine quiet (i := 21) (op := .addSubImm .W64 .ADD (.gpr 1) (.gpr 10) 208 false)
      (by decide) p1 live f (by decide +kernel) rfl ?_
    change set _ 1 (AddWithCarry64 (reg s 10) ((208 : BitVec 12).zeroExtend 64) false).1 = _
    rw [addCarry,state];rfl
  have p2 : (clockArg c s).pc = c.d.entry+88 := by
    change (slotArg c s).pc+4 = _;rw [p1,BitVec.add_assoc];rfl
  have d : Route c (clockArg c s) [(c.d.entry+88,some (c.d.base+32,8),none)] (requestArg c s) := by
    have hit := c.loans.localRead (i := 32) (n := 8) (by cases os <;> decide)
    refine tick (i := 22) (op := .ldr .W64 .X64 false (.gpr 2) (.Offset .sp 32))
      (by decide) p2 live f (by decide +kernel) ?_ ?_ ?_ (fun _ _ h => by cases h)
    · change ((clockArg c s).pc,some (s.sp+32,8),none) = (_ : Obs)
      rw [p2,sp]
    · have align : (clockArg c s).spAligned = true := spAligned_of_mod s (sp.symm ▸ stackAligned c)
      have ok : s.mem.canRead (c.d.base+32) 8 = true := f.readable _ _ (c.read _ (by simp) _ _ hit)
      change (if !(clockArg c s).spAligned then _ else _) = _
      rw [align]
      change (if !(s.mem.canRead (s.sp+32) 8) then _ else set (clockArg c s) 2 (s.mem.read64 (s.sp+32))) = _
      rw [sp,ok,event];rfl
    · intro a w eq;cases eq;exact .inl hit
  have p3 : (requestArg c s).pc = c.d.entry+92 := by
    change (clockArg c s).pc+4 = _;rw [p2,BitVec.add_assoc];rfl
  have e : Route c (requestArg c s) [(c.d.entry+92,none,none)] (errorArg c s) := by
    refine quiet (i := 23) (op := .addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 24 false)
      (by decide) p3 live f (by decide +kernel) rfl ?_
    change set _ 2 (AddWithCarry64 c.d.event ((24 : BitVec 12).zeroExtend 64) false).1 = _
    rw [addCarry];rfl
  have p4 : (errorArg c s).pc = c.d.entry+96 := by
    change (requestArg c s).pc+4 = _;rw [p3,BitVec.add_assoc];rfl
  have g : Route c (errorArg c s) [(c.d.entry+96,none,none)] (reasonArg c s) := by
    refine quiet (i := 24) (op := .addSubImm .W64 .ADD (.gpr 3) .sp 16 false)
      (by decide) p4 live f (by decide +kernel) rfl ?_
    change set _ 3 (AddWithCarry64 s.sp ((16 : BitVec 12).zeroExtend 64) false).1 = _
    rw [addCarry,sp];rfl
  have p5 : (reasonArg c s).pc = c.d.entry+100 := by
    change (errorArg c s).pc+4 = _;rw [p4,BitVec.add_assoc];rfl
  refine .cons a (.cons b (.cons d (.cons e (.cons g (quiet (i := 25) (op := .bl (-33780))
    (by decide) p5 live f (by decide +kernel) rfl ?_)))))
  change ((reasonArg c s).writeReg64 .lr ((reasonArg c s).pc+4)).setPC ((reasonArg c s).pc+(-33780)) = _
  rw [p5,closeDestination,BitVec.add_assoc];rfl

end Quic.OnClose.ARM64
