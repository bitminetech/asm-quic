import Proofs.QuicStreamCloseARM64Branch

namespace Quic.StreamClose.ARM64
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
open Quic.HeapAlloc.ARM64 (addCarry)
set_option linter.unusedSimpArgs false
variable (c)

theorem loadWord (base : Address) (s : State) (b d : BitVec 5) (o : Address)
    (fst : s.mem.canRead (reg s b + o) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false (.gpr d) (.Offset (.gpr b) o)) s =
      set s d (s.mem.read64 (reg s b + o)) := by
  simp only [reg,State.readReg64,beq_iff_eq] at fst
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.readSized,MemWidth.bytes,State.readReg64,
    fst,State.writeReg,reg,set]

theorem storeWord (base : Address) (s : State) (b d : BitVec 5) (o : Address)
    (fst : s.mem.canWrite (reg s b + o) 8 = true) :
    (program base).evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) o)) s =
      (s.setMem (s.mem.write64 (reg s b + o) (reg s d))).advancePC := by
  simp only [reg,State.readReg64,beq_iff_eq] at fst
  simp [program,Program.evalInst,execInstWithSvc,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.writeSized,MemWidth.bytes,State.readReg64,
    fst,State.writeReg,reg,set]

def found (t : State) := set (tested c t) 10 (c.d.d.b.state + c.d.d.v.answer)
def flags (t : State) := set (found c t) 9 (c.d.flags c.d.d.v.answer)
def marked (t : State) := set (flags c t) 9 (mark (c.d.flags c.d.d.v.answer))
def written (t : State) :=
  ((marked c t).setMem (t.mem.write64 c.d.flagAddr (mark (c.d.flags c.d.d.v.answer)))).advancePC
def changesTrace : List Obs :=
  [(c.d.entry+40,none,none),(c.d.entry+44,some (c.d.flagAddr,8),none),
    (c.d.entry+48,none,none),(c.d.entry+52,none,some (c.d.flagAddr,8))]

theorem addWord (p : Program) (s : State) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      set s d (reg s a + reg s b) := by
  simp [Program.evalInst,execInstWithSvc,execAddSubShift,evalAddSub,shiftVal,shift64,
    State.readReg,State.writeReg,addCarry,set,reg]

theorem writeRun (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) :
    Route c (tested c t) (changesTrace c) (written c t) ∧ (written c t).pc = c.d.entry+56 := by
  have f := Private.kept (after c h)
  have live : t.status = .Running := (show Lookup.ARM64.ABI (invoked c) t from h.run.abi).1
  have pos : (tested c t).pc = c.d.entry+40 := if_neg yes
  have ok : inside c.d.d.b.ram c.d.flagAddr 8 :=
    ⟨(flagsFit c.d yes).1.2.1,(flagsFit c.d yes).1.2.2⟩
  have a : Route c (tested c t) [(c.d.entry+40,none,none)] (found c t) := by
    refine quiet (i := 10) (op := .addSubShift .W64 .ADD (.gpr 10) (.gpr 10) (.gpr 9) .LSL 0)
      (by decide) pos live f (by decide +kernel) rfl ?_
    rw [addWord];rfl
  have p1 : (found c t).pc = c.d.entry+44 := by
    change (tested c t).pc+4 = _;rw [pos,BitVec.add_assoc];rfl
  have b : Route c (found c t) [(c.d.entry+44,some (c.d.flagAddr,8),none)] (flags c t) := by
    refine tick (i := 11) (op := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 48))
      (by decide) p1 live f (by decide +kernel) ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change ((found c t).pc,some (c.d.flagAddr,8),none) = (_ : Obs)
      rw [p1]
    · have rd := f.readable _ _ (c.read c.d.d.b.ram (by simp) _ _ ok)
      rw [loadWord _ (found c t) 10 9 48 rd]
      change set _ 9 (t.mem.read64 c.d.flagAddr) = _
      rw [flagValue c h yes];rfl
    · intro x n e;cases e;exact .inr ⟨yes,rfl,rfl⟩
  have p2 : (flags c t).pc = c.d.entry+48 := by
    change (found c t).pc+4 = _;rw [p1,BitVec.add_assoc];rfl
  have d : Route c (flags c t) [(c.d.entry+48,none,none)] (marked c t) := by
    exact quiet (i := 12) (op := .logicalImm .W64 .ORR (.gpr 9) (.gpr 9) 16)
      (by decide) p2 live f (by decide +kernel) rfl rfl
  have p3 : (marked c t).pc = c.d.entry+52 := by
    change (flags c t).pc+4 = _;rw [p2,BitVec.add_assoc];rfl
  have e : Route c (marked c t) [(c.d.entry+52,none,some (c.d.flagAddr,8))] (written c t) := by
    refine tick (i := 13) (op := .str .X64 (.gpr 9) (.Offset (.gpr 10) 48))
      (by decide) p3 live f (by decide +kernel) ?_ ?_ (fun _ _ bad => by cases bad) ?_
    · change ((marked c t).pc,none,some (c.d.flagAddr,8)) = (_ : Obs)
      rw [p3]
    · have wr := (f.writeable _ _).trans (c.write c.d.d.b.ram (by simp) _ _ ok)
      exact storeWord _ (marked c t) 10 9 48 wr
    · intro x n eq;cases eq;exact .inr ⟨yes,rfl,rfl⟩
  refine ⟨.cons a (.cons b (.cons d e)),?_⟩
  change (marked c t).pc + 4 = _
  rw [p3,BitVec.add_assoc];rfl

end Quic.StreamClose.ARM64
