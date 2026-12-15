import Proofs.QuicOnCloseARM64State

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
open Quic.HeapAlloc.ARM64 (addCarry)
set_option linter.unusedSimpArgs false
variable (c)

open Quic.HeapAlloc.ARM64 (compareFlags compareCarry)
def found (t : State) := set (tested c t) 11 c.d.conn
def lifecycle (t : State) := set (found c t) 9 c.d.selected.state
def compared (t : State) :=
  ((lifecycle c t).setPState (compareFlags c.d.selected.state 3)).advancePC
def gatePC := if c.d.selected.state.toNat < 3 then c.d.entry+60 else c.d.entry+104
def gated (t : State) := (compared c t).setPC (gatePC c)
def gateTrace : List Obs := [(c.d.entry+44,none,none),(c.d.entry+48,some (c.d.conn+8,8),none),
  (c.d.entry+52,none,none),(c.d.entry+56,none,none)]

theorem addWord (p : Program) (s : State) (d a b : BitVec 5) :
    p.evalInst (.addSubShift .W64 .ADD (.gpr d) (.gpr a) (.gpr b) .LSL 0) s =
      set s d (reg s a + reg s b) := by
  simp [Program.evalInst,execInstWithSvc,execAddSubShift,evalAddSub,shiftVal,shift64,
    State.readReg,State.writeReg,addCarry,set,reg]

theorem gateRun (h : Back c t es) (yes : c.d.d.v.answer ≠ 0) :
    Route c (tested c t) (gateTrace c) (gated c t) := by
  have f := Private.kept (after c h)
  have live : t.status = .Running := (show Lookup.ARM64.ABI (invoked c) t from h.run.abi).1
  have pos : (tested c t).pc = c.d.entry+44 := if_neg yes
  have ok : inside c.d.d.b.ram (c.d.conn+8) 8 :=
    ⟨(stateFit c yes).2.1,(stateFit c yes).2.2⟩
  have a : Route c (tested c t) [(c.d.entry+44,none,none)] (found c t) := by
    refine quiet (i := 11) (op := .addSubShift .W64 .ADD (.gpr 11) (.gpr 10) (.gpr 9) .LSL 0)
      (by decide) pos live f (by decide +kernel) rfl ?_
    rw [addWord];rfl
  have p1 : (found c t).pc = c.d.entry+48 := by
    change (tested c t).pc+4 = _;rw [pos,BitVec.add_assoc];rfl
  have b : Route c (found c t) [(c.d.entry+48,some (c.d.conn+8,8),none)] (lifecycle c t) := by
    refine tick (i := 12) (op := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 11) 8))
      (by decide) p1 live f (by decide +kernel) ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · change ((found c t).pc,some (c.d.conn+8,8),none) = (_ : Obs)
      rw [p1]
    · have rd := f.readable _ _ (c.read c.d.d.b.ram (by simp) _ _ ok)
      rw [loadWord _ (found c t) 11 9 8 rd]
      change set _ 9 (t.mem.read64 (c.d.conn+8)) = _
      rw [stateValue c h yes];rfl
    · intro x n e;cases e;exact .inr ⟨yes,.inr rfl,rfl⟩
  have p2 : (lifecycle c t).pc = c.d.entry+52 := by
    change (found c t).pc+4 = _;rw [p1,BitVec.add_assoc];rfl
  have d : Route c (lifecycle c t) [(c.d.entry+52,none,none)] (compared c t) :=
    quiet (i := 13) (op := .addSubImm .W64 .SUBS .xzr (.gpr 9) 3 false)
      (by decide) p2 live f (by decide +kernel) rfl rfl
  have p3 : (compared c t).pc = c.d.entry+56 := by
    change (lifecycle c t).pc+4 = _;rw [p2,BitVec.add_assoc];rfl
  refine .cons a (.cons b (.cons d (quiet (i := 14) (op := .bCond .CS 48)
    (by decide) p3 live f (by decide +kernel) rfl ?_)))
  change (if (compareFlags c.d.selected.state 3).c then (compared c t).setPC ((compared c t).pc+48)
    else (compared c t).setPC ((compared c t).pc+4)) = _
  rw [compareCarry,p3]
  simp only [decide_eq_true_eq,BitVec.add_assoc,gated,gatePC]
  change (if 3 ≤ c.d.selected.state.toNat then _ else _) = _
  split <;> split <;> first | rfl | omega

end Quic.OnClose.ARM64
