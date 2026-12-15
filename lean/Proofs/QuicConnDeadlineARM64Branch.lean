import Proofs.QuicConnFindODCIDARM64Steps
import Proofs.QuicConnDeadlineARM64Setup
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

open Quic.HeapAlloc.ARM64 (compareFlags compareZero)
open Quic.ConnFindODCID.ARM64 (load64 cmpImm)

def testFlags (a : Address) : PState := { n := a.msb, z := a == 0, c := false, v := false }

theorem testImm (base : Address) (s : State) (r : BitVec 5) (mask : Address) :
    (program base).evalInst (.logicalImm .W64 .ANDS .xzr (.gpr r) mask) s =
      (s.setPState (testFlags (s.readReg64 (.gpr r) &&& mask))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execLogicalImm, evalLogical, State.writeReg,
    State.readReg, testFlags, State.writeReg64, RegFile.write, Reg.xzr]

theorem changeFlags {pc prior : Address} (k : Flow c s pc prior) (value next : Address) (f : PState) :
    Flow c ((((set s 9 value).setPState f).advancePC).setPC next) next prior := by
  refine ⟨⟨k.mem,k.live,k.conn,k.node,k.wake,k.vector,k.saved18,?_,k.saved29,k.saved30,
    k.saved19,k.saved20,k.saved21,k.saved22⟩,rfl,k.sp,k.current⟩
  intro i hi n m
  have x : i ≠ 9#5 := by intro e;subst i;contradiction
  simp [State.setPC,State.advancePC,State.setPState,set,State.writeReg64,RegFile.read,RegFile.write,x]
  exact k.high i hi n m

theorem stateCheck {prior : Address} (k : Flow c s (c.d.entry+28) prior) :
    ∃ t, Route c s ((block c.d.toArgs 8).drop 7) t ∧
      Flow c t (if c.d.t.state = 5 then c.d.entry+40 else c.d.entry+56) prior := by
  let a := set s 9 c.d.t.state
  let b := (a.setPState (compareFlags c.d.t.state 5)).advancePC
  let next := if c.d.t.state = 5 then c.d.entry+40 else c.d.entry+56
  have read : s.mem.read64 (c.d.conn+8) = c.d.t.state := congrArg Timers.state (timers k).symm
  have reg19 : s.readReg64 (.gpr 19) = c.d.conn := k.conn
  have fit : inside c.d.connection (c.d.conn+8) 8 :=
    (portion c.loans.conn (i := 8) (n := 8) (by change 8+8 ≤ 2520;decide)).2
  have allow : s.mem.canRead (s.readReg64 (.gpr 19)+8) 8 = true := by
    rw [reg19];exact k.mem.readable _ _ (c.read _ _ (.inl (.inl fit)))
  have x : Route c s [(c.d.entry+28,some (c.d.conn+8,8),none)] a := by
    refine tick (i := 7) (op := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8))
      (by decide) k.pc k.live k.mem (by decide +kernel) ?_ ?_ ?_ (fun _ _ h => by cases h)
    · simp [observe,k.pc] <;> exact reg19
    · refine (load64 _ _ 9 19 8 allow).trans ?_
      change set s 9 (s.mem.read64 (s.readReg64 (.gpr 19)+8)) = _;rw [reg19,read]
    · intro a n eq;cases eq;exact .inl fit
  have pa : a.pc = c.d.entry+32 := by change s.pc+4 = _;rw [k.pc,BitVec.add_assoc];rfl
  have y : Route c a [(c.d.entry+32,none,none)] b := by
    refine quiet (i := 8) (op := .addSubImm .W64 .SUBS .xzr (.gpr 9) 5 false) (by decide) pa k.live k.mem
      (by decide +kernel) rfl ?_
    exact cmpImm _ a 9 5
  have pb : b.pc = c.d.entry+36 := by change a.pc+4 = _;rw [pa,BitVec.add_assoc];rfl
  have z : Route c b [(c.d.entry+36,none,none)] (b.setPC next) := by
    refine quiet (i := 9) (op := .bCond .NE 20) (by decide) pb k.live k.mem
      (by decide +kernel) rfl ?_
    have eq : b.pstate.z = decide (c.d.t.state = 5) := compareZero _ _
    by_cases h : c.d.t.state = 5#64 <;> simp [Program.evalInst,execInstWithSvc,ConditionHolds,eq,h,pb,
      BitVec.add_assoc,next,State.advancePC,State.setPC] <;> rfl
  exact ⟨_,.cons x (.cons y z),changeFlags k _ _ _⟩

theorem handshakeCheck {prior : Address} (k : Back c s (c.d.entry+128) prior) :
    ∃ t, Route c s (block c.d.toArgs 10) t ∧
      Back c t (if c.d.t.flags &&& 16 = 0 then c.d.entry+140 else c.d.entry+176) prior := by
  let a := set s 9 c.d.t.flags
  let b := (a.setPState (testFlags (c.d.t.flags &&& 16))).advancePC
  let next := if c.d.t.flags &&& 16 = 0 then c.d.entry+140 else c.d.entry+176
  have read : s.mem.read64 (c.d.conn+72) = c.d.t.flags := congrArg Timers.flags (timers k.toFlow).symm
  have reg19 : s.readReg64 (.gpr 19) = c.d.conn := k.conn
  have fit : inside c.d.connection (c.d.conn+72) 8 :=
    (portion c.loans.conn (i := 72) (n := 8) (by change 72+8 ≤ 2520;decide)).2
  have allow : s.mem.canRead (s.readReg64 (.gpr 19)+72) 8 = true := by
    rw [reg19];exact k.mem.readable _ _ (c.read _ _ (.inl (.inl fit)))
  have x : Route c s [(c.d.entry+128,some (c.d.conn+72,8),none)] a := by
    refine tick (i := 32) (op := .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 72))
      (by decide) k.pc k.live k.mem (by decide +kernel) ?_ ?_ ?_ (fun _ _ h => by cases h)
    · simp [observe,k.pc] <;> exact reg19
    · refine (load64 _ _ 9 19 72 allow).trans ?_
      change set s 9 (s.mem.read64 (s.readReg64 (.gpr 19)+72)) = _;rw [reg19,read]
    · intro a n eq;cases eq;exact .inl fit
  have pa : a.pc = c.d.entry+132 := by change s.pc+4 = _;rw [k.pc,BitVec.add_assoc];rfl
  have y : Route c a [(c.d.entry+132,none,none)] b := by
    refine quiet (i := 33) (op := .logicalImm .W64 .ANDS .xzr (.gpr 9) 16) (by decide) pa k.live k.mem
      (by decide +kernel) rfl ?_
    exact testImm _ a 9 16
  have pb : b.pc = c.d.entry+136 := by change a.pc+4 = _;rw [pa,BitVec.add_assoc];rfl
  have z : Route c b [(c.d.entry+136,none,none)] (b.setPC next) := by
    refine quiet (i := 34) (op := .bCond .NE 40) (by decide) pb k.live k.mem
      (by decide +kernel) rfl ?_
    have eq : b.pstate.z = decide (c.d.t.flags &&& 16 = 0) := by apply Bool.eq_iff_iff.mpr;change ((c.d.t.flags &&& 16 == 0) = true) ↔ _;simp
    by_cases h : c.d.t.flags &&& 16#64 = 0#64 <;> simp [Program.evalInst,execInstWithSvc,ConditionHolds,eq,h,pb,
      BitVec.add_assoc,next,State.advancePC,State.setPC] <;> rfl
  exact ⟨_,.cons x (.cons y z),⟨changeFlags k.toFlow _ _ _,k.zero⟩⟩

end Quic.ConnDeadline.ARM64
