import Proofs.QuicStateSizeARM64Save

namespace Quic.StateSize.ARM64

open Arm64 hiding TraceEvent
open Quic.Baseline (Address Region Equal)
open Quic.Put24.Contract (Load Profile Event)
open Quic.Layout.ARM64 (OS configPtr extentPtr outputPtr byteAt)
open Quic.Layout.Registered (Observation)
open Quic.StateSize.Registered
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.CloseTimer.ARM64 (word_roundtrip write64_readOutside write64_canRead)
open Quic.ShellInit.ARM64 (saveBase saved slot saveWords savePre save readPair readLast alignedMask saveAligned atSite)
open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
private theorem deterministic {prog} {target : Address} {s t u : State} {es fs}
    (left : Fetched prog s es t) (right : Fetched prog s fs u)
    (lp : t.pc = target) (rp : u.pc = target)
    (li : ∀ e ∈ es, e.1 ≠ target) (ri : ∀ e ∈ fs, e.1 ≠ target) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => exact False.elim (ri _ List.mem_cons_self lp)
  | next _ f _ ih =>
    cases right with
    | done => exact False.elim (li _ List.mem_cons_self rp)
    | next _ g tail =>
      cases f.symm.trans g
      obtain ⟨eq,h⟩ := ih tail lp rp (fun e h => li e (List.mem_cons_of_mem _ h))
        (fun e h => ri e (List.mem_cons_of_mem _ h))
      exact ⟨congrArg (List.cons _) eq,h⟩


theorem Segment.unique {prog s dest tr t tr' t'}
    (a : Segment prog s dest tr t) (b : Segment prog s dest tr' t') : tr = tr' ∧ t = t' := by
  rcases a with ⟨es,p,pc,safe,rfl⟩
  rcases b with ⟨fs,q,qc,away,rfl⟩
  obtain ⟨rfl,rfl⟩ := deterministic p q pc qc safe away
  exact ⟨rfl,rfl⟩

private theorem addImm (p : Program) (s : State) (dst src : Reg) (imm : BitVec 12) :
    p.evalInst (.addSubImm .W64 .ADD dst src imm false) s =
      (s.writeReg64 dst (s.readReg64 src + imm.zeroExtend 64)).advancePC := by
  change (s.writeReg64 dst (AddWithCarry64 (s.readReg64 src) (imm.zeroExtend 64) false).1).advancePC = _
  have h : (AddWithCarry64 (s.readReg64 src) (imm.zeroExtend 64) false).1 =
      s.readReg64 src + imm.zeroExtend 64 := by
    simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]
  rw [h]

private theorem copyReg (p : Program) (s : State) (dst src : Reg) :
    p.evalInst (.logicalShift .W64 .ORR dst .xzr src .LSL 0) s =
      (s.writeReg64 dst (s.readReg64 src)).advancePC := by
  change (s.writeReg64 dst (0 ||| (s.readReg64 src <<< 0))).advancePC = _
  simp

theorem subValue (a b : Address) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65), Nat.add_comm, BitVec.toNat_not,
    BitVec.toNat_sub]
  omega

theorem store64 (prog : Program) (s : State) (d b : BitVec 5) (off : Address)
    (allowed : s.mem.canWrite (s.readReg64 (.gpr b) + off) 8 = true) :
    prog.evalInst (.str .X64 (.gpr d) (.Offset (.gpr b) off)) s =
      (s.setMem (s.mem.write64 (s.readReg64 (.gpr b) + off) (s.readReg64 (.gpr d)))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execStr, evalAddrMode, checkAddrSPAligned,
    checkRegSPAligned, AddrMode.baseReg, Memory.writeSized, allowed]


def extents (s : State) := ((saveWords s 12).write64 (work s) 192).write64 (work s + 8) 32
def put (s : State) (i : Nat) (value pc : Address) := (s.writeReg64 (.gpr (BitVec.ofNat 5 i)) value).setPC pc

def a7 (b : Address) (s : State) := enter b s 7
def a8 (b : Address) (s : State) := ((a7 b s).writeReg64 .sp (work s)).setPC (atSite b 8)
def a9 (b : Address) (s : State) := put (a8 b s) 19 (extentPtr s) (atSite b 9)
def a10 (b : Address) (s : State) := put (a9 b s) 1 (work s) (atSite b 10)
def a11 (b : Address) (s : State) := put (a10 b s) 2 (work s+16) (atSite b 11)
def a12 (b : Address) (s : State) := put (a11 b s) 9 192 (atSite b 12)
def a13 (b : Address) (s : State) :=
  ((a12 b s).setMem ((saveWords s 12).write64 (work s) 192)).setPC (atSite b 13)
def a14 (b : Address) (s : State) := put (a13 b s) 9 32 (atSite b 14)
def a15 (b : Address) (s : State) := ((a14 b s).setMem (extents s)).setPC (atSite b 15)
def child (b : Address) (s : State) := put (a15 b s) 30 (b+64) (b-400)

theorem frame13 {os b s} (e : Start os b s) :
    MemoryFrame (scratch s).Contains s.mem ((saveWords s 12).write64 (work s) 192) := by
  refine (stored e 12 (by decide)).safe.trans (.word _ _ _ ?_)
  simpa using e.inScratch (d := 0) (by decide)

theorem frame15 {os b s} (e : Start os b s) :
    MemoryFrame (scratch s).Contains s.mem (extents s) :=
  (frame13 e).trans (.word _ _ _ (e.inScratch (d := 8) (by decide)))

def setupTrace (b : Address) (s : State) : List TraceEvent :=
  [(atSite b 7,none,none),(atSite b 8,none,none),(atSite b 9,none,none),
   (atSite b 10,none,none),(atSite b 11,none,none),(atSite b 12,none,some (work s,8)),
   (atSite b 13,none,none),(atSite b 14,none,some (work s+8,8)),(atSite b 15,none,none)]

theorem setup {os b s} (e : Start os b s) :
    Fetched (program os b) s (preTrace b s ++ setupTrace b s) (child b s) := by
  have f := (stored e 12 (by decide)).safe
  have adv (i : Nat) : atSite b i + 4 = atSite b (i+1) := by
    unfold atSite
    rw [BitVec.add_assoc,show (4 : Address) = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add,Nat.mul_succ]
  have p7 : Fetched (program os b) (a7 b s) [(atSite b 7,none,none)] (a8 b s) := by
    refine retired (t := a7 b s) (stepIndex := 7) e f e.running rfl (by simp [words])
      (i := .addSubImm .W64 .SUB .sp .sp 48 false) (by cases os <;> decide +kernel) rfl ?_
    change ((a7 b s).writeReg64 .sp (AddWithCarry64 (saveBase s) (~~~(48#64)) true).1).setPC
      (atSite b 7 + 4) = _
    rw [subValue,adv,save_eq,show (48 : Address) = 48#64 from rfl,BitVec.add_sub_cancel]; rfl
  have p8 : Fetched (program os b) (a8 b s) [(atSite b 8,none,none)] (a9 b s) := by
    refine retired (t := a8 b s) (stepIndex := 8) e f e.running rfl (by simp [words])
      (i := .logicalShift .W64 .ORR (.gpr 19) .xzr .x1 .LSL 0) (by cases os <;> decide +kernel) rfl ?_
    rw [copyReg]; change put (a8 b s) 19 (extentPtr s) (atSite b 8 + 4) = _
    rw [adv]; rfl
  have p9 : Fetched (program os b) (a9 b s) [(atSite b 9,none,none)] (a10 b s) := by
    refine retired (t := a9 b s) (stepIndex := 9) e f e.running rfl (by simp [words])
      (i := .addSubImm .W64 .ADD .x1 .sp 0 false) (by cases os <;> decide +kernel) rfl ?_
    rw [addImm]
    change put (a9 b s) 1 (work s + 0#64) (atSite b 9 + 4) = _
    rw [adv,BitVec.add_zero]; rfl
  have p10 : Fetched (program os b) (a10 b s) [(atSite b 10,none,none)] (a11 b s) := by
    refine retired (t := a10 b s) (stepIndex := 10) e f e.running rfl (by simp [words])
      (i := .addSubImm .W64 .ADD (.gpr 2) .sp 16 false) (by cases os <;> decide +kernel) rfl ?_
    rw [addImm]
    change put (a10 b s) 2 (work s + 16#64) (atSite b 10 + 4) = _
    rw [adv]; rfl
  have p11 : Fetched (program os b) (a11 b s) [(atSite b 11,none,none)] (a12 b s) := by
    refine retired (t := a11 b s) (stepIndex := 11) e f e.running rfl (by simp [words])
      (i := .moveWide .W64 .MOVZ (.gpr 9) 192 0) (by cases os <;> decide +kernel) rfl ?_
    change put (a11 b s) 9 (192#64 <<< (0 : Nat)) (atSite b 11 + 4) = _
    rw [adv,BitVec.shiftLeft_zero]; rfl
  have p12 : Fetched (program os b) (a12 b s) [(atSite b 12,none,some (work s,8))] (a13 b s) := by
    refine retired (t := a12 b s) (stepIndex := 12) e f e.running rfl (by simp [words])
      (i := .str .X64 (.gpr 9) (.Offset .x1 0)) (by cases os <;> decide +kernel) ?_ ?_
    · change (atSite b 12,none,some (work s + 0#64,8)) = _; rw [BitVec.add_zero]
    · have grant : (a12 b s).mem.canWrite ((a12 b s).readReg64 .x1 + 0) 8 = true :=
        (f.writeable _ _).trans (e.workWrite 0 8 (by decide))
      rw [store64 _ _ _ _ _ grant]
      change ((a12 b s).setMem ((a12 b s).mem.write64 (work s + 0#64) 192)).setPC
        (atSite b 12 + 4) = _
      rw [adv,BitVec.add_zero]; rfl
  have p13 : Fetched (program os b) (a13 b s) [(atSite b 13,none,none)] (a14 b s) := by
    refine retired (t := a13 b s) (stepIndex := 13) e (frame13 e) e.running rfl (by simp [words])
      (i := .moveWide .W64 .MOVZ (.gpr 9) 32 0) (by cases os <;> decide +kernel) rfl ?_
    change put (a13 b s) 9 (32#64 <<< (0 : Nat)) (atSite b 13 + 4) = _
    rw [adv,BitVec.shiftLeft_zero]; rfl
  have p14 : Fetched (program os b) (a14 b s) [(atSite b 14,none,some (work s+8,8))] (a15 b s) := by
    refine retired (t := a14 b s) (stepIndex := 14) e (frame13 e) e.running rfl (by simp [words])
      (i := .str .X64 (.gpr 9) (.Offset .x1 8)) (by cases os <;> decide +kernel) rfl ?_
    have grant : (a14 b s).mem.canWrite ((a14 b s).readReg64 .x1 + 8) 8 = true :=
      ((frame13 e).writeable _ _).trans (e.workWrite 8 8 (by decide))
    rw [store64 _ _ _ _ _ grant]
    change ((a14 b s).setMem ((a14 b s).mem.write64 (work s + 8#64) 32)).setPC
      (atSite b 14 + 4) = _
    rw [adv]; rfl
  have p15 : Fetched (program os b) (a15 b s) [(atSite b 15,none,none)] (child b s) := by
    refine retired (t := a15 b s) (stepIndex := 15) e (frame15 e) e.running rfl (by simp [words])
      (i := .bl (-460)) (by cases os <;> decide +kernel) rfl ?_
    change put (a15 b s) 30 (atSite b 15 + 4) (atSite b 15 + (-460 : Address)) = _
    have eq : atSite b 15 + (-460 : Address) = b-400 := by
      change b+60+(-460 : Address) = b-400; bv_omega
    rw [adv,eq]; rfl
  exact (prologue e).append (p7.append (p8.append (p9.append (p10.append (p11.append (p12.append (p13.append (p14.append (p15)))))))))

end Quic.StateSize.ARM64
