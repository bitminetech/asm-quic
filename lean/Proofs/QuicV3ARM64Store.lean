import Proofs.QuicV3ARM64Put

namespace Quic.V3.ARM64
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
open Quic.Lookup.ARM64 (header reg)

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

open Quic.Vget.ARM64 (compareFlags)

theorem store (h : Copying c s vs k i (width c i - 1)) :
    ∃ t, Route c s ((blocks c.d.a).store (2-k)) t ∧
      Ready c t (vs ++ [field (model os) c i]) k (i+width c i) := by
  obtain ⟨q,path,g,pcopy,pc⟩ := complete h
  have len := g.len
  have small : k ≤ 2 := by omega
  have count : vs.length = 2-k := by omega
  let v := field (model os) c i
  let u := stored c q vs.length v
  obtain ⟨one,gu,pu⟩ := putField g.toLive (by omega) pc g.output pcopy
  change u.pc = atByte c.d.a.entry 88 at pu
  have len' : (vs ++ [v]).length + k = 3 := by simp;omega
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  let y := set u 2 (c.d.a.slot (vs.length+1))
  let z := (set y 10 (num k)).setPState (compareFlags (num (k+1)) 1)
  let t := z.setPC (atByte c.d.a.entry (if k = 0 then 100 else 12))
  have two : Route c u [ev c.d.a 88] y := by
    refine quiet (i := 22) (op := .addSubImm .W64 .ADD (.gpr 2) (.gpr 2) 8 false)
      (by decide) pu gu.running gu.kept rfl rfl ?_
    have base : u.regs.read 2#5 = c.d.a.slot vs.length := g.output
    simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.readReg64,
      State.writeReg,set,y,base,addCarry,slotNext]
    erw [slotNext]
  have py : y.pc = atByte c.d.a.entry 92 := by change u.pc+4 = _;rw [pu,atByte,BitVec.add_assoc];rfl
  have three : Route c y [ev c.d.a 92] z := by
    refine quiet (i := 23) (op := .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 1 false)
      (by decide) py gu.running gu.kept rfl rfl ?_
    have left : y.regs.read 10#5 = num (k+1) := g.left
    have sub : num (k+1) - 1#64 = num k := by rcases casesK with rfl|rfl|rfl <;> decide
    simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.readReg64,left,
      State.writeReg,set,z,subtract,sub,compareFlags,State.advancePC,State.setPState]
    have e : (AddWithCarry64 (num (k+1)) 18446744073709551614#64 true).1 = num k := by
      rcases casesK with rfl|rfl|rfl <;> decide +kernel
    simp [e]
  have pz : z.pc = atByte c.d.a.entry 96 := by change y.pc+4 = _;rw [py,atByte,BitVec.add_assoc];rfl
  have four : Route c z [ev c.d.a 96] t := by
    refine quiet (i := 24) (op := .bCond .NE (-84)) (by decide) pz gu.running gu.kept rfl rfl ?_
    have flag : z.pstate.z = decide (k = 0) := by
      change (compareFlags (num (k+1)) 1).z = _
      rcases casesK with rfl|rfl|rfl <;> decide +kernel
    by_cases ok : k = 0 <;>
      simp [Program.evalInst,execInstWithSvc,ConditionHolds,flag,t,ok,State.advancePC,State.setPC,
        pz,atByte,BitVec.add_assoc]
  have ly : Live c y (vs ++ [v]) := gu.setReg (by decide) _
  have lz : Live c (set y 10 (num k)) (vs ++ [v]) := ly.setReg (by decide) _
  have live : Live c t (vs ++ [v]) := ⟨lz.kept,lz.written,lz.running,lz.sp,lz.vec,lz.saved⟩
  rw [← count]
  exact ⟨t,(((path.append one).append two).append three).append four,
    ⟨⟨live,len',g.low,g.high,g.packet,g.stop,by rw [List.length_append,List.length_singleton];rfl,rfl,g.pos⟩,rfl⟩⟩

end Quic.V3.ARM64
