import Proofs.QuicV3ARM64Inner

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

theorem more (h : Copying c s vs k i j) (lt : j+1 < width c i) :
    ∃ t, Route c s ((blocks c.d.a).more (i+(j+1))) t ∧ Copying c t vs k i (j+1) := by
  obtain ⟨q,path,g,pc⟩ := again h lt
  have fits := h.fits
  have low := h.beginAt
  have bound : i+(j+1) < c.d.a.stop := by omega
  let b := inputByte c (i+(j+1))
  obtain ⟨one,gu,pu⟩ := tailByte g.toLoop pc bound
  let u := set q 3 (b.zeroExtend 64)
  let v := set u 6 (acc c i (j+1))
  let w := set v 9 (num (i+(j+1+1)))
  let t := w.setPC (atByte c.d.a.entry 60)
  have two : Route c u [ev c.d.a 72] v := by
    refine quiet (i := 18) (op := .logicalShift .W64 .ORR (.gpr 6) (.gpr 3) (.gpr 6) .LSL 8)
      (by decide) pu gu.running gu.kept rfl rfl ?_
    have f : u.regs.read 3#5 = b.zeroExtend 64 := rfl
    have x : u.regs.read 6#5 = acc c i j := g.payload
    have add : b.zeroExtend 64 ||| (acc c i j <<< (8 : Nat)) = acc c i (j+1) :=
      (BitVec.or_comm _ _).trans (nextAcc c i j)
    simp [Program.evalInst,execInstWithSvc,shiftVal,shift64,evalLogical,v,set,State.readReg,
      State.readReg64,State.writeReg,f,x,add]
  have pv : v.pc = atByte c.d.a.entry 76 := by
    change u.pc+4 = _
    change u.pc = _ at pu
    rw [pu,atByte,BitVec.add_assoc];rfl
  have three : Route c v [ev c.d.a 76] w := by
    refine quiet (i := 19) (op := .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false)
      (by decide) pv gu.running gu.kept rfl rfl ?_
    have reg9 : reg v 9 = num (i+(j+1)) := g.pos
    rw [inc,reg9,nextPos]
  have pw : w.pc = atByte c.d.a.entry 80 := by change v.pc+4 = _;rw [pv,atByte,BitVec.add_assoc];rfl
  have four : Route c w [ev c.d.a 80] t := by
    refine quiet (i := 20) (op := .b (-20)) (by decide) pw gu.running gu.kept rfl rfl ?_
    change w.setPC (w.pc + (-20#64)) = _
    rw [pw,atByte,BitVec.add_assoc];rfl
  have lv : Live c v vs := gu.toLive.setReg (by decide) _
  have lw : Live c w vs := lv.setReg (by decide) _
  have l : Live c t vs := ⟨lw.kept,lw.written,lw.running,lw.sp,lw.vec,lw.saved⟩
  exact ⟨t,(((path.append one).append two).append three).append four,
    ⟨⟨l,h.len,by omega,by omega,g.packet,g.stop,g.output,g.left,rfl⟩,rfl,low,fits,g.endAt,rfl⟩⟩

end Quic.V3.ARM64
