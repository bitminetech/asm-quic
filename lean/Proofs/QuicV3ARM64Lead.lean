import Proofs.QuicV3ARM64Room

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

open Quic.Vget (firstPayload Word)
theorem addCarry (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64,BitVec.toNat_add,BitVec.toNat_setWidth,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65),Nat.add_comm]

theorem inc (base : Address) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false) s =
      set s 9 (reg s 9+1) := by
  simp [Program.evalInst,execInstWithSvc,evalAddSub,State.readReg,State.writeReg,set,reg,addCarry]
private theorem firstMask (b : BitVec 8) : b.zeroExtend 64 &&& 63#64 = firstPayload b := by
  apply BitVec.eq_of_toNat_eq
  simp [firstPayload, BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]


theorem lead (h : Ready c s vs (k+1) i) (fits : i+width c i ≤ c.d.a.stop) :
    ∃ t, Route c s ((blocks c.d.a).lead i) t ∧ Copying c t vs k i 0 := by
  obtain ⟨q,path,g,pc⟩ := enough h fits
  have pos : 1 ≤ width c i := (size _ _ _).1
  have low := h.low
  have sum : num i + num (width c i) = num (i+width c i) := (BitVec.ofNat_add _ _).symm
  have mask : (inputByte c i).zeroExtend 64 &&& 63#64 = acc c i 0 := firstMask _
  have next : num i + 1 = num (i+1) := by simp [num,BitVec.ofNat_add]
  let u := set q 4 (num (i+width c i))
  let v := set u 6 (acc c i 0)
  let t := set v 9 (num (i+1))
  have one : Route c q [ev c.d.a 48] u := by
    refine quiet (i := 12) (op := .addSubShift .W64 .ADD (.gpr 4) (.gpr 9) (.gpr 4) .LSL 0)
      (by decide) pc g.running g.kept rfl rfl ?_
    have left : q.regs.read 9#5 = num i := g.pos
    have right : q.regs.read 4#5 = num (width c i) := g.span
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.readReg64,left,right,u,set,
      State.writeReg,evalAddSub,shift64,shiftVal,addCarry,sum]
  have pu : u.pc = atByte c.d.a.entry 52 := by change q.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have two : Route c u [ev c.d.a 52] v := by
    refine quiet (i := 13) (op := .logicalImm .W64 .AND (.gpr 6) (.gpr 3) 63)
      (by decide) pu g.running g.kept rfl rfl ?_
    have b : u.regs.read 3#5 = (inputByte c i).zeroExtend 64 := g.first
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.readReg64,b,v,set,
      State.writeReg,evalLogical,mask]
  have pv : v.pc = atByte c.d.a.entry 56 := by change u.pc+4 = _;rw [pu,atByte,BitVec.add_assoc];rfl
  have three : Route c v [ev c.d.a 56] t := by
    refine quiet (i := 14) (op := .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false)
      (by decide) pv g.running g.kept rfl rfl ?_
    have reg9 : reg v 9 = num i := g.pos
    rw [inc,reg9,next]
  have lu : Live c u vs := g.toLive.setReg (by decide) _
  have lv : Live c v vs := lu.setReg (by decide) _
  have lt : Live c t vs := lv.setReg (by decide) _
  refine ⟨t,((path.append one).append two).append three,
    ⟨⟨lt,h.len,by omega,by omega,g.packet,g.stop,g.output,g.left,rfl⟩,?_,h.low,fits,rfl,rfl⟩⟩
  change v.pc+4 = _;rw [pv,atByte,BitVec.add_assoc];rfl

end Quic.V3.ARM64
