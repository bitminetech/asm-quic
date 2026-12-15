import Proofs.QuicV3ARM64Byte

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

open Quic.Vget (tagWidth Word)
private theorem selectWidth (b : BitVec 8) :
    (1#64 <<< (((b.zeroExtend 64 : Word) >>> (6 : Nat)).toNat % 64)) =
      BitVec.ofNat 64 (tagWidth b) := by
  have small := b.isLt
  have div : b.toNat / 64 < 64 := by omega
  have toNat : (b.zeroExtend 64 : Word).toNat = b.toNat :=
    BitVec.toNat_setWidth_of_le (by decide)
  rw [BitVec.toNat_ushiftRight, toNat]
  rw [Nat.shiftRight_eq_div_pow]
  change (1#64 <<< (b.toNat / 64 % 64)) = _
  rw [Nat.mod_eq_of_lt div]
  apply BitVec.eq_of_toNat_eq
  simp [tagWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]


theorem subtract (a b : Address) : (AddWithCarry64 a (~~~b) true).1 = a - b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  ac_rfl

structure Selected (c : Call os) (s : State) (vs : List Address) (k i : Nat) : Prop extends Loop c s vs k i where
  first : reg s 3 = (inputByte c i).zeroExtend 64
  span : reg s 4 = num (width c i)
  avail : reg s 5 = num c.d.a.stop - num i

theorem select (h : Loop c s vs k i) (pc : s.pc = atByte c.d.a.entry 24)
    (byte : reg s 3 = (inputByte c i).zeroExtend 64) :
    ∃ t, Route c s [ev c.d.a 24,ev c.d.a 28,ev c.d.a 32,ev c.d.a 36] t ∧ Selected c t vs k i ∧ t.pc = atByte c.d.a.entry 40 := by
  let b := inputByte c i
  let x := b.zeroExtend 64
  let q := set s 6 (x >>> (6 : Nat))
  let u := set q 4 1
  let v := set u 4 (num (width c i))
  let t := set v 5 (num c.d.a.stop - num i)
  have one : Route c s [ev c.d.a 24] q := by
    refine quiet (i := 6) (op := .bitfield .W64 .UBFM (.gpr 6) (.gpr 3) 6 63)
      (by decide) pc h.running h.kept rfl rfl ?_
    have got : s.regs.read 3#5 = x := byte
    simp [Program.evalInst,execInstWithSvc,evalBitfield,q,set,State.readReg,
      State.readReg64,got,State.writeReg,show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]
  have pq : q.pc = atByte c.d.a.entry 28 := by change s.pc+4 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have two : Route c q [ev c.d.a 28] u := by
    exact quiet (i := 7) (op := .moveWide .W64 .MOVZ (.gpr 4) 1 0)
      (by decide) pq h.running h.kept rfl rfl rfl
  have pu : u.pc = atByte c.d.a.entry 32 := by change q.pc+4 = _;rw [pq,atByte,BitVec.add_assoc];rfl
  have three : Route c u [ev c.d.a 32] v := by
    refine quiet (i := 8) (op := .dataProc2 .W64 .LSLV (.gpr 4) (.gpr 4) (.gpr 6))
      (by decide) pu h.running h.kept rfl rfl ?_
    have f : u.regs.read 4#5 = 1#64 := rfl
    have g : u.regs.read 6#5 = x >>> (6 : Nat) := rfl
    have eq : 1#64 <<< ((x >>> (6 : Nat)).toNat % 64) = num (width c i) := selectWidth b
    simp only [Program.evalInst,execInstWithSvc,State.readReg,State.readReg64,execDataProc2,shift64,f,g,eq,v,set,State.writeReg]
    change (u.writeReg64 (.gpr 4) ((1#64) <<< ((x >>> (6 : Nat)).toNat % 64))).advancePC = _
    rw [eq]
  have pv : v.pc = atByte c.d.a.entry 36 := by change u.pc+4 = _;rw [pu,atByte,BitVec.add_assoc];rfl
  have four : Route c v [ev c.d.a 36] t := by
    refine quiet (i := 9) (op := .addSubShift .W64 .SUB (.gpr 5) (.gpr 1) (.gpr 9) .LSL 0)
      (by decide) pv h.running h.kept rfl rfl ?_
    have left : v.regs.read 1#5 = num c.d.a.stop := h.stop
    have right : v.regs.read 9#5 = num i := h.pos
    simp [Program.evalInst,execInstWithSvc,State.readReg,State.readReg64,left,right,t,set,
      State.writeReg,evalAddSub,shift64,shiftVal,subtract]
  have lq : Live c q vs := h.toLive.setReg (by decide) _
  have lu : Live c u vs := lq.setReg (by decide) _
  have lv : Live c v vs := lu.setReg (by decide) _
  have lt : Live c t vs := lv.setReg (by decide) _
  refine ⟨t,((one.append two).append three).append four,
    ⟨⟨lt,h.len,h.low,h.high,h.packet,h.stop,h.output,h.left,h.pos⟩,byte,rfl,rfl⟩,?_⟩
  change v.pc+4 = _;rw [pv,atByte,BitVec.add_assoc];rfl

end Quic.V3.ARM64
