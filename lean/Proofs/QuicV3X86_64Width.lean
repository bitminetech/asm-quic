import Proofs.QuicV3X86_64Byte

namespace Quic.V3.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

open Quic.Vget (tagWidth Word)
open Quic.HeapFree.X86_64 (ambient)
open Quic.Vget.X86_64 (allOnes)
def shifted (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) : Cpu :=
  let a := Value.trunc sz (s.regs.get dst)
  let res := match k with
    | .shl => Value.trunc sz (a <<< n)
    | .shr => a >>> n
    | .sar => Value.sar sz a n
  let b := if n = 0 then s else
    let (cf, s) := s.undefBit
    let (ofl, s) := s.undefBit
    let (af, s) := s.undefBit
    s.setFlags (Flags.shiftFlags k sz a res n cf ofl af s.flags)
  {b with regs := b.regs.set dst (Value.writeView sz (b.regs.get dst) res), rip := s.rip + BitVec.ofNat 64 len}

theorem shiftStep (s : Cpu) (live : s.ms = none) (k : ShiftKind) (sz : Size) (dst : GPR)
    (amt : ShiftAmt) (len : Nat) :
    X86.step ⟨.shift k sz (.reg dst) amt, len⟩ s =
    shifted s k sz dst (Flags.shiftCount sz (match amt with
      | .imm8 v => v
      | .cl => (s.getReg .b .rcx).setWidth 8)) len := by
  cases amt <;> simp [shifted, X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip] <;> split <;> simp_all [Cpu.undefBit, Cpu.setFlags] <;> cases k <;> simp

theorem readShifted (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) :
    (shifted s k sz dst n len).regs =
    let a := Value.trunc sz (s.regs.get dst)
    let res := match k with
      | .shl => Value.trunc sz (a <<< n)
      | .shr => a >>> n
      | .sar => Value.sar sz a n
    s.regs.set dst (Value.writeView sz (s.regs.get dst) res) := by
  by_cases hz : n = 0 <;> simp [shifted, hz, Cpu.undefBit, Cpu.setFlags]

theorem shiftedRip (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) :
    (shifted s k sz dst n len).rip = s.rip + BitVec.ofNat 64 len := rfl

theorem shiftedMemory (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) :
    (shifted s k sz dst n len).mem = s.mem := by
  by_cases hz : n = 0 <;> simp [shifted, hz, Cpu.undefBit, Cpu.setFlags]

theorem shiftedRunning (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) :
    (shifted s k sz dst n len).ms = s.ms := by
  by_cases hz : n = 0 <;> simp [shifted, hz, Cpu.undefBit, Cpu.setFlags]

theorem shiftedAmbient (s : Cpu) (k : ShiftKind) (sz : Size) (dst : GPR) (n len : Nat) :
    ambient (shifted s k sz dst n len) = ambient s := by
  by_cases hz : n = 0 <;> simp [shifted, hz, ambient, Cpu.undefBit, Cpu.setFlags]
  unfold Flags.shiftFlags
  cases k <;> split <;> rfl

theorem tagNat (b : BitVec 8) :
    ((b.zeroExtend 64 : Word) >>> (6 : Nat)).toNat = b.toNat / 64 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64),
    Nat.shiftRight_eq_div_pow]

theorem widthShift (b : BitVec 8) :
    (1#64 <<< (b.toNat / 64)) = BitVec.ofNat 64 (tagWidth b) := by
  apply BitVec.eq_of_toNat_eq
  simp [tagWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]

theorem copyFirst (s : Cpu) (live : s.ms = none) (a : BitVec 8)
    (reg : s.regs.rcx = a.zeroExtend 64) :
    X86.step ⟨.mov .d (.reg .r9) (.reg .rcx),3⟩ s =
      {s with regs := {s.regs with r9 := a.zeroExtend 64}, rip := s.rip + 3} := by
  simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set,
    Value.trunc, Value.writeView, Size.mask, reg, dwordMask]

theorem shiftFirstReg (s : Cpu) (b : BitVec 8) (rcx : s.regs.rcx = b.zeroExtend 64) :
    (shifted s .shr .d .rcx 6 3).regs =
      {s.regs with rcx := (b.zeroExtend 64 : Word) >>> (6 : Nat)} := by
  rw [readShifted]
  have mask : (((b.zeroExtend 64 : Word) >>> (6 : Nat)) &&& 0xffffffff#64) =
      ((b.zeroExtend 64 : Word) >>> (6 : Nat)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, tagNat]
    change (b.toNat / 64) &&& (2^32 - 1) = b.toNat / 64
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have := b.isLt; omega)]
  simp [Regs.get, Regs.set, rcx, Value.trunc, Value.writeView, Size.mask, dwordMask, mask]

theorem shiftWidthReg (s : Cpu) (b : BitVec 8) (r8 : s.regs.r8 = 1#64)
    (rcx : s.regs.rcx = (b.zeroExtend 64 : Word) >>> (6 : Nat)) :
    let cnt := Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8)
    (shifted s .shl .q .r8 cnt 3).regs =
      {s.regs with r8 := BitVec.ofNat 64 (tagWidth b)} := by
  dsimp only
  rw [readShifted]
  have limit := b.isLt
  have ct : Flags.shiftCount .q ((s.getReg .b .rcx).setWidth 8) = b.toNat / 64 := by
    have rcxNat : s.regs.rcx.toNat = b.toNat / 64 := rcx ▸ tagNat b
    simp only [Flags.shiftCount, Cpu.getReg, Regs.get, Value.trunc, Size.mask,
      Bool.false_eq_true, if_false, BitVec.toNat_setWidth, BitVec.toNat_and, rcxNat]
    change (((b.toNat / 64) &&& (2^8 - 1)) % 2^8) % 64 = b.toNat / 64
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : b.toNat / 64 < 2^8),
      Nat.mod_eq_of_lt (by omega : b.toNat / 64 < 2^8),
      Nat.mod_eq_of_lt (by omega : b.toNat / 64 < 64)]
  rw [ct]
  simp [Value.writeView, Value.trunc, Size.mask, allOnes, Regs.get, Regs.set, r8, widthShift]


structure Selected (c : Call os) (s : Cpu) (vs : List Address) (k i : Nat) : Prop extends Loop c s vs k i where
  first : s.regs.r9 = (inputByte c i).zeroExtend 64
  span : s.regs.r8 = num (width c i)
  avail : s.regs.rax = num c.d.a.stop - num i

theorem select (h : Loop c s vs k i) (pc : s.rip = atByte c.d.a.entry 23)
    (byte : s.regs.rcx = (inputByte c i).zeroExtend 64) :
    ∃ t, Route c s [ev c.d.a 23,ev c.d.a 26,ev c.d.a 29,ev c.d.a 35,ev c.d.a 38,ev c.d.a 41] t ∧ Selected c t vs k i ∧ t.rip = atByte c.d.a.entry 44 := by
  let b := inputByte c i
  let x := b.zeroExtend 64
  let f := {s with regs := {s.regs with r9 := x},rip := s.rip+3}
  let g := shifted f .shr .d .rcx 6 3
  let u := {g with regs := {g.regs with r8 := 1},rip := g.rip+6}
  let v := shifted u .shl .q .r8 (Flags.shiftCount .q ((u.getReg .b .rcx).setWidth 8)) 3
  let q := {v with regs := {v.regs with rax := num c.d.a.stop},rip := v.rip+3}
  let t := {q with regs := {q.regs with rax := num c.d.a.stop - num i}, flags := Flags.sub .q (num c.d.a.stop) (num i) q.flags,rip := q.rip+3}
  have one : Route c s [ev c.d.a 23] f := by
    exact quiet (i := 6) (op := ⟨.mov .d (.reg .r9) (.reg .rcx),3⟩)
      (by decide) pc h.running h.kept rfl rfl (copyFirst s h.running b byte)
  have pf : f.rip = atByte c.d.a.entry 26 := by change s.rip+3 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have two : Route c f [ev c.d.a 26] g := by
    exact quiet (i := 7) (op := ⟨.shift .shr .d (.reg .rcx) (.imm8 6),3⟩)
      (by decide) pf h.running h.kept rfl rfl (shiftStep f h.running .shr .d .rcx (.imm8 6) 3)
  have pg : g.rip = atByte c.d.a.entry 29 := by change f.rip+3 = _;rw [pf,atByte,BitVec.add_assoc];rfl
  have lg : g.ms = none := (shiftedRunning f .shr .d .rcx 6 3).trans h.running
  have mg : g.mem = s.mem := shiftedMemory _ _ _ _ _ _
  have kg : Kept c g := by unfold Kept;rw [mg];exact h.kept
  have three : Route c g [ev c.d.a 29] u := by
    refine quiet (i := 8) (op := ⟨.mov .d (.reg .r8) (.imm 1),6⟩)
      (by decide) pg lg kg rfl rfl ?_
    simp [X86.step,Cpu.stopped,Op.lockIllegal,lg,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,Value.writeView,
      Value.trunc,Size.mask,u]
  have pu : u.rip = atByte c.d.a.entry 35 := by change g.rip+6 = _;rw [pg,atByte,BitVec.add_assoc];rfl
  have four : Route c u [ev c.d.a 35] v := by
    exact quiet (i := 9) (op := ⟨.shift .shl .q (.reg .r8) .cl,3⟩)
      (by decide) pu lg kg rfl rfl (shiftStep u lg .shl .q .r8 .cl 3)
  have pv : v.rip = atByte c.d.a.entry 38 := by change u.rip+3 = _;rw [pu,atByte,BitVec.add_assoc];rfl
  have lv : v.ms = none := (shiftedRunning u .shl .q .r8 _ 3).trans lg
  have mv : v.mem = s.mem := (shiftedMemory u .shl .q .r8 _ 3).trans mg
  have kv : Kept c v := by unfold Kept;rw [mv];exact h.kept
  have gr : g.regs = {f.regs with rcx := x >>> (6 : Nat)} := shiftFirstReg f b byte
  have vr : v.regs = {u.regs with r8 := num (width c i)} :=
    shiftWidthReg u b rfl (show g.regs.rcx = x >>> (6 : Nat) by rw [gr])
  have vu : v.regs = {s.regs with r9 := x,rcx := x >>> (6 : Nat),r8 := num (width c i)} := by
    rw [vr];simp only [u,gr];rfl
  have rhs : v.regs.rsi = num c.d.a.stop := by rw [vu];exact h.stop
  have five : Route c v [ev c.d.a 38] q := by
    refine quiet (i := 10) (op := ⟨.mov .q (.reg .rax) (.reg .rsi),3⟩)
      (by decide) pv lv kv rfl rfl ?_
    simp [X86.step,Cpu.stopped,Op.lockIllegal,lv,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
      Value.writeView,Value.trunc,Size.mask,allOnes,rhs,q]
  have pq : q.rip = atByte c.d.a.entry 41 := by change v.rip+3 = _;rw [pv,atByte,BitVec.add_assoc];rfl
  have six : Route c q [ev c.d.a 41] t := by
    refine quiet (i := 11) (op := ⟨.bin .sub .q (.reg .rax) (.reg .r10),3⟩)
      (by decide) pq lv kv rfl rfl ?_
    have pos : v.regs.r10 = num i := by rw [vu];exact h.pos
    simp [X86.step,Cpu.stopped,Op.lockIllegal,lv,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Regs.get,Regs.set,
      Value.writeView,Value.trunc,Size.mask,allOnes,pos,t,q,Flags.subResult]
  have tr : t.regs = {v.regs with rax := num c.d.a.stop - num i} := rfl
  have amb : ambient v = ambient s := (shiftedAmbient u .shl .q .r8 _ 3).trans
    (shiftedAmbient f .shr .d .rcx 6 3)
  have lt : Live c t vs := by
    refine ⟨kv,?_,lv,?_,amb.trans h.amb,?_⟩
    · change Published c.d.a (v.mem.readSize .q) vs
      rw [mv];exact h.written
    · rw [tr,vu];exact h.sp
    · intro r hr
      rw [tr,vu]
      refine Eq.trans ?_ (h.saved r hr)
      rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  refine ⟨t,((((one.append two).append three).append four).append five).append six,
    ⟨⟨lt,h.len,h.low,h.high,?_,?_,?_,?_,?_⟩,?_,?_,?_⟩,?_⟩
  · rw [tr,vu];exact h.packet
  · rw [tr,vu];exact h.stop
  · rw [tr,vu];exact h.output
  · rw [tr,vu];exact h.left
  · rw [tr,vu];exact h.pos
  · rw [tr,vu]
  · rw [tr,vu]
  · rfl
  · change q.rip+3 = _;rw [pq,atByte,BitVec.add_assoc];rfl

end Quic.V3.X86_64
