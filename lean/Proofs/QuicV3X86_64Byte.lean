import Proofs.QuicV3X86_64Guard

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

private theorem byteMask (byte : BitVec 8) : byte.zeroExtend 64 &&& 0xff#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 8 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt byte.isLt]

private theorem dwordMask (byte : BitVec 8) :
    byte.zeroExtend 64 &&& 0xffffffff#64 = byte.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
  change byte.toNat &&& (2 ^ 32 - 1) = byte.toNat
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by have h := byte.isLt; omega)]

private theorem byteLoad (s : Cpu) (idx : Option GPR) (n : Nat) (rd : GPR) (live : s.ms = none) :
    X86.step ⟨.movx .zero .d .b rd (.mem {base := some .rdi, index := idx}), n⟩ s =
      {s with regs := s.regs.set rd ((s.mem.read (s.regs.rdi + (idx.map s.regs.get).getD 0)).zeroExtend 64), rip := s.rip + BitVec.ofNat 64 n} := by
  cases idx <;> simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.readOperand, Cpu.readMem, Cpu.setReg,
    Cpu.setRip, Ea.addr, Ea.offset, Mem.readSize, Mem.readN, Regs.get, Value.zext, Value.trunc,
    Value.writeView, Size.mask, Size.bytes, byteMask, dwordMask, Scale.toVal]


def readRCX (s : Cpu) (b : BitVec 8) :=
  {s with regs := {s.regs with rcx := b.zeroExtend 64},rip := s.rip+5}

theorem Live.rcx (h : Live c s vs) (b : BitVec 8) : Live c (readRCX s b) vs := by
  refine ⟨h.kept,h.written,h.running,h.sp,h.amb,?_⟩
  intro r hr
  refine Eq.trans ?_ (h.saved r hr)
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

abbrev inputByte (c : Call os) (i : Nat) := c.s.mem.read (c.d.a.byte i)

theorem headByte (h : Loop c s vs k i) (pc : s.rip = atByte c.d.a.entry 18)
    (ok : i < c.d.a.stop) :
    let t := readRCX s (inputByte c i)
    Route c s [load c.d.a 18 (c.d.a.byte i) 1] t ∧
      Loop c t vs k i ∧ t.rip = atByte c.d.a.entry 23 := by
  have scope : CanRead os.profile c.d.a (c.d.a.byte i) 1 :=
    .inr ⟨rfl,i,h.low,ok,rfl⟩
  have addr : s.regs.rdi + s.regs.r10 = c.d.a.byte i := by rw [h.packet,h.pos];rfl
  have byte : s.mem.read (c.d.a.byte i) = inputByte c i :=
    h.kept _ (packetCell c.d ok)
  refine ⟨?_,⟨h.toLive.rcx _,h.len,h.low,h.high,
    h.packet,h.stop,h.output,h.left,h.pos⟩,?_⟩
  · refine tick (i := 5) (op := ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi,index := some .r10}),5⟩)
      (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · simp [observe,load,Ea.addr,Ea.offset,Regs.get,Scale.toVal,addr,pc]
    · rw [byteLoad _ _ _ _ h.running]
      change ({s with regs := s.regs.set .rcx ((s.mem.read (s.regs.rdi+s.regs.r10)).zeroExtend 64),rip := s.rip+5} : Cpu) = _
      rw [addr,byte];rfl
    · intro v n eq
      change some (c.d.a.byte i,1) = some (v,n) at eq
      cases eq;exact scope
  · change s.rip+5 = _
    rw [pc,atByte,BitVec.add_assoc];rfl

theorem tailByte (h : Loop c s vs k i) (pc : s.rip = atByte c.d.a.entry 68)
    (ok : i < c.d.a.stop) :
    let t := readRCX s (inputByte c i)
    Route c s [load c.d.a 68 (c.d.a.byte i) 1] t ∧
      Loop c t vs k i ∧ t.rip = atByte c.d.a.entry 73 := by
  have scope : CanRead os.profile c.d.a (c.d.a.byte i) 1 :=
    .inr ⟨rfl,i,h.low,ok,rfl⟩
  have addr : s.regs.rdi + s.regs.r10 = c.d.a.byte i := by rw [h.packet,h.pos];rfl
  have byte : s.mem.read (c.d.a.byte i) = inputByte c i :=
    h.kept _ (packetCell c.d ok)
  refine ⟨?_,⟨h.toLive.rcx _,h.len,h.low,h.high,
    h.packet,h.stop,h.output,h.left,h.pos⟩,?_⟩
  · refine tick (i := 20) (op := ⟨.movx .zero .d .b .rcx (.mem {base := some .rdi,index := some .r10}),5⟩)
      (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · simp [observe,load,Ea.addr,Ea.offset,Regs.get,Scale.toVal,addr,pc]
    · rw [byteLoad _ _ _ _ h.running]
      change ({s with regs := s.regs.set .rcx ((s.mem.read (s.regs.rdi+s.regs.r10)).zeroExtend 64),rip := s.rip+5} : Cpu) = _
      rw [addr,byte];rfl
    · intro v n eq
      change some (c.d.a.byte i,1) = some (v,n) at eq
      cases eq;exact scope
  · change s.rip+5 = _
    rw [pc,atByte,BitVec.add_assoc];rfl

end Quic.V3.X86_64
