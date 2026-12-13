import Expected.QuicAlpnLibp2pX86_64Baseline
import Std.Tactic.BVDecide

set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

namespace Quic.AlpnLibp2p.X86_64
open X86
open Quic.Baseline (Address)

theorem address_add (base : Address) (i j : Nat) :
    address (address base i) j = address base (i+j) := by
  simp [address, BitVec.ofNat_add, BitVec.add_assoc]

theorem fetchAt (base : Address) (s : Cpu) (i : Fin 50)
    (img : HasImage base s.mem) (pc : s.rip = site base i.val) :
    fetch base s = some (opAt i.val) := by
  let off := offsets[i.val]!
  let n := width off
  have range : ∀ i : Fin 50, offsets[i.val]! + width offsets[i.val]! ≤ image.length := by decide +kernel
  have decoder : ∀ i : Fin 50,
      decode ((image.drop offsets[i.val]!).take (width offsets[i.val]!)) = some (opAt i.val) := by
    decide +kernel
  have narrow : ∀ i : Fin 50, offsets[i.val]! < 2^64 := by decide +kernel
  have lim : off + n ≤ image.length := range i
  have eq : (s.rip - base).toNat = off := by
    rw [pc]
    change (address base off - base).toNat = off
    have h : address base off - base = BitVec.ofNat 64 off := by unfold address; bv_omega
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (narrow i)]
  have mapped : (List.range n).map (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
      (image.drop off).take n := by
    apply List.ext_getElem
    · simp [Nat.min_eq_left (show n ≤ image.length - off by omega)]
    · intro j h _
      have jw : j < n := by simpa using h
      have inside : off+j < image.length := by omega
      have hit := img (off+j) inside
      simp only [List.getElem_map, List.getElem_range]
      rw [pc]
      change UInt8.ofBitVec (s.mem.read (address (address base off) j)) = _
      rw [address_add, hit]
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem inside]
  unfold fetch
  rw [eq]
  exact (congrArg decode mapped).trans (decoder i)

def CanonicalSites (base : Address) : Prop :=
  ∀ i, i < 50 → canonical (site base i) = true

def logicState (s : Cpu) (v : Val) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .d v s.undefBit.1 s.flags}

def shiftState (s : Cpu) : Cpu :=
  let w := (s.regs.rcx.setWidth 32).setWidth 64
  let a := s.undefBit
  let b := a.2.undefBit
  let c := b.2.undefBit
  let v := ((w <<< 8).setWidth 32).setWidth 64
  {c.2 with regs := {s.regs with rcx := v}, flags := Flags.shiftFlags .shl .d w v 8 a.1 b.1 c.1 s.flags}

def scalar (base : Address) (s : Cpu) (i : Nat) : Cpu :=
  let next := fun (u : Cpu) => {u with rip := site base (i+1)}
  let write := fun (r : GPR) w => next {s with regs := s.regs.set r w}
  let flags := fun f => next {s with flags := f}
  let branch := fun b dst => {s with rip := site base (if b = true then dst else i+1)}
  let read := fun off r => write r ((s.mem.read (address s.regs.rdi off)).setWidth 64)
  let sub := Flags.sub
  match i with
  | 0 => write .r8 (s.mem.readSize .q s.regs.rsi)
  | 1 | 46 | 48 => next {(logicState s 0) with regs := {s.regs with rax := 0}}
  | 2 => flags (sub .q s.regs.r8 4 s.flags)
  | 3 => branch (Cc.eval .b s.flags) 46
  | 4 => flags (sub .q s.regs.r8 65535 s.flags)
  | 5 => branch (Cc.eval .a s.flags) 46
  | 6 | 14 => read 0 .rcx
  | 7 => read 1 .rsi
  | 8 => next (shiftState s)
  | 9 =>
    let v := ((s.regs.rcx ||| s.regs.rsi).setWidth 32).setWidth 64
    next {(logicState s v) with regs := {s.regs with rcx := v}}
  | 10 =>
    next {s with regs := {s.regs with r8 := s.regs.r8 - 2}, flags := sub .q s.regs.r8 2 s.flags}
  | 11 => flags (sub .q s.regs.rcx s.regs.r8 s.flags)
  | 12 => branch (Cc.eval .ne s.flags) 46
  | 13 =>
    next {s with regs := {s.regs with rdi := address s.regs.rdi 2}, flags := Flags.add .q s.regs.rdi 2 s.flags}
  | 15 => next (logicState s ((s.regs.rcx.setWidth 32).setWidth 64))
  | 16 => branch (Cc.eval .e s.flags) 46
  | 17 =>
    next {s with regs := {s.regs with rdi := address s.regs.rdi 1}, flags := Flags.inc .q s.regs.rdi s.flags}
  | 18 =>
    next {s with regs := {s.regs with r8 := s.regs.r8 - 1}, flags := Flags.dec .q s.regs.r8 s.flags}
  | 19 => flags (sub .q s.regs.r8 s.regs.rcx s.flags)
  | 20 => branch (Cc.eval .b s.flags) 46
  | 21 => flags (sub .d ((s.regs.rcx.setWidth 32).setWidth 64) 6 s.flags)
  | 22 | 25 | 28 | 31 | 34 | 37 | 40 => branch (Cc.eval .ne s.flags) 42
  | 23 => read 0 .rsi
  | 24 => flags (sub .d ((s.regs.rsi.setWidth 32).setWidth 64) 108 s.flags)
  | 26 => read 1 .rsi
  | 27 => flags (sub .d ((s.regs.rsi.setWidth 32).setWidth 64) 105 s.flags)
  | 29 => read 2 .rsi
  | 30 => flags (sub .d ((s.regs.rsi.setWidth 32).setWidth 64) 98 s.flags)
  | 32 => read 3 .rsi
  | 33 => flags (sub .d ((s.regs.rsi.setWidth 32).setWidth 64) 112 s.flags)
  | 35 => read 4 .rsi
  | 36 => flags (sub .d ((s.regs.rsi.setWidth 32).setWidth 64) 50 s.flags)
  | 38 => read 5 .rsi
  | 39 => flags (sub .d ((s.regs.rsi.setWidth 32).setWidth 64) 112 s.flags)
  | 41 => write .rax 1
  | 42 =>
    next {s with regs := {s.regs with rdi := s.regs.rdi + s.regs.rcx}, flags := Flags.add .q s.regs.rdi s.regs.rcx s.flags}
  | 43 =>
    next {s with regs := {s.regs with r8 := s.regs.r8 - s.regs.rcx}, flags := sub .q s.regs.r8 s.regs.rcx s.flags}
  | 44 => branch (Cc.eval .ne s.flags) 14
  | 45 => {s with rip := site base 47}
  | 47 => next {s with mem := s.mem.writeSize .q s.regs.rdx s.regs.rax}
  | 49 => {s with rip := s.mem.readSize .q s.regs.rsp, regs := {s.regs with rsp := s.regs.rsp + 8}}
  | _ => s

theorem mask32 (w : Val) : w &&& 4294967295#64 = (w.setWidth 32).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (4294967295#64).getLsbD i = decide (i < 32) :=
    Nat.testBit_two_pow_sub_one 32 i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hm]
  simp [hi, Bool.and_comm]

theorem mask8 (w : Val) : w &&& 255#64 = (w.setWidth 8).setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hm : (255#64).getLsbD i = decide (i < 8) :=
    Nat.testBit_two_pow_sub_one 8 i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth, hm]
  simp [hi, Bool.and_comm]

theorem evalScalar (base : Address) (s : Cpu) (i : Fin 50)
    (live : s.ms = none) (pc : s.rip = site base i.val) (sitesOK : CanonicalSites base)
    (ret : i.val = 49 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step (opAt i.val) s = scalar base s i.val := by
  have can14 : canonical (base + 45#64) = true := sitesOK 14 (by decide)
  have can42 : canonical (base + 126#64) = true := sitesOK 42 (by decide)
  have can46 : canonical (base + 136#64) = true := sitesOK 46 (by decide)
  have can47 : canonical (base + 138#64) = true := sitesOK 47 (by decide)
  obtain ⟨i, valid⟩ := i
  dsimp at pc ret ⊢
  have ix : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 := by omega
  rcases ix with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [opAt, encodings, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.writeMem, Cpu.getReg, Cpu.setReg, Cpu.setFlags,
      Cpu.setRip, Cpu.setRipChecked, Ea.addr, Ea.offset, Regs.get, Regs.set,
      Value.trunc, Value.writeView, Value.zext, Flags.addResult, Flags.subResult,
      Value.trunc_q, Size.mask, Size.bits, Size.bytes, scalar, logicState, shiftState, Flags.shiftCount,
      Cpu.undefBit, Oracle.draw, Mem.readSize, Mem.readN, mask32, mask8, pc, ret, address_add, address]
  all_goals try (simp [site, offsets, address, BitVec.add_assoc, can14, can42, can46, can47,
    show ∀ v : Val, v &&& 18446744073709551615#64 = v from fun _ => BitVec.and_allOnes])
  all_goals try (split <;> simp [site, offsets, address, BitVec.add_assoc, can14, can42, can46, can47])
  all_goals try congr 1
  all_goals try (simp [BitVec.setWidth_or, BitVec.setWidth_shiftLeft,
    BitVec.setWidth_setWidth_of_le])
  all_goals try solve | bv_normalize
  have hret := ret rfl
  simp [Mem.readSize, Mem.readN, Size.bytes] at hret
  simp [BitVec.add_assoc] at hret
  simp [hret]

end Quic.AlpnLibp2p.X86_64
