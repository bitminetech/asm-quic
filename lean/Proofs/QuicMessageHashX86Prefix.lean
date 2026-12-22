import Proofs.QuicMessageHashX86Child

namespace Quic.MessageHash.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u : Cpu} {a : Val}


theorem dec0 : decode ((x86Image.drop 0).take (width 0)) = some ⟨.push .q (.reg .rbx), 1⟩ := by
  rw [show ((x86Image.drop 0).take (width 0)) = [0x53] by decide +kernel]
  rfl

theorem dec1 : decode ((x86Image.drop 1).take (width 1)) = some ⟨.push .q (.reg .rbp), 1⟩ := by
  rw [show ((x86Image.drop 1).take (width 1)) = [0x55] by decide +kernel]
  rfl

theorem dec2 : decode ((x86Image.drop 2).take (width 2)) = some ⟨.push .q (.reg .r12), 2⟩ := by
  rw [show ((x86Image.drop 2).take (width 2)) = [0x41,0x54] by decide +kernel]
  rfl

theorem dec4 : decode ((x86Image.drop 4).take (width 4)) = some ⟨.push .q (.reg .r13), 2⟩ := by
  rw [show ((x86Image.drop 4).take (width 4)) = [0x41,0x55] by decide +kernel]
  rfl

theorem dec6 : decode ((x86Image.drop 6).take (width 6)) = some ⟨.push .q (.reg .r14), 2⟩ := by
  rw [show ((x86Image.drop 6).take (width 6)) = [0x41,0x56] by decide +kernel]
  rfl

theorem dec8 : decode ((x86Image.drop 8).take (width 8)) = some ⟨.push .q (.reg .r15), 2⟩ := by
  rw [show ((x86Image.drop 8).take (width 8)) = [0x41,0x57] by decide +kernel]
  rfl

theorem dec10 : decode ((x86Image.drop 10).take (width 10)) = some ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ := by
  rw [show ((x86Image.drop 10).take (width 10)) = [0x48,0x83,0xec,0x38] by decide +kernel]
  rfl

theorem dec14 : decode ((x86Image.drop 14).take (width 14)) = some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ := by
  rw [show ((x86Image.drop 14).take (width 14)) = [0x48,0x89,0xef] by decide +kernel]
  rfl

theorem dec17 : decode ((x86Image.drop 17).take (width 17)) = some ⟨.call (.rel (-9174)), 5⟩ := by
  rw [show ((x86Image.drop 17).take (width 17)) = [0xe8,0x2a,0xdc,0xff,0xff] by decide +kernel]
  rfl

abbrev savesPC (n : Nat) := (instructions .currentUnix)[n]!.1
abbrev saveOp (n : Nat) := (instructions .currentUnix)[n]!.2
def saveLog (base sp : Val) : Nat → List Event
  | 0 => []
  | n+1 => saveLog base sp n ++ [⟨offset base (savesPC n), if n < 2 then 1 else 2,
      [(.write,sp - BitVec.ofNat 64 (8*n) - 8,8)]⟩]

theorem prologueImage (e : Entry link base s) (n : Nat) (fit : n ≤ 6) :
    readsImage (spills s n).read base x86Image := by
  apply imageKept e (t := afterPush .currentUnix s n)
  intro a sep _
  apply prologueAway e n fit
  have := e.stackLower
  unfold stackFree outside at *
  omega

theorem saveStep (e : Entry link base s) (n : Nat) (fit : n < 6) :
    Path base (afterPush .currentUnix s n) [⟨offset base (savesPC n), if n < 2 then 1 else 2,
      [(.write,s.regs.rsp - BitVec.ofNat 64 (8*n) - 8,8)]⟩] (afterPush .currentUnix s (n+1)) := by
  let i : Fin 18 := ⟨n, by omega⟩
  have live : (afterPush .currentUnix s n).ms = none := e.running
  obtain ⟨instruction, offset⟩ := push_instruction (link := .currentUnix) n fit
  have readReg : (afterPush .currentUnix s n).regs.get (spillRegister n) = s.regs.get (spillRegister n) := by
    have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have executed : step (instructions .currentUnix)[i.val]!.2 (afterPush .currentUnix s n) = afterPush .currentUnix s (n + 1) := by
    change step (instructions .currentUnix)[n]!.2 _ = _
    rw [instruction, push_effect _ _ _ live, readReg]
    have nextPC : (afterPush .currentUnix s n).rip + BitVec.ofNat 64 (if n < 2 then 1 else 2) =
        (afterPush .currentUnix s (n + 1)).rip := by
      change s.rip + BitVec.ofNat 64 (instructions .currentUnix)[n]!.1 + BitVec.ofNat 64 (if n < 2 then 1 else 2) = _
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, offset]
      rfl
    rw [nextPC]
    change { (afterPush .currentUnix s n) with
      regs := { (afterPush .currentUnix s n).regs with rsp := spillAddress s n - 8#64 },
      mem := (spills s n).writeSize .q (spillAddress s n - 8#64) (s.regs.get (spillRegister n)),
      rip := (afterPush .currentUnix s (n + 1)).rip } = _
    rw [spill_one_less]
    rfl
  have pc : (afterPush .currentUnix s n).rip = base + BitVec.ofNat 64 (instructions .currentUnix)[i.val]!.1 := by
    change s.rip + _ = base + _
    rw [e.pc]

  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  have site : savesPC n ∈ x86Sites := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  have d : decode ((x86Image.drop (savesPC n)).take (width (savesPC n))) = some (saveOp n) := by
    rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact dec0
    · exact dec1
    · exact dec2
    · exact dec4
    · exact dec6
    · exact dec8
  have h := one (prologueImage e n (by omega)) site pc live d executed
  change Path base _ [observe _ (instructions .currentUnix)[n]!.2] _ at h
  rw [instruction,observe,pc] at h
  exact h

theorem savePath (e : Entry link base s) (n : Nat) (fit : n ≤ 6) :
    Path base s (saveLog base s.regs.rsp n) (afterPush .currentUnix s n) := by
  induction n with
  | zero =>
    have same : afterPush .currentUnix s 0 = s := by
      simp only [afterPush, spillAddress, Nat.mul_zero, BitVec.sub_zero, spills]
      change {s with regs := s.regs, rip := s.rip + 0#64} = s
      simp only [BitVec.add_zero]
    rw [same]
    exact .done _
  | succ n ih => exact (ih (by omega)).trans (saveStep e n (by omega))


def prefixLog (base sp : Val) := saveLog base sp 6 ++
  [⟨base+10,4,[]⟩,⟨base+14,3,[]⟩,⟨base+17,5,[(.write,sp-104-8,8)]⟩]

theorem allOnes (x : BitVec 64) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

theorem movReg (s : Cpu) (d b : GPR) (n : Nat) (live : s.ms = none) :
    step ⟨.mov .q (.reg d) (.reg b), n⟩ s =
      {s with regs := s.regs.set d (s.regs.get b), rip := s.rip + BitVec.ofNat 64 n} := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.getReg,
    Value.zext, Value.trunc, Value.writeView, Size.mask, Size.bytes, allOnes]

theorem prefixPath (e : Entry link base s) :
    Path base s (prefixLog base s.regs.rsp) (child s) := by
  have adj : step ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ (afterPush .currentUnix s 6) = adjust s := by
    rw [immediate_sub (afterPush .currentUnix s 6) .rsp 56 4 e.running]
    simp [adjust, afterPush, Cpu.setFlags, Cpu.setReg, Cpu.setRip, Regs.set, Regs.get,
      spillAddress, BitVec.sub_sub, BitVec.add_assoc]
    rfl
  have arg : step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ (adjust s) = argument s := by
    rw [movReg (adjust s) _ _ _ e.running]
    simp [argument, adjust, afterPush, Regs.set, Regs.get, tls, BitVec.add_assoc]
  have can : canonical (hashPC s.rip) = true := by
    have h := e.hashValid 0 (by cases link <;> decide)
    simp [offset] at h
    rwa [e.pc]
  have call : step ⟨.call (.rel (-9174)),5⟩ (argument s) = child s := by
    have resume : (argument s).rip + 5#64 = s.rip + 22 := by simp [argument, BitVec.add_assoc]
    rw [call_effect (argument s) (-9174) e.running (by rw [resume]; exact can), resume]
    simp [child, argument, adjust, afterPush, Cpu.push, Cpu.writeMem, Cpu.setReg,
      Cpu.setRip, Regs.set, Regs.get, childMem, spillAddress, BitVec.sub_sub, hashPC]
  have code := prologueImage e 6 (by decide)
  have trace (off : Nat) : s.rip + BitVec.ofNat 64 off = offset base off := congrArg (offset · off) e.pc
  have h := (one (s := afterPush .currentUnix s 6) (off := 10) code (by decide +kernel) (trace 10) e.running dec10 adj).trans
    ((one (s := adjust s) (off := 14) code (by decide +kernel) (trace 14) e.running dec14 arg).trans
      (one (s := argument s) (off := 17) code (by decide +kernel) (trace 17) e.running dec17 call))
  unfold observe at h
  rw [show (argument s).rip = base+17 from trace 17,
    show (adjust s).rip = base+14 from trace 14,
    show (afterPush .currentUnix s 6).rip = base+10 from trace 10] at h
  exact (savePath e 6 (by decide)).trans h

#print axioms prefixPath
end Quic.MessageHash.X86_64
