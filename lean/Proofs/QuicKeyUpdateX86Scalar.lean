import Proofs.QuicKeyUpdateX86Frame

namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val}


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

abbrev savesPC (n : Nat) := (instructions .currentUnix)[n]!.1
abbrev saveOp (n : Nat) := (instructions .currentUnix)[n]!.2
def saveLog (base sp : Val) : Nat → List Event
  | 0 => []
  | n+1 => saveLog base sp n ++ [⟨offset base (savesPC n), if n < 2 then 1 else 2,
      [(.write,sp - BitVec.ofNat 64 (8*n) - 8,8)]⟩]

theorem prologueImage (e : Entry base s) (n : Nat) (fit : n ≤ 6) :
    readsImage (spills s n).read base x86Image := by
  apply imageKept e (t := afterPush .currentUnix s n)
  intro a sep _
  apply prologueAway e n fit
  have := e.stackLower
  unfold stackFree outside at *
  omega

theorem saveStep (e : Entry base s) (n : Nat) (fit : n < 6) :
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

theorem savePath (e : Entry base s) (n : Nat) (fit : n ≤ 6) :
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


theorem allOnes (x : BitVec 64) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

theorem dec10 : decode ((x86Image.drop 10).take (width 10)) = some ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ := by
  rw [show ((x86Image.drop 10).take (width 10)) = [0x48,0x83,0xec,0x58] by decide +kernel]
  rfl

def op10 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-88}, flags := Flags.sub .q s.regs.rsp 88 s.flags, rip := s.rip+4}

theorem single10 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+10) (live : s.ms = none) :
    Path base s [⟨base+10,4,[]⟩] (op10 s) := by
  have h : step ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ s = op10 s := by
    evaluateScalar op10
    all_goals try rfl
  have p := one (off := 10) code (by decide +kernel) pc live dec10 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec429 : decode ((x86Image.drop 429).take (width 429)) = some ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ := by
  rw [show ((x86Image.drop 429).take (width 429)) = [0x48,0x83,0xc4,0x58] by decide +kernel]
  rfl

def op429 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+88}, flags := Flags.add .q s.regs.rsp 88 s.flags, rip := s.rip+4}

theorem single429 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+429) (live : s.ms = none) :
    Path base s [⟨base+429,4,[]⟩] (op429 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ s = op429 s := by
    evaluateScalar op429
    all_goals try rfl
  have p := one (off := 429) code (by decide +kernel) pc live dec429 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.KeyUpdate.X86_64
