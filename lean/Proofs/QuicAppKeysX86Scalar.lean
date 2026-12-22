import Proofs.QuicAppKeysX86Frame

namespace Quic.AppKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.AppKeys.Registered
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

theorem dec10 : decode ((x86Image.drop 10).take (width 10)) = some ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ := by
  rw [show ((x86Image.drop 10).take (width 10)) = [0x48,0x83,0xec,0x28] by decide +kernel]
  rfl

def op10 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-40}, flags := Flags.sub .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem single10 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+10) (live : s.ms = none) :
    Path base s [⟨base+10,4,[]⟩] (op10 s) := by
  have h : step ⟨.bin .sub .q (.reg .rsp) (.imm 40), 4⟩ s = op10 s := by
    evaluateScalar op10
    all_goals try rfl
  have p := one (off := 10) code (by decide +kernel) pc live dec10 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec14 : decode ((x86Image.drop 14).take (width 14)) = some ⟨.lea .q .rdi {base := some .rbp, disp := 184}, 7⟩ := by
  rw [show ((x86Image.drop 14).take (width 14)) = [0x48,0x8d,0xbd,0xb8,0x00,0x00,0x00] by decide +kernel]
  rfl

def op14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp+184}, rip := s.rip+7}

theorem single14 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+14) (live : s.ms = none) :
    Path base s [⟨base+14,7,[]⟩] (op14 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbp, disp := 184}, 7⟩ s = op14 s := by
    evaluateScalar op14
    all_goals try rfl
  have p := one (off := 14) code (by decide +kernel) pc live dec14 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec21 : decode ((x86Image.drop 21).take (width 21)) = some ⟨.lea .q .rsi {ripRel := true, disp := 18284}, 7⟩ := by
  rw [show ((x86Image.drop 21).take (width 21)) = [0x48,0x8d,0x35,0x6c,0x47,0x00,0x00] by decide +kernel]
  rfl

def op21 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+18284}, rip := s.rip+7}

theorem single21 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+21) (live : s.ms = none) :
    Path base s [⟨base+21,7,[]⟩] (op21 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 18284}, 7⟩ s = op21 s := by
    evaluateScalar op21
    all_goals try rfl
  have p := one (off := 21) code (by decide +kernel) pc live dec21 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec28 : decode ((x86Image.drop 28).take (width 28)) = some ⟨.mov .d (.reg .rdx) (.imm 12), 5⟩ := by
  rw [show ((x86Image.drop 28).take (width 28)) = [0xba,0x0c,0x00,0x00,0x00] by decide +kernel]
  rfl

def op28 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 12}, rip := s.rip+5}

theorem single28 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+28) (live : s.ms = none) :
    Path base s [⟨base+28,5,[]⟩] (op28 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 12), 5⟩ s = op28 s := by
    evaluateScalar op28
    all_goals try rfl
  have p := one (off := 28) code (by decide +kernel) pc live dec28 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec33 : decode ((x86Image.drop 33).take (width 33)) = some ⟨.lea .q .rcx {base := some .rbx, disp := 1832}, 7⟩ := by
  rw [show ((x86Image.drop 33).take (width 33)) = [0x48,0x8d,0x8b,0x28,0x07,0x00,0x00] by decide +kernel]
  rfl

def op33 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rbx+1832}, rip := s.rip+7}

theorem single33 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+33) (live : s.ms = none) :
    Path base s [⟨base+33,7,[]⟩] (op33 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rbx, disp := 1832}, 7⟩ s = op33 s := by
    evaluateScalar op33
    all_goals try rfl
  have p := one (off := 33) code (by decide +kernel) pc live dec33 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec40 : decode ((x86Image.drop 40).take (width 40)) = some ⟨.call (.rel (-605)), 5⟩ := by
  rw [show ((x86Image.drop 40).take (width 40)) = [0xe8,0xa3,0xfd,0xff,0xff] by decide +kernel]
  rfl

theorem dec45 : decode ((x86Image.drop 45).take (width 45)) = some ⟨.lea .q .rdi {base := some .rbp, disp := 184}, 7⟩ := by
  rw [show ((x86Image.drop 45).take (width 45)) = [0x48,0x8d,0xbd,0xb8,0x00,0x00,0x00] by decide +kernel]
  rfl

def op45 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp+184}, rip := s.rip+7}

theorem single45 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+45) (live : s.ms = none) :
    Path base s [⟨base+45,7,[]⟩] (op45 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbp, disp := 184}, 7⟩ s = op45 s := by
    evaluateScalar op45
    all_goals try rfl
  have p := one (off := 45) code (by decide +kernel) pc live dec45 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec52 : decode ((x86Image.drop 52).take (width 52)) = some ⟨.lea .q .rsi {ripRel := true, disp := 18265}, 7⟩ := by
  rw [show ((x86Image.drop 52).take (width 52)) = [0x48,0x8d,0x35,0x59,0x47,0x00,0x00] by decide +kernel]
  rfl

def op52 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+18265}, rip := s.rip+7}

theorem single52 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+52) (live : s.ms = none) :
    Path base s [⟨base+52,7,[]⟩] (op52 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 18265}, 7⟩ s = op52 s := by
    evaluateScalar op52
    all_goals try rfl
  have p := one (off := 52) code (by decide +kernel) pc live dec52 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec59 : decode ((x86Image.drop 59).take (width 59)) = some ⟨.mov .d (.reg .rdx) (.imm 12), 5⟩ := by
  rw [show ((x86Image.drop 59).take (width 59)) = [0xba,0x0c,0x00,0x00,0x00] by decide +kernel]
  rfl

def op59 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 12}, rip := s.rip+5}

theorem single59 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+59) (live : s.ms = none) :
    Path base s [⟨base+59,5,[]⟩] (op59 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 12), 5⟩ s = op59 s := by
    evaluateScalar op59
    all_goals try rfl
  have p := one (off := 59) code (by decide +kernel) pc live dec59 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec64 : decode ((x86Image.drop 64).take (width 64)) = some ⟨.lea .q .rcx {base := some .rbx, disp := 1864}, 7⟩ := by
  rw [show ((x86Image.drop 64).take (width 64)) = [0x48,0x8d,0x8b,0x48,0x07,0x00,0x00] by decide +kernel]
  rfl

def op64 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rbx+1864}, rip := s.rip+7}

theorem single64 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+64) (live : s.ms = none) :
    Path base s [⟨base+64,7,[]⟩] (op64 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rbx, disp := 1864}, 7⟩ s = op64 s := by
    evaluateScalar op64
    all_goals try rfl
  have p := one (off := 64) code (by decide +kernel) pc live dec64 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec71 : decode ((x86Image.drop 71).take (width 71)) = some ⟨.call (.rel (-636)), 5⟩ := by
  rw [show ((x86Image.drop 71).take (width 71)) = [0xe8,0x84,0xfd,0xff,0xff] by decide +kernel]
  rfl

theorem dec76 : decode ((x86Image.drop 76).take (width 76)) = some ⟨.mov .d (.reg .rdi) (.imm 2), 5⟩ := by
  rw [show ((x86Image.drop 76).take (width 76)) = [0xbf,0x02,0x00,0x00,0x00] by decide +kernel]
  rfl

def op76 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 2}, rip := s.rip+5}

theorem single76 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+76) (live : s.ms = none) :
    Path base s [⟨base+76,5,[]⟩] (op76 s) := by
  have h : step ⟨.mov .d (.reg .rdi) (.imm 2), 5⟩ s = op76 s := by
    evaluateScalar op76
    all_goals try rfl
  have p := one (off := 76) code (by decide +kernel) pc live dec76 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec81 : decode ((x86Image.drop 81).take (width 81)) = some ⟨.lea .q .rsi {base := some .rbx, disp := 1832}, 7⟩ := by
  rw [show ((x86Image.drop 81).take (width 81)) = [0x48,0x8d,0xb3,0x28,0x07,0x00,0x00] by decide +kernel]
  rfl

def op81 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx+1832}, rip := s.rip+7}

theorem single81 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+81) (live : s.ms = none) :
    Path base s [⟨base+81,7,[]⟩] (op81 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbx, disp := 1832}, 7⟩ s = op81 s := by
    evaluateScalar op81
    all_goals try rfl
  have p := one (off := 81) code (by decide +kernel) pc live dec81 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec88 : decode ((x86Image.drop 88).take (width 88)) = some ⟨.lea .q .rdx {base := some .rbx, disp := 1864}, 7⟩ := by
  rw [show ((x86Image.drop 88).take (width 88)) = [0x48,0x8d,0x93,0x48,0x07,0x00,0x00] by decide +kernel]
  rfl

def op88 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rbx+1864}, rip := s.rip+7}

theorem single88 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+88) (live : s.ms = none) :
    Path base s [⟨base+88,7,[]⟩] (op88 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rbx, disp := 1864}, 7⟩ s = op88 s := by
    evaluateScalar op88
    all_goals try rfl
  have p := one (off := 88) code (by decide +kernel) pc live dec88 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec95 : decode ((x86Image.drop 95).take (width 95)) = some ⟨.call (.rel 28), 5⟩ := by
  rw [show ((x86Image.drop 95).take (width 95)) = [0xe8,0x1c,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec100 : decode ((x86Image.drop 100).take (width 100)) = some ⟨.call (.rel 135), 5⟩ := by
  rw [show ((x86Image.drop 100).take (width 100)) = [0xe8,0x87,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec105 : decode ((x86Image.drop 105).take (width 105)) = some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ := by
  rw [show ((x86Image.drop 105).take (width 105)) = [0x48,0x83,0xc4,0x28] by decide +kernel]
  rfl

def op105 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem single105 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+105) (live : s.ms = none) :
    Path base s [⟨base+105,4,[]⟩] (op105 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = op105 s := by
    evaluateScalar op105
    all_goals try rfl
  have p := one (off := 105) code (by decide +kernel) pc live dec105 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.AppKeys.X86_64
