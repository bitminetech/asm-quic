import Proofs.QuicNextRxKeysX86Frame

namespace Quic.NextRxKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.NextRxKeys.Registered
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

theorem dec10 : decode ((x86Image.drop 10).take (width 10)) = some ⟨.bin .sub .q (.reg .rsp) (.imm 120), 4⟩ := by
  rw [show ((x86Image.drop 10).take (width 10)) = [0x48,0x83,0xec,0x78] by decide +kernel]
  rfl

def op10 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-120}, flags := Flags.sub .q s.regs.rsp 120 s.flags, rip := s.rip+4}

theorem single10 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+10) (live : s.ms = none) :
    Path base s [⟨base+10,4,[]⟩] (op10 s) := by
  have h : step ⟨.bin .sub .q (.reg .rsp) (.imm 120), 4⟩ s = op10 s := by
    evaluateScalar op10
    all_goals try rfl
  have p := one (off := 10) code (by decide +kernel) pc live dec10 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec14 : decode ((x86Image.drop 14).take (width 14)) = some ⟨.lea .q .rdi {base := some .rbx, disp := 1832}, 7⟩ := by
  rw [show ((x86Image.drop 14).take (width 14)) = [0x48,0x8d,0xbb,0x28,0x07,0x00,0x00] by decide +kernel]
  rfl

def op14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx+1832}, rip := s.rip+7}

theorem single14 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+14) (live : s.ms = none) :
    Path base s [⟨base+14,7,[]⟩] (op14 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbx, disp := 1832}, 7⟩ s = op14 s := by
    evaluateScalar op14
    all_goals try rfl
  have p := one (off := 14) code (by decide +kernel) pc live dec14 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec21 : decode ((x86Image.drop 21).take (width 21)) = some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ := by
  rw [show ((x86Image.drop 21).take (width 21)) = [0x48,0x83,0x7b,0x10,0x00] by decide +kernel]
  rfl

def op21 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags, rip := s.rip+5}

theorem single21 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+21) (live : s.ms = none) :
    Path base s [⟨base+21,5,[(.read,s.regs.rbx+16,8)]⟩] (op21 s) := by
  have h : step ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ s = op21 s := by
    evaluateScalar op21
    all_goals try rfl
  have p := one (off := 21) code (by decide +kernel) pc live dec21 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec26 : decode ((x86Image.drop 26).take (width 26)) = some ⟨.jcc .ne 4, 2⟩ := by
  rw [show ((x86Image.drop 26).take (width 26)) = [0x75,0x04] by decide +kernel]
  rfl

def op26 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+4) else {s with rip := s.rip+2}

theorem single26 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+26) (live : s.ms = none) :
    Path base s [⟨base+26,2,[]⟩] (op26 s) := by
  have h : step ⟨.jcc .ne 4, 2⟩ s = op26 s := by
    evaluateScalar op26
    all_goals try rfl
  have p := one (off := 26) code (by decide +kernel) pc live dec26 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec28 : decode ((x86Image.drop 28).take (width 28)) = some ⟨.bin .add .q (.reg .rdi) (.imm 32), 4⟩ := by
  rw [show ((x86Image.drop 28).take (width 28)) = [0x48,0x83,0xc7,0x20] by decide +kernel]
  rfl

def op28 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+32}, flags := Flags.add .q s.regs.rdi 32 s.flags, rip := s.rip+4}

theorem single28 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+28) (live : s.ms = none) :
    Path base s [⟨base+28,4,[]⟩] (op28 s) := by
  have h : step ⟨.bin .add .q (.reg .rdi) (.imm 32), 4⟩ s = op28 s := by
    evaluateScalar op28
    all_goals try rfl
  have p := one (off := 28) code (by decide +kernel) pc live dec28 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec32 : decode ((x86Image.drop 32).take (width 32)) = some ⟨.lea .q .rsi {ripRel := true, disp := 18072}, 7⟩ := by
  rw [show ((x86Image.drop 32).take (width 32)) = [0x48,0x8d,0x35,0x98,0x46,0x00,0x00] by decide +kernel]
  rfl

def op32 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+18072}, rip := s.rip+7}

theorem single32 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+32) (live : s.ms = none) :
    Path base s [⟨base+32,7,[]⟩] (op32 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 18072}, 7⟩ s = op32 s := by
    evaluateScalar op32
    all_goals try rfl
  have p := one (off := 32) code (by decide +kernel) pc live dec32 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec39 : decode ((x86Image.drop 39).take (width 39)) = some ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ := by
  rw [show ((x86Image.drop 39).take (width 39)) = [0xba,0x07,0x00,0x00,0x00] by decide +kernel]
  rfl

def op39 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 7}, rip := s.rip+5}

theorem single39 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+39) (live : s.ms = none) :
    Path base s [⟨base+39,5,[]⟩] (op39 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ s = op39 s := by
    evaluateScalar op39
    all_goals try rfl
  have p := one (off := 39) code (by decide +kernel) pc live dec39 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec44 : decode ((x86Image.drop 44).take (width 44)) = some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := by
  rw [show ((x86Image.drop 44).take (width 44)) = [0x31,0xc9] by decide +kernel]
  rfl

def op44 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with rcx := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+2}

theorem single44 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+44) (live : s.ms = none) :
    Path base s [⟨base+44,2,[]⟩] (op44 s) := by
  have h : step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op44 s := by
    evaluateScalar op44
    all_goals try rfl
  have p := one (off := 44) code (by decide +kernel) pc live dec44 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec46 : decode ((x86Image.drop 46).take (width 46)) = some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ := by
  rw [show ((x86Image.drop 46).take (width 46)) = [0x45,0x31,0xc0] by decide +kernel]
  rfl

def op46 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with r8 := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+3}

theorem single46 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+46) (live : s.ms = none) :
    Path base s [⟨base+46,3,[]⟩] (op46 s) := by
  have h : step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = op46 s := by
    evaluateScalar op46
    all_goals try rfl
  have p := one (off := 46) code (by decide +kernel) pc live dec46 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec49 : decode ((x86Image.drop 49).take (width 49)) = some ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ := by
  rw [show ((x86Image.drop 49).take (width 49)) = [0x41,0xb9,0x20,0x00,0x00,0x00] by decide +kernel]
  rfl

def op49 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := 32}, rip := s.rip+6}

theorem single49 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+49) (live : s.ms = none) :
    Path base s [⟨base+49,6,[]⟩] (op49 s) := by
  have h : step ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ s = op49 s := by
    evaluateScalar op49
    all_goals try rfl
  have p := one (off := 49) code (by decide +kernel) pc live dec49 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec55 : decode ((x86Image.drop 55).take (width 55)) = some ⟨.lea .q .r10 {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show ((x86Image.drop 55).take (width 55)) = [0x4c,0x8d,0x54,0x24,0x20] by decide +kernel]
  rfl

def op55 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.rsp+32}, rip := s.rip+5}

theorem single55 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+55) (live : s.ms = none) :
    Path base s [⟨base+55,5,[]⟩] (op55 s) := by
  have h : step ⟨.lea .q .r10 {base := some .rsp, disp := 32}, 5⟩ s = op55 s := by
    evaluateScalar op55
    all_goals try rfl
  have p := one (off := 55) code (by decide +kernel) pc live dec55 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec60 : decode ((x86Image.drop 60).take (width 60)) = some ⟨.call (.rel (-18705)), 5⟩ := by
  rw [show ((x86Image.drop 60).take (width 60)) = [0xe8,0xef,0xb6,0xff,0xff] by decide +kernel]
  rfl

theorem dec65 : decode ((x86Image.drop 65).take (width 65)) = some ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show ((x86Image.drop 65).take (width 65)) = [0x48,0x8d,0x7c,0x24,0x20] by decide +kernel]
  rfl

def op65 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32}, rip := s.rip+5}

theorem single65 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+65) (live : s.ms = none) :
    Path base s [⟨base+65,5,[]⟩] (op65 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = op65 s := by
    evaluateScalar op65
    all_goals try rfl
  have p := one (off := 65) code (by decide +kernel) pc live dec65 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec70 : decode ((x86Image.drop 70).take (width 70)) = some ⟨.lea .q .rsi {base := some .rbx, disp := 1896}, 7⟩ := by
  rw [show ((x86Image.drop 70).take (width 70)) = [0x48,0x8d,0xb3,0x68,0x07,0x00,0x00] by decide +kernel]
  rfl

def op70 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx+1896}, rip := s.rip+7}

theorem single70 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+70) (live : s.ms = none) :
    Path base s [⟨base+70,7,[]⟩] (op70 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbx, disp := 1896}, 7⟩ s = op70 s := by
    evaluateScalar op70
    all_goals try rfl
  have p := one (off := 70) code (by decide +kernel) pc live dec70 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec77 : decode ((x86Image.drop 77).take (width 77)) = some ⟨.call (.rel (-18178)), 5⟩ := by
  rw [show ((x86Image.drop 77).take (width 77)) = [0xe8,0xfe,0xb8,0xff,0xff] by decide +kernel]
  rfl

theorem dec82 : decode ((x86Image.drop 82).take (width 82)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 1640}), 7⟩ := by
  rw [show ((x86Image.drop 82).take (width 82)) = [0x48,0x8b,0x83,0x68,0x06,0x00,0x00] by decide +kernel]
  rfl

def op82 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+1640)}, rip := s.rip+7}

theorem single82 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+82) (live : s.ms = none) :
    Path base s [⟨base+82,7,[(.read,s.regs.rbx+1640,8)]⟩] (op82 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 1640}), 7⟩ s = op82 s := by
    evaluateScalar op82
    all_goals try rfl
  have p := one (off := 82) code (by decide +kernel) pc live dec82 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec89 : decode ((x86Image.drop 89).take (width 89)) = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 1648}), 7⟩ := by
  rw [show ((x86Image.drop 89).take (width 89)) = [0x48,0x8b,0x8b,0x70,0x06,0x00,0x00] by decide +kernel]
  rfl

def op89 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbx+1648)}, rip := s.rip+7}

theorem single89 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+89) (live : s.ms = none) :
    Path base s [⟨base+89,7,[(.read,s.regs.rbx+1648,8)]⟩] (op89 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 1648}), 7⟩ s = op89 s := by
    evaluateScalar op89
    all_goals try rfl
  have p := one (off := 89) code (by decide +kernel) pc live dec89 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec96 : decode ((x86Image.drop 96).take (width 96)) = some ⟨.mov .q (.mem {base := some .rbx, disp := 1928}) (.reg .rax), 7⟩ := by
  rw [show ((x86Image.drop 96).take (width 96)) = [0x48,0x89,0x83,0x88,0x07,0x00,0x00] by decide +kernel]
  rfl

def op96 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+1928) s.regs.rax, rip := s.rip+7}

theorem single96 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+96) (live : s.ms = none) :
    Path base s [⟨base+96,7,[(.write,s.regs.rbx+1928,8)]⟩] (op96 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rbx, disp := 1928}) (.reg .rax), 7⟩ s = op96 s := by
    evaluateScalar op96
    all_goals try rfl
  have p := one (off := 96) code (by decide +kernel) pc live dec96 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec103 : decode ((x86Image.drop 103).take (width 103)) = some ⟨.mov .q (.mem {base := some .rbx, disp := 1936}) (.reg .rcx), 7⟩ := by
  rw [show ((x86Image.drop 103).take (width 103)) = [0x48,0x89,0x8b,0x90,0x07,0x00,0x00] by decide +kernel]
  rfl

def op103 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+1936) s.regs.rcx, rip := s.rip+7}

theorem single103 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+103) (live : s.ms = none) :
    Path base s [⟨base+103,7,[(.write,s.regs.rbx+1936,8)]⟩] (op103 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rbx, disp := 1936}) (.reg .rcx), 7⟩ s = op103 s := by
    evaluateScalar op103
    all_goals try rfl
  have p := one (off := 103) code (by decide +kernel) pc live dec103 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec110 : decode ((x86Image.drop 110).take (width 110)) = some ⟨.bin .add .q (.reg .rsp) (.imm 120), 4⟩ := by
  rw [show ((x86Image.drop 110).take (width 110)) = [0x48,0x83,0xc4,0x78] by decide +kernel]
  rfl

def op110 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+120}, flags := Flags.add .q s.regs.rsp 120 s.flags, rip := s.rip+4}

theorem single110 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+110) (live : s.ms = none) :
    Path base s [⟨base+110,4,[]⟩] (op110 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 120), 4⟩ s = op110 s := by
    evaluateScalar op110
    all_goals try rfl
  have p := one (off := 110) code (by decide +kernel) pc live dec110 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.NextRxKeys.X86_64
