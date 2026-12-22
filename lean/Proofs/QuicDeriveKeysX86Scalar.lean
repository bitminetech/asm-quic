import Proofs.QuicDeriveKeysX86Frame

namespace Quic.DeriveKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveKeys.Registered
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

theorem dec14 : decode ((x86Image.drop 14).take (width 14)) = some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 14).take (width 14)) = [0x48,0x89,0xfb] by decide +kernel]
  rfl

def op14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rdi}, rip := s.rip+3}

theorem single14 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+14) (live : s.ms = none) :
    Path base s [⟨base+14,3,[]⟩] (op14 s) := by
  have h : step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ s = op14 s := by
    evaluateScalar op14
    all_goals try rfl
  have p := one (off := 14) code (by decide +kernel) pc live dec14 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec17 : decode ((x86Image.drop 17).take (width 17)) = some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ := by
  rw [show ((x86Image.drop 17).take (width 17)) = [0x48,0x89,0xf5] by decide +kernel]
  rfl

def op17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rsi}, rip := s.rip+3}

theorem single17 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,3,[]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live dec17 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec20 : decode ((x86Image.drop 20).take (width 20)) = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := by
  rw [show ((x86Image.drop 20).take (width 20)) = [0x48,0x89,0xdf] by decide +kernel]
  rfl

def op20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx}, rip := s.rip+3}

theorem single20 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,3,[]⟩] (op20 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live dec20 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec23 : decode ((x86Image.drop 23).take (width 23)) = some ⟨.lea .q .rsi {ripRel := true, disp := 4200}, 7⟩ := by
  rw [show ((x86Image.drop 23).take (width 23)) = [0x48,0x8d,0x35,0x68,0x10,0x00,0x00] by decide +kernel]
  rfl

def op23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+4200}, rip := s.rip+7}

theorem single23 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+23) (live : s.ms = none) :
    Path base s [⟨base+23,7,[]⟩] (op23 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 4200}, 7⟩ s = op23 s := by
    evaluateScalar op23
    all_goals try rfl
  have p := one (off := 23) code (by decide +kernel) pc live dec23 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec30 : decode ((x86Image.drop 30).take (width 30)) = some ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩ := by
  rw [show ((x86Image.drop 30).take (width 30)) = [0xba,0x08,0x00,0x00,0x00] by decide +kernel]
  rfl

def op30 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 8}, rip := s.rip+5}

theorem single30 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+30) (live : s.ms = none) :
    Path base s [⟨base+30,5,[]⟩] (op30 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩ s = op30 s := by
    evaluateScalar op30
    all_goals try rfl
  have p := one (off := 30) code (by decide +kernel) pc live dec30 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec35 : decode ((x86Image.drop 35).take (width 35)) = some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := by
  rw [show ((x86Image.drop 35).take (width 35)) = [0x31,0xc9] by decide +kernel]
  rfl

def op35 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with rcx := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+2}

theorem single35 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+35) (live : s.ms = none) :
    Path base s [⟨base+35,2,[]⟩] (op35 s) := by
  have h : step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op35 s := by
    evaluateScalar op35
    all_goals try rfl
  have p := one (off := 35) code (by decide +kernel) pc live dec35 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec37 : decode ((x86Image.drop 37).take (width 37)) = some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ := by
  rw [show ((x86Image.drop 37).take (width 37)) = [0x45,0x31,0xc0] by decide +kernel]
  rfl

def op37 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with r8 := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+3}

theorem single37 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+37) (live : s.ms = none) :
    Path base s [⟨base+37,3,[]⟩] (op37 s) := by
  have h : step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = op37 s := by
    evaluateScalar op37
    all_goals try rfl
  have p := one (off := 37) code (by decide +kernel) pc live dec37 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec40 : decode ((x86Image.drop 40).take (width 40)) = some ⟨.mov .d (.reg .r9) (.imm 16), 6⟩ := by
  rw [show ((x86Image.drop 40).take (width 40)) = [0x41,0xb9,0x10,0x00,0x00,0x00] by decide +kernel]
  rfl

def op40 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := 16}, rip := s.rip+6}

theorem single40 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+40) (live : s.ms = none) :
    Path base s [⟨base+40,6,[]⟩] (op40 s) := by
  have h : step ⟨.mov .d (.reg .r9) (.imm 16), 6⟩ s = op40 s := by
    evaluateScalar op40
    all_goals try rfl
  have p := one (off := 40) code (by decide +kernel) pc live dec40 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec46 : decode ((x86Image.drop 46).take (width 46)) = some ⟨.lea .q .r10 {base := some .rbp}, 4⟩ := by
  rw [show ((x86Image.drop 46).take (width 46)) = [0x4c,0x8d,0x55,0x00] by decide +kernel]
  rfl

def op46 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.rbp+0}, rip := s.rip+4}

theorem single46 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+46) (live : s.ms = none) :
    Path base s [⟨base+46,4,[]⟩] (op46 s) := by
  have h : step ⟨.lea .q .r10 {base := some .rbp}, 4⟩ s = op46 s := by
    evaluateScalar op46
    all_goals try rfl
  have p := one (off := 46) code (by decide +kernel) pc live dec46 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec50 : decode ((x86Image.drop 50).take (width 50)) = some ⟨.call (.rel (-599)), 5⟩ := by
  rw [show ((x86Image.drop 50).take (width 50)) = [0xe8,0xa9,0xfd,0xff,0xff] by decide +kernel]
  rfl

theorem dec55 : decode ((x86Image.drop 55).take (width 55)) = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := by
  rw [show ((x86Image.drop 55).take (width 55)) = [0x48,0x89,0xdf] by decide +kernel]
  rfl

def op55 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx}, rip := s.rip+3}

theorem single55 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+55) (live : s.ms = none) :
    Path base s [⟨base+55,3,[]⟩] (op55 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ s = op55 s := by
    evaluateScalar op55
    all_goals try rfl
  have p := one (off := 55) code (by decide +kernel) pc live dec55 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec58 : decode ((x86Image.drop 58).take (width 58)) = some ⟨.lea .q .rsi {ripRel := true, disp := 4173}, 7⟩ := by
  rw [show ((x86Image.drop 58).take (width 58)) = [0x48,0x8d,0x35,0x4d,0x10,0x00,0x00] by decide +kernel]
  rfl

def op58 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+4173}, rip := s.rip+7}

theorem single58 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+58) (live : s.ms = none) :
    Path base s [⟨base+58,7,[]⟩] (op58 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 4173}, 7⟩ s = op58 s := by
    evaluateScalar op58
    all_goals try rfl
  have p := one (off := 58) code (by decide +kernel) pc live dec58 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec65 : decode ((x86Image.drop 65).take (width 65)) = some ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ := by
  rw [show ((x86Image.drop 65).take (width 65)) = [0xba,0x07,0x00,0x00,0x00] by decide +kernel]
  rfl

def op65 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 7}, rip := s.rip+5}

theorem single65 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+65) (live : s.ms = none) :
    Path base s [⟨base+65,5,[]⟩] (op65 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ s = op65 s := by
    evaluateScalar op65
    all_goals try rfl
  have p := one (off := 65) code (by decide +kernel) pc live dec65 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec70 : decode ((x86Image.drop 70).take (width 70)) = some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := by
  rw [show ((x86Image.drop 70).take (width 70)) = [0x31,0xc9] by decide +kernel]
  rfl

def op70 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with rcx := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+2}

theorem single70 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+70) (live : s.ms = none) :
    Path base s [⟨base+70,2,[]⟩] (op70 s) := by
  have h : step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op70 s := by
    evaluateScalar op70
    all_goals try rfl
  have p := one (off := 70) code (by decide +kernel) pc live dec70 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec72 : decode ((x86Image.drop 72).take (width 72)) = some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ := by
  rw [show ((x86Image.drop 72).take (width 72)) = [0x45,0x31,0xc0] by decide +kernel]
  rfl

def op72 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with r8 := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+3}

theorem single72 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+72) (live : s.ms = none) :
    Path base s [⟨base+72,3,[]⟩] (op72 s) := by
  have h : step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = op72 s := by
    evaluateScalar op72
    all_goals try rfl
  have p := one (off := 72) code (by decide +kernel) pc live dec72 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec75 : decode ((x86Image.drop 75).take (width 75)) = some ⟨.mov .d (.reg .r9) (.imm 12), 6⟩ := by
  rw [show ((x86Image.drop 75).take (width 75)) = [0x41,0xb9,0x0c,0x00,0x00,0x00] by decide +kernel]
  rfl

def op75 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := 12}, rip := s.rip+6}

theorem single75 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+75) (live : s.ms = none) :
    Path base s [⟨base+75,6,[]⟩] (op75 s) := by
  have h : step ⟨.mov .d (.reg .r9) (.imm 12), 6⟩ s = op75 s := by
    evaluateScalar op75
    all_goals try rfl
  have p := one (off := 75) code (by decide +kernel) pc live dec75 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec81 : decode ((x86Image.drop 81).take (width 81)) = some ⟨.lea .q .r10 {base := some .rbp, disp := 16}, 4⟩ := by
  rw [show ((x86Image.drop 81).take (width 81)) = [0x4c,0x8d,0x55,0x10] by decide +kernel]
  rfl

def op81 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.rbp+16}, rip := s.rip+4}

theorem single81 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+81) (live : s.ms = none) :
    Path base s [⟨base+81,4,[]⟩] (op81 s) := by
  have h : step ⟨.lea .q .r10 {base := some .rbp, disp := 16}, 4⟩ s = op81 s := by
    evaluateScalar op81
    all_goals try rfl
  have p := one (off := 81) code (by decide +kernel) pc live dec81 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec85 : decode ((x86Image.drop 85).take (width 85)) = some ⟨.call (.rel (-634)), 5⟩ := by
  rw [show ((x86Image.drop 85).take (width 85)) = [0xe8,0x86,0xfd,0xff,0xff] by decide +kernel]
  rfl

theorem dec90 : decode ((x86Image.drop 90).take (width 90)) = some ⟨.mov .d (.mem {base := some .rbp, disp := 28}) (.imm 0), 7⟩ := by
  rw [show ((x86Image.drop 90).take (width 90)) = [0xc7,0x45,0x1c,0x00,0x00,0x00,0x00] by decide +kernel]
  rfl

def op90 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rbp+28) 0, rip := s.rip+7}

theorem single90 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+90) (live : s.ms = none) :
    Path base s [⟨base+90,7,[(.write,s.regs.rbp+28,4)]⟩] (op90 s) := by
  have h : step ⟨.mov .d (.mem {base := some .rbp, disp := 28}) (.imm 0), 7⟩ s = op90 s := by
    evaluateScalar op90
    all_goals try rfl
  have p := one (off := 90) code (by decide +kernel) pc live dec90 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec97 : decode ((x86Image.drop 97).take (width 97)) = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := by
  rw [show ((x86Image.drop 97).take (width 97)) = [0x48,0x89,0xdf] by decide +kernel]
  rfl

def op97 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx}, rip := s.rip+3}

theorem single97 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+97) (live : s.ms = none) :
    Path base s [⟨base+97,3,[]⟩] (op97 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ s = op97 s := by
    evaluateScalar op97
    all_goals try rfl
  have p := one (off := 97) code (by decide +kernel) pc live dec97 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec100 : decode ((x86Image.drop 100).take (width 100)) = some ⟨.lea .q .rsi {ripRel := true, disp := 4138}, 7⟩ := by
  rw [show ((x86Image.drop 100).take (width 100)) = [0x48,0x8d,0x35,0x2a,0x10,0x00,0x00] by decide +kernel]
  rfl

def op100 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+4138}, rip := s.rip+7}

theorem single100 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+100) (live : s.ms = none) :
    Path base s [⟨base+100,7,[]⟩] (op100 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 4138}, 7⟩ s = op100 s := by
    evaluateScalar op100
    all_goals try rfl
  have p := one (off := 100) code (by decide +kernel) pc live dec100 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec107 : decode ((x86Image.drop 107).take (width 107)) = some ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ := by
  rw [show ((x86Image.drop 107).take (width 107)) = [0xba,0x07,0x00,0x00,0x00] by decide +kernel]
  rfl

def op107 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 7}, rip := s.rip+5}

theorem single107 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+107) (live : s.ms = none) :
    Path base s [⟨base+107,5,[]⟩] (op107 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ s = op107 s := by
    evaluateScalar op107
    all_goals try rfl
  have p := one (off := 107) code (by decide +kernel) pc live dec107 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec112 : decode ((x86Image.drop 112).take (width 112)) = some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := by
  rw [show ((x86Image.drop 112).take (width 112)) = [0x31,0xc9] by decide +kernel]
  rfl

def op112 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with rcx := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+2}

theorem single112 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+112) (live : s.ms = none) :
    Path base s [⟨base+112,2,[]⟩] (op112 s) := by
  have h : step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op112 s := by
    evaluateScalar op112
    all_goals try rfl
  have p := one (off := 112) code (by decide +kernel) pc live dec112 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec114 : decode ((x86Image.drop 114).take (width 114)) = some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ := by
  rw [show ((x86Image.drop 114).take (width 114)) = [0x45,0x31,0xc0] by decide +kernel]
  rfl

def op114 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with r8 := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+3}

theorem single114 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+114) (live : s.ms = none) :
    Path base s [⟨base+114,3,[]⟩] (op114 s) := by
  have h : step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = op114 s := by
    evaluateScalar op114
    all_goals try rfl
  have p := one (off := 114) code (by decide +kernel) pc live dec114 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec117 : decode ((x86Image.drop 117).take (width 117)) = some ⟨.mov .d (.reg .r9) (.imm 16), 6⟩ := by
  rw [show ((x86Image.drop 117).take (width 117)) = [0x41,0xb9,0x10,0x00,0x00,0x00] by decide +kernel]
  rfl

def op117 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := 16}, rip := s.rip+6}

theorem single117 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+117) (live : s.ms = none) :
    Path base s [⟨base+117,6,[]⟩] (op117 s) := by
  have h : step ⟨.mov .d (.reg .r9) (.imm 16), 6⟩ s = op117 s := by
    evaluateScalar op117
    all_goals try rfl
  have p := one (off := 117) code (by decide +kernel) pc live dec117 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec123 : decode ((x86Image.drop 123).take (width 123)) = some ⟨.lea .q .r10 {base := some .rbp, disp := 32}, 4⟩ := by
  rw [show ((x86Image.drop 123).take (width 123)) = [0x4c,0x8d,0x55,0x20] by decide +kernel]
  rfl

def op123 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.rbp+32}, rip := s.rip+4}

theorem single123 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+123) (live : s.ms = none) :
    Path base s [⟨base+123,4,[]⟩] (op123 s) := by
  have h : step ⟨.lea .q .r10 {base := some .rbp, disp := 32}, 4⟩ s = op123 s := by
    evaluateScalar op123
    all_goals try rfl
  have p := one (off := 123) code (by decide +kernel) pc live dec123 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec127 : decode ((x86Image.drop 127).take (width 127)) = some ⟨.call (.rel (-676)), 5⟩ := by
  rw [show ((x86Image.drop 127).take (width 127)) = [0xe8,0x5c,0xfd,0xff,0xff] by decide +kernel]
  rfl

theorem dec132 : decode ((x86Image.drop 132).take (width 132)) = some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ := by
  rw [show ((x86Image.drop 132).take (width 132)) = [0x48,0x83,0xc4,0x28] by decide +kernel]
  rfl

def op132 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem single132 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+132) (live : s.ms = none) :
    Path base s [⟨base+132,4,[]⟩] (op132 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = op132 s := by
    evaluateScalar op132
    all_goals try rfl
  have p := one (off := 132) code (by decide +kernel) pc live dec132 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.DeriveKeys.X86_64
