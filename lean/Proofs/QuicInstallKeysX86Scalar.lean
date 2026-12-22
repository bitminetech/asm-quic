import Proofs.QuicInstallKeysX86Frame

namespace Quic.InstallKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InstallKeys.Registered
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

theorem dec14 : decode ((x86Image.drop 14).take (width 14)) = some ⟨.imulr .q .r12 (.reg .rdi) (some 496), 7⟩ := by
  rw [show ((x86Image.drop 14).take (width 14)) = [0x4c,0x69,0xe7,0xf0,0x01,0x00,0x00] by decide +kernel]
  rfl

def op14 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with r12 := (Value.imulPair .q s.regs.rdi 496).1}, flags := Flags.mulFlags (Value.imulOverflow .q s.regs.rdi 496) s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+7}

theorem single14 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+14) (live : s.ms = none) :
    Path base s [⟨base+14,7,[]⟩] (op14 s) := by
  have h : step ⟨.imulr .q .r12 (.reg .rdi) (some 496), 7⟩ s = op14 s := by
    evaluateScalar op14
    all_goals try rfl
  have p := one (off := 14) code (by decide +kernel) pc live dec14 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec21 : decode ((x86Image.drop 21).take (width 21)) = some ⟨.lea .q .r12 {base := some .rbx, index := some .r12, disp := 344}, 8⟩ := by
  rw [show ((x86Image.drop 21).take (width 21)) = [0x4e,0x8d,0xa4,0x23,0x58,0x01,0x00,0x00] by decide +kernel]
  rfl

def op21 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rbx + s.regs.r12 + 344}, rip := s.rip+8}

theorem single21 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+21) (live : s.ms = none) :
    Path base s [⟨base+21,8,[]⟩] (op21 s) := by
  have h : step ⟨.lea .q .r12 {base := some .rbx, index := some .r12, disp := 344}, 8⟩ s = op21 s := by
    evaluateScalar op21
    all_goals try rfl
  have p := one (off := 21) code (by decide +kernel) pc live dec21 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec29 : decode ((x86Image.drop 29).take (width 29)) = some ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ := by
  rw [show ((x86Image.drop 29).take (width 29)) = [0x49,0x89,0xf5] by decide +kernel]
  rfl

def op29 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rsi}, rip := s.rip+3}

theorem single29 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+29) (live : s.ms = none) :
    Path base s [⟨base+29,3,[]⟩] (op29 s) := by
  have h : step ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ s = op29 s := by
    evaluateScalar op29
    all_goals try rfl
  have p := one (off := 29) code (by decide +kernel) pc live dec29 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec32 : decode ((x86Image.drop 32).take (width 32)) = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩ := by
  rw [show ((x86Image.drop 32).take (width 32)) = [0x48,0x89,0x14,0x24] by decide +kernel]
  rfl

def op32 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rdx, rip := s.rip+4}

theorem single32 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+32) (live : s.ms = none) :
    Path base s [⟨base+32,4,[(.write,s.regs.rsp,8)]⟩] (op32 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩ s = op32 s := by
    evaluateScalar op32
    all_goals try rfl
  have p := one (off := 32) code (by decide +kernel) pc live dec32 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec36 : decode ((x86Image.drop 36).take (width 36)) = some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ := by
  rw [show ((x86Image.drop 36).take (width 36)) = [0x48,0x83,0x7b,0x10,0x00] by decide +kernel]
  rfl

def op36 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags, rip := s.rip+5}

theorem single36 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+36) (live : s.ms = none) :
    Path base s [⟨base+36,5,[(.read,s.regs.rbx+16,8)]⟩] (op36 s) := by
  have h : step ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ s = op36 s := by
    evaluateScalar op36
    all_goals try rfl
  have p := one (off := 36) code (by decide +kernel) pc live dec36 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec41 : decode ((x86Image.drop 41).take (width 41)) = some ⟨.jcc .ne 7, 2⟩ := by
  rw [show ((x86Image.drop 41).take (width 41)) = [0x75,0x07] by decide +kernel]
  rfl

def op41 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2+7) else {s with rip := s.rip+2}

theorem single41 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+41) (live : s.ms = none) :
    Path base s [⟨base+41,2,[]⟩] (op41 s) := by
  have h : step ⟨.jcc .ne 7, 2⟩ s = op41 s := by
    evaluateScalar op41
    all_goals try rfl
  have p := one (off := 41) code (by decide +kernel) pc live dec41 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec43 : decode ((x86Image.drop 43).take (width 43)) = some ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩ := by
  rw [show ((x86Image.drop 43).take (width 43)) = [0x49,0x89,0xd5] by decide +kernel]
  rfl

def op43 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rdx}, rip := s.rip+3}

theorem single43 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+43) (live : s.ms = none) :
    Path base s [⟨base+43,3,[]⟩] (op43 s) := by
  have h : step ⟨.mov .q (.reg .r13) (.reg .rdx), 3⟩ s = op43 s := by
    evaluateScalar op43
    all_goals try rfl
  have p := one (off := 43) code (by decide +kernel) pc live dec43 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec46 : decode ((x86Image.drop 46).take (width 46)) = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩ := by
  rw [show ((x86Image.drop 46).take (width 46)) = [0x48,0x89,0x34,0x24] by decide +kernel]
  rfl

def op46 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rsi, rip := s.rip+4}

theorem single46 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+46) (live : s.ms = none) :
    Path base s [⟨base+46,4,[(.write,s.regs.rsp,8)]⟩] (op46 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩ s = op46 s := by
    evaluateScalar op46
    all_goals try rfl
  have p := one (off := 46) code (by decide +kernel) pc live dec46 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec50 : decode ((x86Image.drop 50).take (width 50)) = some ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ := by
  rw [show ((x86Image.drop 50).take (width 50)) = [0x4c,0x89,0xef] by decide +kernel]
  rfl

def op50 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r13}, rip := s.rip+3}

theorem single50 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+50) (live : s.ms = none) :
    Path base s [⟨base+50,3,[]⟩] (op50 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩ s = op50 s := by
    evaluateScalar op50
    all_goals try rfl
  have p := one (off := 50) code (by decide +kernel) pc live dec50 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec53 : decode ((x86Image.drop 53).take (width 53)) = some ⟨.lea .q .rsi {base := some .r12, disp := 272}, 8⟩ := by
  rw [show ((x86Image.drop 53).take (width 53)) = [0x49,0x8d,0xb4,0x24,0x10,0x01,0x00,0x00] by decide +kernel]
  rfl

def op53 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12 + 272}, rip := s.rip+8}

theorem single53 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+53) (live : s.ms = none) :
    Path base s [⟨base+53,8,[]⟩] (op53 s) := by
  have h : step ⟨.lea .q .rsi {base := some .r12, disp := 272}, 8⟩ s = op53 s := by
    evaluateScalar op53
    all_goals try rfl
  have p := one (off := 53) code (by decide +kernel) pc live dec53 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec61 : decode ((x86Image.drop 61).take (width 61)) = some ⟨.call (.rel (-18050)), 5⟩ := by
  rw [show ((x86Image.drop 61).take (width 61)) = [0xe8,0x7e,0xb9,0xff,0xff] by decide +kernel]
  rfl

theorem dec66 : decode ((x86Image.drop 66).take (width 66)) = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := by
  rw [show ((x86Image.drop 66).take (width 66)) = [0x48,0x8b,0x3c,0x24] by decide +kernel]
  rfl

def op66 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q s.regs.rsp}, rip := s.rip+4}

theorem single66 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+66) (live : s.ms = none) :
    Path base s [⟨base+66,4,[(.read,s.regs.rsp,8)]⟩] (op66 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ s = op66 s := by
    evaluateScalar op66
    all_goals try rfl
  have p := one (off := 66) code (by decide +kernel) pc live dec66 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec70 : decode ((x86Image.drop 70).take (width 70)) = some ⟨.lea .q .rsi {base := some .r12, disp := 320}, 8⟩ := by
  rw [show ((x86Image.drop 70).take (width 70)) = [0x49,0x8d,0xb4,0x24,0x40,0x01,0x00,0x00] by decide +kernel]
  rfl

def op70 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12 + 320}, rip := s.rip+8}

theorem single70 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+70) (live : s.ms = none) :
    Path base s [⟨base+70,8,[]⟩] (op70 s) := by
  have h : step ⟨.lea .q .rsi {base := some .r12, disp := 320}, 8⟩ s = op70 s := by
    evaluateScalar op70
    all_goals try rfl
  have p := one (off := 70) code (by decide +kernel) pc live dec70 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec78 : decode ((x86Image.drop 78).take (width 78)) = some ⟨.call (.rel (-18067)), 5⟩ := by
  rw [show ((x86Image.drop 78).take (width 78)) = [0xe8,0x6d,0xb9,0xff,0xff] by decide +kernel]
  rfl

theorem dec83 : decode ((x86Image.drop 83).take (width 83)) = some ⟨.bin .or .q (.mem {base := some .r12}) (.imm 3), 5⟩ := by
  rw [show ((x86Image.drop 83).take (width 83)) = [0x49,0x83,0x0c,0x24,0x03] by decide +kernel]
  rfl

def op83 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.r12 ((s.mem.readSize .q s.regs.r12) ||| 3), flags := Flags.logic .q ((s.mem.readSize .q s.regs.r12) ||| 3) s.undefBit.1 s.flags, rip := s.rip+5}

theorem single83 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+83) (live : s.ms = none) :
    Path base s [⟨base+83,5,[(.read,s.regs.r12,8),(.write,s.regs.r12,8)]⟩] (op83 s) := by
  have h : step ⟨.bin .or .q (.mem {base := some .r12}) (.imm 3), 5⟩ s = op83 s := by
    evaluateScalar op83
    all_goals try rfl
  have p := one (off := 83) code (by decide +kernel) pc live dec83 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec88 : decode ((x86Image.drop 88).take (width 88)) = some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ := by
  rw [show ((x86Image.drop 88).take (width 88)) = [0x48,0x83,0xc4,0x28] by decide +kernel]
  rfl

def op88 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem single88 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+88) (live : s.ms = none) :
    Path base s [⟨base+88,4,[]⟩] (op88 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = op88 s := by
    evaluateScalar op88
    all_goals try rfl
  have p := one (off := 88) code (by decide +kernel) pc live dec88 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.InstallKeys.X86_64
