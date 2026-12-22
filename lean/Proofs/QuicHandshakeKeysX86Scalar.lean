import Proofs.QuicHandshakeKeysX86Frame

namespace Quic.HandshakeKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HandshakeKeys.Registered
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

theorem dec14 : decode ((x86Image.drop 14).take (width 14)) = some ⟨.lea .q .rdi {ripRel := true, disp := 18331}, 7⟩ := by
  rw [show ((x86Image.drop 14).take (width 14)) = [0x48,0x8d,0x3d,0x9b,0x47,0x00,0x00] by decide +kernel]
  rfl

def op14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.rip+7+18331}, rip := s.rip+7}

theorem single14 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+14) (live : s.ms = none) :
    Path base s [⟨base+14,7,[]⟩] (op14 s) := by
  have h : step ⟨.lea .q .rdi {ripRel := true, disp := 18331}, 7⟩ s = op14 s := by
    evaluateScalar op14
    all_goals try rfl
  have p := one (off := 14) code (by decide +kernel) pc live dec14 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec21 : decode ((x86Image.drop 21).take (width 21)) = some ⟨.lea .q .rsi {base := some .rbp, disp := 56}, 4⟩ := by
  rw [show ((x86Image.drop 21).take (width 21)) = [0x48,0x8d,0x75,0x38] by decide +kernel]
  rfl

def op21 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp+56}, rip := s.rip+4}

theorem single21 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+21) (live : s.ms = none) :
    Path base s [⟨base+21,4,[]⟩] (op21 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbp, disp := 56}, 4⟩ s = op21 s := by
    evaluateScalar op21
    all_goals try rfl
  have p := one (off := 21) code (by decide +kernel) pc live dec21 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec25 : decode ((x86Image.drop 25).take (width 25)) = some ⟨.lea .q .rdx {base := some .rbp, disp := 88}, 4⟩ := by
  rw [show ((x86Image.drop 25).take (width 25)) = [0x48,0x8d,0x55,0x58] by decide +kernel]
  rfl

def op25 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rbp+88}, rip := s.rip+4}

theorem single25 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+25) (live : s.ms = none) :
    Path base s [⟨base+25,4,[]⟩] (op25 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rbp, disp := 88}, 4⟩ s = op25 s := by
    evaluateScalar op25
    all_goals try rfl
  have p := one (off := 25) code (by decide +kernel) pc live dec25 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec29 : decode ((x86Image.drop 29).take (width 29)) = some ⟨.call (.rel (-786)), 5⟩ := by
  rw [show ((x86Image.drop 29).take (width 29)) = [0xe8,0xee,0xfc,0xff,0xff] by decide +kernel]
  rfl

theorem dec34 : decode ((x86Image.drop 34).take (width 34)) = some ⟨.lea .q .rdi {base := some .rbp, disp := 88}, 4⟩ := by
  rw [show ((x86Image.drop 34).take (width 34)) = [0x48,0x8d,0x7d,0x58] by decide +kernel]
  rfl

def op34 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp+88}, rip := s.rip+4}

theorem single34 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+34) (live : s.ms = none) :
    Path base s [⟨base+34,4,[]⟩] (op34 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbp, disp := 88}, 4⟩ s = op34 s := by
    evaluateScalar op34
    all_goals try rfl
  have p := one (off := 34) code (by decide +kernel) pc live dec34 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec38 : decode ((x86Image.drop 38).take (width 38)) = some ⟨.lea .q .rsi {ripRel := true, disp := 18435}, 7⟩ := by
  rw [show ((x86Image.drop 38).take (width 38)) = [0x48,0x8d,0x35,0x03,0x48,0x00,0x00] by decide +kernel]
  rfl

def op38 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+18435}, rip := s.rip+7}

theorem single38 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+38) (live : s.ms = none) :
    Path base s [⟨base+38,7,[]⟩] (op38 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 18435}, 7⟩ s = op38 s := by
    evaluateScalar op38
    all_goals try rfl
  have p := one (off := 38) code (by decide +kernel) pc live dec38 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec45 : decode ((x86Image.drop 45).take (width 45)) = some ⟨.mov .d (.reg .rdx) (.imm 12), 5⟩ := by
  rw [show ((x86Image.drop 45).take (width 45)) = [0xba,0x0c,0x00,0x00,0x00] by decide +kernel]
  rfl

def op45 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 12}, rip := s.rip+5}

theorem single45 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+45) (live : s.ms = none) :
    Path base s [⟨base+45,5,[]⟩] (op45 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 12), 5⟩ s = op45 s := by
    evaluateScalar op45
    all_goals try rfl
  have p := one (off := 45) code (by decide +kernel) pc live dec45 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec50 : decode ((x86Image.drop 50).take (width 50)) = some ⟨.lea .q .rcx {base := some .rbp, disp := 120}, 4⟩ := by
  rw [show ((x86Image.drop 50).take (width 50)) = [0x48,0x8d,0x4d,0x78] by decide +kernel]
  rfl

def op50 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rbp+120}, rip := s.rip+4}

theorem single50 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+50) (live : s.ms = none) :
    Path base s [⟨base+50,4,[]⟩] (op50 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rbp, disp := 120}, 4⟩ s = op50 s := by
    evaluateScalar op50
    all_goals try rfl
  have p := one (off := 50) code (by decide +kernel) pc live dec50 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec54 : decode ((x86Image.drop 54).take (width 54)) = some ⟨.call (.rel (-427)), 5⟩ := by
  rw [show ((x86Image.drop 54).take (width 54)) = [0xe8,0x55,0xfe,0xff,0xff] by decide +kernel]
  rfl

theorem dec59 : decode ((x86Image.drop 59).take (width 59)) = some ⟨.lea .q .rdi {base := some .rbp, disp := 88}, 4⟩ := by
  rw [show ((x86Image.drop 59).take (width 59)) = [0x48,0x8d,0x7d,0x58] by decide +kernel]
  rfl

def op59 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp+88}, rip := s.rip+4}

theorem single59 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+59) (live : s.ms = none) :
    Path base s [⟨base+59,4,[]⟩] (op59 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbp, disp := 88}, 4⟩ s = op59 s := by
    evaluateScalar op59
    all_goals try rfl
  have p := one (off := 59) code (by decide +kernel) pc live dec59 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec63 : decode ((x86Image.drop 63).take (width 63)) = some ⟨.lea .q .rsi {ripRel := true, disp := 18422}, 7⟩ := by
  rw [show ((x86Image.drop 63).take (width 63)) = [0x48,0x8d,0x35,0xf6,0x47,0x00,0x00] by decide +kernel]
  rfl

def op63 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+18422}, rip := s.rip+7}

theorem single63 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+63) (live : s.ms = none) :
    Path base s [⟨base+63,7,[]⟩] (op63 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 18422}, 7⟩ s = op63 s := by
    evaluateScalar op63
    all_goals try rfl
  have p := one (off := 63) code (by decide +kernel) pc live dec63 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec70 : decode ((x86Image.drop 70).take (width 70)) = some ⟨.mov .d (.reg .rdx) (.imm 12), 5⟩ := by
  rw [show ((x86Image.drop 70).take (width 70)) = [0xba,0x0c,0x00,0x00,0x00] by decide +kernel]
  rfl

def op70 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 12}, rip := s.rip+5}

theorem single70 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+70) (live : s.ms = none) :
    Path base s [⟨base+70,5,[]⟩] (op70 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 12), 5⟩ s = op70 s := by
    evaluateScalar op70
    all_goals try rfl
  have p := one (off := 70) code (by decide +kernel) pc live dec70 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec75 : decode ((x86Image.drop 75).take (width 75)) = some ⟨.lea .q .rcx {base := some .rbp, disp := 152}, 7⟩ := by
  rw [show ((x86Image.drop 75).take (width 75)) = [0x48,0x8d,0x8d,0x98,0x00,0x00,0x00] by decide +kernel]
  rfl

def op75 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rbp+152}, rip := s.rip+7}

theorem single75 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+75) (live : s.ms = none) :
    Path base s [⟨base+75,7,[]⟩] (op75 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rbp, disp := 152}, 7⟩ s = op75 s := by
    evaluateScalar op75
    all_goals try rfl
  have p := one (off := 75) code (by decide +kernel) pc live dec75 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec82 : decode ((x86Image.drop 82).take (width 82)) = some ⟨.call (.rel (-455)), 5⟩ := by
  rw [show ((x86Image.drop 82).take (width 82)) = [0xe8,0x39,0xfe,0xff,0xff] by decide +kernel]
  rfl

theorem dec87 : decode ((x86Image.drop 87).take (width 87)) = some ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩ := by
  rw [show ((x86Image.drop 87).take (width 87)) = [0xbf,0x01,0x00,0x00,0x00] by decide +kernel]
  rfl

def op87 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 1}, rip := s.rip+5}

theorem single87 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+87) (live : s.ms = none) :
    Path base s [⟨base+87,5,[]⟩] (op87 s) := by
  have h : step ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩ s = op87 s := by
    evaluateScalar op87
    all_goals try rfl
  have p := one (off := 87) code (by decide +kernel) pc live dec87 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec92 : decode ((x86Image.drop 92).take (width 92)) = some ⟨.lea .q .rsi {base := some .rbp, disp := 120}, 4⟩ := by
  rw [show ((x86Image.drop 92).take (width 92)) = [0x48,0x8d,0x75,0x78] by decide +kernel]
  rfl

def op92 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp+120}, rip := s.rip+4}

theorem single92 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+92) (live : s.ms = none) :
    Path base s [⟨base+92,4,[]⟩] (op92 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbp, disp := 120}, 4⟩ s = op92 s := by
    evaluateScalar op92
    all_goals try rfl
  have p := one (off := 92) code (by decide +kernel) pc live dec92 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec96 : decode ((x86Image.drop 96).take (width 96)) = some ⟨.lea .q .rdx {base := some .rbp, disp := 152}, 7⟩ := by
  rw [show ((x86Image.drop 96).take (width 96)) = [0x48,0x8d,0x95,0x98,0x00,0x00,0x00] by decide +kernel]
  rfl

def op96 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rbp+152}, rip := s.rip+7}

theorem single96 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+96) (live : s.ms = none) :
    Path base s [⟨base+96,7,[]⟩] (op96 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rbp, disp := 152}, 7⟩ s = op96 s := by
    evaluateScalar op96
    all_goals try rfl
  have p := one (off := 96) code (by decide +kernel) pc live dec96 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec103 : decode ((x86Image.drop 103).take (width 103)) = some ⟨.call (.rel 212), 5⟩ := by
  rw [show ((x86Image.drop 103).take (width 103)) = [0xe8,0xd4,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec108 : decode ((x86Image.drop 108).take (width 108)) = some ⟨.lea .q .rdi {base := some .rbp, disp := 88}, 4⟩ := by
  rw [show ((x86Image.drop 108).take (width 108)) = [0x48,0x8d,0x7d,0x58] by decide +kernel]
  rfl

def op108 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp+88}, rip := s.rip+4}

theorem single108 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+108) (live : s.ms = none) :
    Path base s [⟨base+108,4,[]⟩] (op108 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbp, disp := 88}, 4⟩ s = op108 s := by
    evaluateScalar op108
    all_goals try rfl
  have p := one (off := 108) code (by decide +kernel) pc live dec108 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec112 : decode ((x86Image.drop 112).take (width 112)) = some ⟨.lea .q .rsi {ripRel := true, disp := 18409}, 7⟩ := by
  rw [show ((x86Image.drop 112).take (width 112)) = [0x48,0x8d,0x35,0xe9,0x47,0x00,0x00] by decide +kernel]
  rfl

def op112 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+18409}, rip := s.rip+7}

theorem single112 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+112) (live : s.ms = none) :
    Path base s [⟨base+112,7,[]⟩] (op112 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 18409}, 7⟩ s = op112 s := by
    evaluateScalar op112
    all_goals try rfl
  have p := one (off := 112) code (by decide +kernel) pc live dec112 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec119 : decode ((x86Image.drop 119).take (width 119)) = some ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ := by
  rw [show ((x86Image.drop 119).take (width 119)) = [0xba,0x07,0x00,0x00,0x00] by decide +kernel]
  rfl

def op119 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 7}, rip := s.rip+5}

theorem single119 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+119) (live : s.ms = none) :
    Path base s [⟨base+119,5,[]⟩] (op119 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ s = op119 s := by
    evaluateScalar op119
    all_goals try rfl
  have p := one (off := 119) code (by decide +kernel) pc live dec119 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec124 : decode ((x86Image.drop 124).take (width 124)) = some ⟨.lea .q .rcx {ripRel := true, disp := 18253}, 7⟩ := by
  rw [show ((x86Image.drop 124).take (width 124)) = [0x48,0x8d,0x0d,0x4d,0x47,0x00,0x00] by decide +kernel]
  rfl

def op124 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.rip+7+18253}, rip := s.rip+7}

theorem single124 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+124) (live : s.ms = none) :
    Path base s [⟨base+124,7,[]⟩] (op124 s) := by
  have h : step ⟨.lea .q .rcx {ripRel := true, disp := 18253}, 7⟩ s = op124 s := by
    evaluateScalar op124
    all_goals try rfl
  have p := one (off := 124) code (by decide +kernel) pc live dec124 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec131 : decode ((x86Image.drop 131).take (width 131)) = some ⟨.mov .d (.reg .r8) (.imm 32), 6⟩ := by
  rw [show ((x86Image.drop 131).take (width 131)) = [0x41,0xb8,0x20,0x00,0x00,0x00] by decide +kernel]
  rfl

def op131 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := 32}, rip := s.rip+6}

theorem single131 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+131) (live : s.ms = none) :
    Path base s [⟨base+131,6,[]⟩] (op131 s) := by
  have h : step ⟨.mov .d (.reg .r8) (.imm 32), 6⟩ s = op131 s := by
    evaluateScalar op131
    all_goals try rfl
  have p := one (off := 131) code (by decide +kernel) pc live dec131 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec137 : decode ((x86Image.drop 137).take (width 137)) = some ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ := by
  rw [show ((x86Image.drop 137).take (width 137)) = [0x41,0xb9,0x20,0x00,0x00,0x00] by decide +kernel]
  rfl

def op137 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := 32}, rip := s.rip+6}

theorem single137 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+137) (live : s.ms = none) :
    Path base s [⟨base+137,6,[]⟩] (op137 s) := by
  have h : step ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ s = op137 s := by
    evaluateScalar op137
    all_goals try rfl
  have p := one (off := 137) code (by decide +kernel) pc live dec137 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec143 : decode ((x86Image.drop 143).take (width 143)) = some ⟨.lea .q .r10 {base := some .rbp, disp := 184}, 7⟩ := by
  rw [show ((x86Image.drop 143).take (width 143)) = [0x4c,0x8d,0x95,0xb8,0x00,0x00,0x00] by decide +kernel]
  rfl

def op143 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.rbp+184}, rip := s.rip+7}

theorem single143 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+143) (live : s.ms = none) :
    Path base s [⟨base+143,7,[]⟩] (op143 s) := by
  have h : step ⟨.lea .q .r10 {base := some .rbp, disp := 184}, 7⟩ s = op143 s := by
    evaluateScalar op143
    all_goals try rfl
  have p := one (off := 143) code (by decide +kernel) pc live dec143 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec150 : decode ((x86Image.drop 150).take (width 150)) = some ⟨.call (.rel (-18363)), 5⟩ := by
  rw [show ((x86Image.drop 150).take (width 150)) = [0xe8,0x45,0xb8,0xff,0xff] by decide +kernel]
  rfl

theorem dec155 : decode ((x86Image.drop 155).take (width 155)) = some ⟨.lea .q .rdi {base := some .rbp, disp := 184}, 7⟩ := by
  rw [show ((x86Image.drop 155).take (width 155)) = [0x48,0x8d,0xbd,0xb8,0x00,0x00,0x00] by decide +kernel]
  rfl

def op155 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp+184}, rip := s.rip+7}

theorem single155 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+155) (live : s.ms = none) :
    Path base s [⟨base+155,7,[]⟩] (op155 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbp, disp := 184}, 7⟩ s = op155 s := by
    evaluateScalar op155
    all_goals try rfl
  have p := one (off := 155) code (by decide +kernel) pc live dec155 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec162 : decode ((x86Image.drop 162).take (width 162)) = some ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ := by
  rw [show ((x86Image.drop 162).take (width 162)) = [0x31,0xf6] by decide +kernel]
  rfl

def op162 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rsi := 0}, flags := Flags.logic .d 0 s.undefBit.1 s.flags, rip := s.rip+2}

theorem single162 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+162) (live : s.ms = none) :
    Path base s [⟨base+162,2,[]⟩] (op162 s) := by
  have h : step ⟨.bin .xor .d (.reg .rsi) (.reg .rsi), 2⟩ s = op162 s := by
    evaluateScalar op162
    all_goals try rfl
  have p := one (off := 162) code (by decide +kernel) pc live dec162 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec164 : decode ((x86Image.drop 164).take (width 164)) = some ⟨.lea .q .rdx {base := some .rbp, disp := 184}, 7⟩ := by
  rw [show ((x86Image.drop 164).take (width 164)) = [0x48,0x8d,0x95,0xb8,0x00,0x00,0x00] by decide +kernel]
  rfl

def op164 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rbp+184}, rip := s.rip+7}

theorem single164 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+164) (live : s.ms = none) :
    Path base s [⟨base+164,7,[]⟩] (op164 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rbp, disp := 184}, 7⟩ s = op164 s := by
    evaluateScalar op164
    all_goals try rfl
  have p := one (off := 164) code (by decide +kernel) pc live dec164 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec171 : decode ((x86Image.drop 171).take (width 171)) = some ⟨.call (.rel (-928)), 5⟩ := by
  rw [show ((x86Image.drop 171).take (width 171)) = [0xe8,0x60,0xfc,0xff,0xff] by decide +kernel]
  rfl

theorem dec176 : decode ((x86Image.drop 176).take (width 176)) = some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ := by
  rw [show ((x86Image.drop 176).take (width 176)) = [0x48,0x83,0xc4,0x28] by decide +kernel]
  rfl

def op176 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem single176 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+176) (live : s.ms = none) :
    Path base s [⟨base+176,4,[]⟩] (op176 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = op176 s := by
    evaluateScalar op176
    all_goals try rfl
  have p := one (off := 176) code (by decide +kernel) pc live dec176 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.HandshakeKeys.X86_64
