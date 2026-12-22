import Proofs.QuicDeriveSecretX86Child

namespace Quic.DeriveSecret.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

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
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec14 : decode ((x86Image.drop 14).take (width 14)) = some ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 14).take (width 14)) = [0x49,0x89,0xfc] by decide +kernel]
  rfl

def op14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi}, rip := s.rip+3}

theorem single14 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+14) (live : s.ms = none) :
    Path base s [⟨base+14,3,[]⟩] (op14 s) := by
  have h : step ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ s = op14 s := by
    evaluateScalar op14
    all_goals try rfl
  have p := one (off := 14) code (by decide +kernel) pc live dec14 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec17 : decode ((x86Image.drop 17).take (width 17)) = some ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ := by
  rw [show ((x86Image.drop 17).take (width 17)) = [0x49,0x89,0xf5] by decide +kernel]
  rfl

def op17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rsi}, rip := s.rip+3}

theorem single17 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,3,[]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live dec17 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec20 : decode ((x86Image.drop 20).take (width 20)) = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩ := by
  rw [show ((x86Image.drop 20).take (width 20)) = [0x48,0x89,0x14,0x24] by decide +kernel]
  rfl

def op20 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q s.regs.rsp s.regs.rdx, rip := s.rip+4}

theorem single20 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,4,[(.write,s.regs.rsp,8)]⟩] (op20 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rdx), 4⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live dec20 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec24 : decode ((x86Image.drop 24).take (width 24)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rcx), 5⟩ := by
  rw [show ((x86Image.drop 24).take (width 24)) = [0x48,0x89,0x4c,0x24,0x08] by decide +kernel]
  rfl

def op24 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) s.regs.rcx, rip := s.rip+5}

theorem single24 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+24) (live : s.ms = none) :
    Path base s [⟨base+24,5,[(.write,s.regs.rsp+8,8)]⟩] (op24 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rcx), 5⟩ s = op24 s := by
    evaluateScalar op24
    all_goals try rfl
  have p := one (off := 24) code (by decide +kernel) pc live dec24 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec29 : decode ((x86Image.drop 29).take (width 29)) = some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ := by
  rw [show ((x86Image.drop 29).take (width 29)) = [0x48,0x89,0xef] by decide +kernel]
  rfl

def op29 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp}, rip := s.rip+3}

theorem single29 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+29) (live : s.ms = none) :
    Path base s [⟨base+29,3,[]⟩] (op29 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ s = op29 s := by
    evaluateScalar op29
    all_goals try rfl
  have p := one (off := 29) code (by decide +kernel) pc live dec29 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec32 : decode ((x86Image.drop 32).take (width 32)) = some ⟨.call (.rel (-469)), 5⟩ := by
  rw [show ((x86Image.drop 32).take (width 32)) = [0xe8,0x2b,0xfe,0xff,0xff] by decide +kernel]
  rfl

theorem dec37 : decode ((x86Image.drop 37).take (width 37)) = some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ := by
  rw [show ((x86Image.drop 37).take (width 37)) = [0x4c,0x89,0xe7] by decide +kernel]
  rfl

def op37 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12}, rip := s.rip+3}

theorem single37 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+37) (live : s.ms = none) :
    Path base s [⟨base+37,3,[]⟩] (op37 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ s = op37 s := by
    evaluateScalar op37
    all_goals try rfl
  have p := one (off := 37) code (by decide +kernel) pc live dec37 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec40 : decode ((x86Image.drop 40).take (width 40)) = some ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ := by
  rw [show ((x86Image.drop 40).take (width 40)) = [0x4c,0x89,0xee] by decide +kernel]
  rfl

def op40 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13}, rip := s.rip+3}

theorem single40 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+40) (live : s.ms = none) :
    Path base s [⟨base+40,3,[]⟩] (op40 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ s = op40 s := by
    evaluateScalar op40
    all_goals try rfl
  have p := one (off := 40) code (by decide +kernel) pc live dec40 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec43 : decode ((x86Image.drop 43).take (width 43)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩ := by
  rw [show ((x86Image.drop 43).take (width 43)) = [0x48,0x8b,0x14,0x24] by decide +kernel]
  rfl

def op43 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q s.regs.rsp}, rip := s.rip+4}

theorem single43 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+43) (live : s.ms = none) :
    Path base s [⟨base+43,4,[(.read,s.regs.rsp,8)]⟩] (op43 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩ s = op43 s := by
    evaluateScalar op43
    all_goals try rfl
  have p := one (off := 43) code (by decide +kernel) pc live dec43 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec47 : decode ((x86Image.drop 47).take (width 47)) = some ⟨.lea .q .rcx {base := some .rbp, disp := 616}, 7⟩ := by
  rw [show ((x86Image.drop 47).take (width 47)) = [0x48,0x8d,0x8d,0x68,0x02,0x00,0x00] by decide +kernel]
  rfl

def op47 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rbp+616}, rip := s.rip+7}

theorem single47 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+47) (live : s.ms = none) :
    Path base s [⟨base+47,7,[]⟩] (op47 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rbp, disp := 616}, 7⟩ s = op47 s := by
    evaluateScalar op47
    all_goals try rfl
  have p := one (off := 47) code (by decide +kernel) pc live dec47 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec54 : decode ((x86Image.drop 54).take (width 54)) = some ⟨.mov .d (.reg .r8) (.imm 32), 6⟩ := by
  rw [show ((x86Image.drop 54).take (width 54)) = [0x41,0xb8,0x20,0x00,0x00,0x00] by decide +kernel]
  rfl

def op54 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := 32}, rip := s.rip+6}

theorem single54 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+54) (live : s.ms = none) :
    Path base s [⟨base+54,6,[]⟩] (op54 s) := by
  have h : step ⟨.mov .d (.reg .r8) (.imm 32), 6⟩ s = op54 s := by
    evaluateScalar op54
    all_goals try rfl
  have p := one (off := 54) code (by decide +kernel) pc live dec54 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec60 : decode ((x86Image.drop 60).take (width 60)) = some ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ := by
  rw [show ((x86Image.drop 60).take (width 60)) = [0x41,0xb9,0x20,0x00,0x00,0x00] by decide +kernel]
  rfl

def op60 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := 32}, rip := s.rip+6}

theorem single60 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+60) (live : s.ms = none) :
    Path base s [⟨base+60,6,[]⟩] (op60 s) := by
  have h : step ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ s = op60 s := by
    evaluateScalar op60
    all_goals try rfl
  have p := one (off := 60) code (by decide +kernel) pc live dec60 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec66 : decode ((x86Image.drop 66).take (width 66)) = some ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 8}), 5⟩ := by
  rw [show ((x86Image.drop 66).take (width 66)) = [0x4c,0x8b,0x54,0x24,0x08] by decide +kernel]
  rfl

def op66 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5}

theorem single66 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+66) (live : s.ms = none) :
    Path base s [⟨base+66,5,[(.read,s.regs.rsp+8,8)]⟩] (op66 s) := by
  have h : step ⟨.mov .q (.reg .r10) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op66 s := by
    evaluateScalar op66
    all_goals try rfl
  have p := one (off := 66) code (by decide +kernel) pc live dec66 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec71 : decode ((x86Image.drop 71).take (width 71)) = some ⟨.call (.rel (-17916)), 5⟩ := by
  rw [show ((x86Image.drop 71).take (width 71)) = [0xe8,0x04,0xba,0xff,0xff] by decide +kernel]
  rfl

theorem dec76 : decode ((x86Image.drop 76).take (width 76)) = some ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ := by
  rw [show ((x86Image.drop 76).take (width 76)) = [0x48,0x83,0xc4,0x28] by decide +kernel]
  rfl

def op76 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+40}, flags := Flags.add .q s.regs.rsp 40 s.flags, rip := s.rip+4}

theorem single76 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+76) (live : s.ms = none) :
    Path base s [⟨base+76,4,[]⟩] (op76 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = op76 s := by
    evaluateScalar op76
    all_goals try rfl
  have p := one (off := 76) code (by decide +kernel) pc live dec76 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

end Quic.DeriveSecret.X86_64
