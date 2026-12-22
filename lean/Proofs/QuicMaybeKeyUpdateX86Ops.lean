import Proofs.QuicMaybeKeyUpdateX86Frame

namespace Quic.MaybeKeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val}

theorem allOnes (x : BitVec 64) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

theorem dec0 : decode ((x86Image.drop 0).take (width 0)) = some ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ := by
  rw [show ((x86Image.drop 0).take (width 0)) = [0x48,0x83,0xec,0x08] by decide +kernel]
  rfl

def op0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, flags := Flags.sub .q s.regs.rsp 8 s.flags, rip := s.rip+4#64}

theorem single0 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+0) (live : s.ms = none) :
    Path base s [⟨base+0,4,[]⟩] (op0 s) := by
  have h : step ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ s = op0 s := by
    evaluateScalar op0
    all_goals try rfl
  have p := one (off := 0) code (by decide +kernel) pc live dec0 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec4 : decode ((x86Image.drop 4).take (width 4)) = some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 2), 5⟩ := by
  rw [show ((x86Image.drop 4).take (width 4)) = [0x48,0x83,0x7b,0x08,0x02] by decide +kernel]
  rfl

def op4 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+8)) 2 s.flags, rip := s.rip+5#64}

theorem single4 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+4) (live : s.ms = none) :
    Path base s [⟨base+4,5,[(.read,s.regs.rbx+8,8)]⟩] (op4 s) := by
  have h : step ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 8}) (.imm 2), 5⟩ s = op4 s := by
    evaluateScalar op4
    all_goals try rfl
  have p := one (off := 4) code (by decide +kernel) pc live dec4 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec9 : decode ((x86Image.drop 9).take (width 9)) = some ⟨.jcc .ne 88, 2⟩ := by
  rw [show ((x86Image.drop 9).take (width 9)) = [0x75,0x58] by decide +kernel]
  rfl

def op9 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+88) else {s with rip := s.rip+2#64}

theorem single9 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+9) (live : s.ms = none) :
    Path base s [⟨base+9,2,[]⟩] (op9 s) := by
  have h : step ⟨.jcc .ne 88, 2⟩ s = op9 s := by
    evaluateScalar op9
    all_goals try rfl
  have p := one (off := 9) code (by decide +kernel) pc live dec9 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec11 : decode ((x86Image.drop 11).take (width 11)) = some ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩ := by
  rw [show ((x86Image.drop 11).take (width 11)) = [0x48,0xf7,0x43,0x48,0x08,0x00,0x00,0x00] by decide +kernel]
  rfl

def op11 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q ((s.mem.readSize .q (s.regs.rbx+72)) &&& 8) s.undefBit.1 s.flags, rip := s.rip+8#64}

theorem single11 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+11) (live : s.ms = none) :
    Path base s [⟨base+11,8,[(.read,s.regs.rbx+72,8)]⟩] (op11 s) := by
  have h : step ⟨.bin .test .q (.mem {base := some .rbx, disp := 72}) (.imm 8), 8⟩ s = op11 s := by
    evaluateScalar op11
    all_goals try rfl
  have p := one (off := 11) code (by decide +kernel) pc live dec11 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec19 : decode ((x86Image.drop 19).take (width 19)) = some ⟨.jcc .e 78, 2⟩ := by
  rw [show ((x86Image.drop 19).take (width 19)) = [0x74,0x4e] by decide +kernel]
  rfl

def op19 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2#64+78) else {s with rip := s.rip+2#64}

theorem single19 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+19) (live : s.ms = none) :
    Path base s [⟨base+19,2,[]⟩] (op19 s) := by
  have h : step ⟨.jcc .e 78, 2⟩ s = op19 s := by
    evaluateScalar op19
    all_goals try rfl
  have p := one (off := 19) code (by decide +kernel) pc live dec19 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec21 : decode ((x86Image.drop 21).take (width 21)) = some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2008}) (.imm (-1)), 8⟩ := by
  rw [show ((x86Image.drop 21).take (width 21)) = [0x48,0x83,0xbb,0xd8,0x07,0x00,0x00,0xff] by decide +kernel]
  rfl

def op21 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+2008)) (-1) s.flags, rip := s.rip+8#64}

theorem single21 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+21) (live : s.ms = none) :
    Path base s [⟨base+21,8,[(.read,s.regs.rbx+2008,8)]⟩] (op21 s) := by
  have h : step ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2008}) (.imm (-1)), 8⟩ s = op21 s := by
    evaluateScalar op21
    all_goals try rfl
  have p := one (off := 21) code (by decide +kernel) pc live dec21 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec29 : decode ((x86Image.drop 29).take (width 29)) = some ⟨.jcc .ne 68, 2⟩ := by
  rw [show ((x86Image.drop 29).take (width 29)) = [0x75,0x44] by decide +kernel]
  rfl

def op29 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+68) else {s with rip := s.rip+2#64}

theorem single29 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+29) (live : s.ms = none) :
    Path base s [⟨base+29,2,[]⟩] (op29 s) := by
  have h : step ⟨.jcc .ne 68, 2⟩ s = op29 s := by
    evaluateScalar op29
    all_goals try rfl
  have p := one (off := 29) code (by decide +kernel) pc live dec29 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec31 : decode ((x86Image.drop 31).take (width 31)) = some ⟨.mov .q (.reg .rcx) (.mem {base := some .r15, disp := 200}), 7⟩ := by
  rw [show ((x86Image.drop 31).take (width 31)) = [0x49,0x8b,0x8f,0xc8,0x00,0x00,0x00] by decide +kernel]
  rfl

def op31 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := (s.mem.readSize .q (s.regs.r15+200))}, rip := s.rip+7#64}

theorem single31 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+31) (live : s.ms = none) :
    Path base s [⟨base+31,7,[(.read,s.regs.r15+200,8)]⟩] (op31 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .r15, disp := 200}), 7⟩ s = op31 s := by
    evaluateScalar op31
    all_goals try rfl
  have p := one (off := 31) code (by decide +kernel) pc live dec31 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec38 : decode ((x86Image.drop 38).take (width 38)) = some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ := by
  rw [show ((x86Image.drop 38).take (width 38)) = [0x48,0x85,0xc9] by decide +kernel]
  rfl

def op38 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rcx s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single38 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+38) (live : s.ms = none) :
    Path base s [⟨base+38,3,[]⟩] (op38 s) := by
  have h : step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ s = op38 s := by
    evaluateScalar op38
    all_goals try rfl
  have p := one (off := 38) code (by decide +kernel) pc live dec38 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec41 : decode ((x86Image.drop 41).take (width 41)) = some ⟨.jcc .ne 5, 2⟩ := by
  rw [show ((x86Image.drop 41).take (width 41)) = [0x75,0x05] by decide +kernel]
  rfl

def op41 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+5) else {s with rip := s.rip+2#64}

theorem single41 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+41) (live : s.ms = none) :
    Path base s [⟨base+41,2,[]⟩] (op41 s) := by
  have h : step ⟨.jcc .ne 5, 2⟩ s = op41 s := by
    evaluateScalar op41
    all_goals try rfl
  have p := one (off := 41) code (by decide +kernel) pc live dec41 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec43 : decode ((x86Image.drop 43).take (width 43)) = some ⟨.mov .d (.reg .rcx) (.imm 1000000), 5⟩ := by
  rw [show ((x86Image.drop 43).take (width 43)) = [0xb9,0x40,0x42,0x0f,0x00] by decide +kernel]
  rfl

def op43 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 1000000}, rip := s.rip+5#64}

theorem single43 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+43) (live : s.ms = none) :
    Path base s [⟨base+43,5,[]⟩] (op43 s) := by
  have h : step ⟨.mov .d (.reg .rcx) (.imm 1000000), 5⟩ s = op43 s := by
    evaluateScalar op43
    all_goals try rfl
  have p := one (off := 43) code (by decide +kernel) pc live dec43 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec48 : decode ((x86Image.drop 48).take (width 48)) = some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2016}) (.reg .rcx), 7⟩ := by
  rw [show ((x86Image.drop 48).take (width 48)) = [0x48,0x39,0x8b,0xe0,0x07,0x00,0x00] by decide +kernel]
  rfl

def op48 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+2016)) s.regs.rcx s.flags, rip := s.rip+7#64}

theorem single48 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+48) (live : s.ms = none) :
    Path base s [⟨base+48,7,[(.read,s.regs.rbx+2016,8)]⟩] (op48 s) := by
  have h : step ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 2016}) (.reg .rcx), 7⟩ s = op48 s := by
    evaluateScalar op48
    all_goals try rfl
  have p := one (off := 48) code (by decide +kernel) pc live dec48 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec55 : decode ((x86Image.drop 55).take (width 55)) = some ⟨.jcc .b 42, 2⟩ := by
  rw [show ((x86Image.drop 55).take (width 55)) = [0x72,0x2a] by decide +kernel]
  rfl

def op55 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2#64+42) else {s with rip := s.rip+2#64}

theorem single55 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+55) (live : s.ms = none) :
    Path base s [⟨base+55,2,[]⟩] (op55 s) := by
  have h : step ⟨.jcc .b 42, 2⟩ s = op55 s := by
    evaluateScalar op55
    all_goals try rfl
  have p := one (off := 55) code (by decide +kernel) pc live dec55 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec57 : decode ((x86Image.drop 57).take (width 57)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 1352}), 7⟩ := by
  rw [show ((x86Image.drop 57).take (width 57)) = [0x48,0x8b,0x83,0x48,0x05,0x00,0x00] by decide +kernel]
  rfl

def op57 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := (s.mem.readSize .q (s.regs.rbx+1352))}, rip := s.rip+7#64}

theorem single57 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+57) (live : s.ms = none) :
    Path base s [⟨base+57,7,[(.read,s.regs.rbx+1352,8)]⟩] (op57 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 1352}), 7⟩ s = op57 s := by
    evaluateScalar op57
    all_goals try rfl
  have p := one (off := 57) code (by decide +kernel) pc live dec57 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec64 : decode ((x86Image.drop 64).take (width 64)) = some ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ := by
  rw [show ((x86Image.drop 64).take (width 64)) = [0x48,0x83,0xf8,0xff] by decide +kernel]
  rfl

def op64 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (-1) s.flags, rip := s.rip+4#64}

theorem single64 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+64) (live : s.ms = none) :
    Path base s [⟨base+64,4,[]⟩] (op64 s) := by
  have h : step ⟨.bin .cmp .q (.reg .rax) (.imm (-1)), 4⟩ s = op64 s := by
    evaluateScalar op64
    all_goals try rfl
  have p := one (off := 64) code (by decide +kernel) pc live dec64 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec68 : decode ((x86Image.drop 68).take (width 68)) = some ⟨.jcc .e 29, 2⟩ := by
  rw [show ((x86Image.drop 68).take (width 68)) = [0x74,0x1d] by decide +kernel]
  rfl

def op68 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2#64+29) else {s with rip := s.rip+2#64}

theorem single68 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+68) (live : s.ms = none) :
    Path base s [⟨base+68,2,[]⟩] (op68 s) := by
  have h : step ⟨.jcc .e 29, 2⟩ s = op68 s := by
    evaluateScalar op68
    all_goals try rfl
  have p := one (off := 68) code (by decide +kernel) pc live dec68 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec70 : decode ((x86Image.drop 70).take (width 70)) = some ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 2024}), 7⟩ := by
  rw [show ((x86Image.drop 70).take (width 70)) = [0x48,0x3b,0x83,0xe8,0x07,0x00,0x00] by decide +kernel]
  rfl

def op70 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbx+2024)) s.flags, rip := s.rip+7#64}

theorem single70 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+70) (live : s.ms = none) :
    Path base s [⟨base+70,7,[(.read,s.regs.rbx+2024,8)]⟩] (op70 s) := by
  have h : step ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbx, disp := 2024}), 7⟩ s = op70 s := by
    evaluateScalar op70
    all_goals try rfl
  have p := one (off := 70) code (by decide +kernel) pc live dec70 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec77 : decode ((x86Image.drop 77).take (width 77)) = some ⟨.jcc .b 20, 2⟩ := by
  rw [show ((x86Image.drop 77).take (width 77)) = [0x72,0x14] by decide +kernel]
  rfl

def op77 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2#64+20) else {s with rip := s.rip+2#64}

theorem single77 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+77) (live : s.ms = none) :
    Path base s [⟨base+77,2,[]⟩] (op77 s) := by
  have h : step ⟨.jcc .b 20, 2⟩ s = op77 s := by
    evaluateScalar op77
    all_goals try rfl
  have p := one (off := 77) code (by decide +kernel) pc live dec77 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec79 : decode ((x86Image.drop 79).take (width 79)) = some ⟨.call (.rel (-54164)), 5⟩ := by
  rw [show ((x86Image.drop 79).take (width 79)) = [0xe8,0x6c,0x2c,0xff,0xff] by decide +kernel]
  rfl

theorem dec84 : decode ((x86Image.drop 84).take (width 84)) = some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ := by
  rw [show ((x86Image.drop 84).take (width 84)) = [0x48,0x89,0xdf] by decide +kernel]
  rfl

def op84 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx}, rip := s.rip+3#64}

theorem single84 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+84) (live : s.ms = none) :
    Path base s [⟨base+84,3,[]⟩] (op84 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩ s = op84 s := by
    evaluateScalar op84
    all_goals try rfl
  have p := one (off := 84) code (by decide +kernel) pc live dec84 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec87 : decode ((x86Image.drop 87).take (width 87)) = some ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩ := by
  rw [show ((x86Image.drop 87).take (width 87)) = [0x49,0x8d,0xb7,0xd0,0x00,0x00,0x00] by decide +kernel]
  rfl

def op87 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r15+208}, rip := s.rip+7#64}

theorem single87 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+87) (live : s.ms = none) :
    Path base s [⟨base+87,7,[]⟩] (op87 s) := by
  have h : step ⟨.lea .q .rsi {base := some .r15, disp := 208}, 7⟩ s = op87 s := by
    evaluateScalar op87
    all_goals try rfl
  have p := one (off := 87) code (by decide +kernel) pc live dec87 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec94 : decode ((x86Image.drop 94).take (width 94)) = some ⟨.call (.rel 13), 5⟩ := by
  rw [show ((x86Image.drop 94).take (width 94)) = [0xe8,0x0d,0x00,0x00,0x00] by decide +kernel]
  rfl

theorem dec99 : decode ((x86Image.drop 99).take (width 99)) = some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ := by
  rw [show ((x86Image.drop 99).take (width 99)) = [0x48,0x83,0xc4,0x08] by decide +kernel]
  rfl

def op99 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+8}, flags := Flags.add .q s.regs.rsp 8 s.flags, rip := s.rip+4#64}

theorem single99 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+99) (live : s.ms = none) :
    Path base s [⟨base+99,4,[]⟩] (op99 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ s = op99 s := by
    evaluateScalar op99
    all_goals try rfl
  have p := one (off := 99) code (by decide +kernel) pc live dec99 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec103 : decode ((x86Image.drop 103).take (width 103)) = some ⟨.ret, 1⟩ := by
  rw [show ((x86Image.drop 103).take (width 103)) = [0xc3] by decide +kernel]
  rfl

end Quic.MaybeKeyUpdate.X86_64
