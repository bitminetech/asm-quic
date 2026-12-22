import Proofs.QuicKeyUpdateX86Scalar

namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val}




set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

theorem dec14 : decode ((x86Image.drop 14).take (width 14)) = some ⟨.lea .q .r12 {base := some .rbx, disp := 1336}, 7⟩ := by
  rw [show ((x86Image.drop 14).take (width 14)) = [0x4c,0x8d,0xa3,0x38,0x05,0x00,0x00] by decide +kernel]
  rfl

def op14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rbx+1336}, rip := s.rip+7#64}

theorem single14 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+14) (live : s.ms = none) :
    Path base s [⟨base+14,7,[]⟩] (op14 s) := by
  have h : step ⟨.lea .q .r12 {base := some .rbx, disp := 1336}, 7⟩ s = op14 s := by
    evaluateScalar op14
    all_goals try rfl
  have p := one (off := 14) code (by decide +kernel) pc live dec14 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec21 : decode ((x86Image.drop 21).take (width 21)) = some ⟨.lea .q .rdi {base := some .rbx, disp := 1944}, 7⟩ := by
  rw [show ((x86Image.drop 21).take (width 21)) = [0x48,0x8d,0xbb,0x98,0x07,0x00,0x00] by decide +kernel]
  rfl

def op21 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx+1944}, rip := s.rip+7#64}

theorem single21 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+21) (live : s.ms = none) :
    Path base s [⟨base+21,7,[]⟩] (op21 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbx, disp := 1944}, 7⟩ s = op21 s := by
    evaluateScalar op21
    all_goals try rfl
  have p := one (off := 21) code (by decide +kernel) pc live dec21 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec28 : decode ((x86Image.drop 28).take (width 28)) = some ⟨.lea .q .rsi {base := some .r12, disp := 272}, 8⟩ := by
  rw [show ((x86Image.drop 28).take (width 28)) = [0x49,0x8d,0xb4,0x24,0x10,0x01,0x00,0x00] by decide +kernel]
  rfl

def op28 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12+272}, rip := s.rip+8#64}

theorem single28 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+28) (live : s.ms = none) :
    Path base s [⟨base+28,8,[]⟩] (op28 s) := by
  have h : step ⟨.lea .q .rsi {base := some .r12, disp := 272}, 8⟩ s = op28 s := by
    evaluateScalar op28
    all_goals try rfl
  have p := one (off := 28) code (by decide +kernel) pc live dec28 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec36 : decode ((x86Image.drop 36).take (width 36)) = some ⟨.mov .d (.reg .rdx) (.imm 48), 5⟩ := by
  rw [show ((x86Image.drop 36).take (width 36)) = [0xba,0x30,0x00,0x00,0x00] by decide +kernel]
  rfl

def op36 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 48}, rip := s.rip+5#64}

theorem single36 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+36) (live : s.ms = none) :
    Path base s [⟨base+36,5,[]⟩] (op36 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 48), 5⟩ s = op36 s := by
    evaluateScalar op36
    all_goals try rfl
  have p := one (off := 36) code (by decide +kernel) pc live dec36 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec41 : decode ((x86Image.drop 41).take (width 41)) = some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 41).take (width 41)) = [0x48,0x89,0xf9] by decide +kernel]
  rfl

def op41 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single41 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+41) (live : s.ms = none) :
    Path base s [⟨base+41,3,[]⟩] (op41 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op41 s := by
    evaluateScalar op41
    all_goals try rfl
  have p := one (off := 41) code (by decide +kernel) pc live dec41 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec44 : decode ((x86Image.drop 44).take (width 44)) = some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show ((x86Image.drop 44).take (width 44)) = [0x48,0x09,0xf1] by decide +kernel]
  rfl

def op44 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single44 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+44) (live : s.ms = none) :
    Path base s [⟨base+44,3,[]⟩] (op44 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op44 s := by
    evaluateScalar op44
    all_goals try rfl
  have p := one (off := 44) code (by decide +kernel) pc live dec44 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec47 : decode ((x86Image.drop 47).take (width 47)) = some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show ((x86Image.drop 47).take (width 47)) = [0xf6,0xc1,0x07] by decide +kernel]
  rfl

def op47 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single47 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+47) (live : s.ms = none) :
    Path base s [⟨base+47,3,[]⟩] (op47 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op47 s := by
    evaluateScalar op47
    all_goals try rfl
  have p := one (off := 47) code (by decide +kernel) pc live dec47 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec50 : decode ((x86Image.drop 50).take (width 50)) = some ⟨.jcc .ne 36, 2⟩ := by
  rw [show ((x86Image.drop 50).take (width 50)) = [0x75,0x24] by decide +kernel]
  rfl

def op50 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+36) else {s with rip := s.rip+2#64}

theorem single50 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+50) (live : s.ms = none) :
    Path base s [⟨base+50,2,[]⟩] (op50 s) := by
  have h : step ⟨.jcc .ne 36, 2⟩ s = op50 s := by
    evaluateScalar op50
    all_goals try rfl
  have p := one (off := 50) code (by decide +kernel) pc live dec50 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec52 : decode ((x86Image.drop 52).take (width 52)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩ := by
  rw [show ((x86Image.drop 52).take (width 52)) = [0x48,0x89,0x54,0x24,0x40] by decide +kernel]
  rfl

def op52 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) (s.regs.rdx), rip := s.rip+5#64}

theorem single52 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+52) (live : s.ms = none) :
    Path base s [⟨base+52,5,[(.write,s.regs.rsp+64,8)]⟩] (op52 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩ s = op52 s := by
    evaluateScalar op52
    all_goals try rfl
  have p := one (off := 52) code (by decide +kernel) pc live dec52 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec57 : decode ((x86Image.drop 57).take (width 57)) = some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show ((x86Image.drop 57).take (width 57)) = [0x48,0x8d,0x0c,0x17] by decide +kernel]
  rfl

def op57 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single57 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+57) (live : s.ms = none) :
    Path base s [⟨base+57,4,[]⟩] (op57 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op57 s := by
    evaluateScalar op57
    all_goals try rfl
  have p := one (off := 57) code (by decide +kernel) pc live dec57 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec61 : decode ((x86Image.drop 61).take (width 61)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩ := by
  rw [show ((x86Image.drop 61).take (width 61)) = [0x48,0x89,0x4c,0x24,0x48] by decide +kernel]
  rfl

def op61 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) (s.regs.rcx), rip := s.rip+5#64}

theorem single61 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+61) (live : s.ms = none) :
    Path base s [⟨base+61,5,[(.write,s.regs.rsp+72,8)]⟩] (op61 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩ s = op61 s := by
    evaluateScalar op61
    all_goals try rfl
  have p := one (off := 61) code (by decide +kernel) pc live dec61 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec66 : decode ((x86Image.drop 66).take (width 66)) = some ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩ := by
  rw [show ((x86Image.drop 66).take (width 66)) = [0x48,0x8d,0x54,0x24,0x40] by decide +kernel]
  rfl

def op66 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+64}, rip := s.rip+5#64}

theorem single66 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+66) (live : s.ms = none) :
    Path base s [⟨base+66,5,[]⟩] (op66 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩ s = op66 s := by
    evaluateScalar op66
    all_goals try rfl
  have p := one (off := 66) code (by decide +kernel) pc live dec66 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec71 : decode ((x86Image.drop 71).take (width 71)) = some ⟨.call (.rel (-21068)), 5⟩ := by
  rw [show ((x86Image.drop 71).take (width 71)) = [0xe8,0xb4,0xad,0xff,0xff] by decide +kernel]
  rfl

theorem dec76 : decode ((x86Image.drop 76).take (width 76)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ := by
  rw [show ((x86Image.drop 76).take (width 76)) = [0x48,0x8b,0x54,0x24,0x40] by decide +kernel]
  rfl

def op76 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+64)}, rip := s.rip+5#64}

theorem single76 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+76) (live : s.ms = none) :
    Path base s [⟨base+76,5,[(.read,s.regs.rsp+64,8)]⟩] (op76 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ s = op76 s := by
    evaluateScalar op76
    all_goals try rfl
  have p := one (off := 76) code (by decide +kernel) pc live dec76 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec81 : decode ((x86Image.drop 81).take (width 81)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩ := by
  rw [show ((x86Image.drop 81).take (width 81)) = [0x48,0x8b,0x44,0x24,0x48] by decide +kernel]
  rfl

def op81 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+72)}, rip := s.rip+5#64}

theorem single81 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+81) (live : s.ms = none) :
    Path base s [⟨base+81,5,[(.read,s.regs.rsp+72,8)]⟩] (op81 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩ s = op81 s := by
    evaluateScalar op81
    all_goals try rfl
  have p := one (off := 81) code (by decide +kernel) pc live dec81 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec86 : decode ((x86Image.drop 86).take (width 86)) = some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show ((x86Image.drop 86).take (width 86)) = [0xeb,0x08] by decide +kernel]
  rfl

def op86 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single86 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+86) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+86,2,[]⟩] (op86 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op86 s := by
    clear pc
    evaluateScalar op86
    all_goals try rfl
  have p := one (off := 86) code (by decide +kernel) pc live dec86 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec96 : decode ((x86Image.drop 96).take (width 96)) = some ⟨.lea .q .rdi {base := some .r12, disp := 272}, 8⟩ := by
  rw [show ((x86Image.drop 96).take (width 96)) = [0x49,0x8d,0xbc,0x24,0x10,0x01,0x00,0x00] by decide +kernel]
  rfl

def op96 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12+272}, rip := s.rip+8#64}

theorem single96 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+96) (live : s.ms = none) :
    Path base s [⟨base+96,8,[]⟩] (op96 s) := by
  have h : step ⟨.lea .q .rdi {base := some .r12, disp := 272}, 8⟩ s = op96 s := by
    evaluateScalar op96
    all_goals try rfl
  have p := one (off := 96) code (by decide +kernel) pc live dec96 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec104 : decode ((x86Image.drop 104).take (width 104)) = some ⟨.lea .q .rsi {base := some .rbx, disp := 1896}, 7⟩ := by
  rw [show ((x86Image.drop 104).take (width 104)) = [0x48,0x8d,0xb3,0x68,0x07,0x00,0x00] by decide +kernel]
  rfl

def op104 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx+1896}, rip := s.rip+7#64}

theorem single104 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+104) (live : s.ms = none) :
    Path base s [⟨base+104,7,[]⟩] (op104 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbx, disp := 1896}, 7⟩ s = op104 s := by
    evaluateScalar op104
    all_goals try rfl
  have p := one (off := 104) code (by decide +kernel) pc live dec104 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec111 : decode ((x86Image.drop 111).take (width 111)) = some ⟨.mov .d (.reg .rdx) (.imm 48), 5⟩ := by
  rw [show ((x86Image.drop 111).take (width 111)) = [0xba,0x30,0x00,0x00,0x00] by decide +kernel]
  rfl

def op111 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 48}, rip := s.rip+5#64}

theorem single111 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+111) (live : s.ms = none) :
    Path base s [⟨base+111,5,[]⟩] (op111 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 48), 5⟩ s = op111 s := by
    evaluateScalar op111
    all_goals try rfl
  have p := one (off := 111) code (by decide +kernel) pc live dec111 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec116 : decode ((x86Image.drop 116).take (width 116)) = some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 116).take (width 116)) = [0x48,0x89,0xf9] by decide +kernel]
  rfl

def op116 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single116 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+116) (live : s.ms = none) :
    Path base s [⟨base+116,3,[]⟩] (op116 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op116 s := by
    evaluateScalar op116
    all_goals try rfl
  have p := one (off := 116) code (by decide +kernel) pc live dec116 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec119 : decode ((x86Image.drop 119).take (width 119)) = some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show ((x86Image.drop 119).take (width 119)) = [0x48,0x09,0xf1] by decide +kernel]
  rfl

def op119 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single119 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+119) (live : s.ms = none) :
    Path base s [⟨base+119,3,[]⟩] (op119 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op119 s := by
    evaluateScalar op119
    all_goals try rfl
  have p := one (off := 119) code (by decide +kernel) pc live dec119 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec122 : decode ((x86Image.drop 122).take (width 122)) = some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show ((x86Image.drop 122).take (width 122)) = [0xf6,0xc1,0x07] by decide +kernel]
  rfl

def op122 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single122 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+122) (live : s.ms = none) :
    Path base s [⟨base+122,3,[]⟩] (op122 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op122 s := by
    evaluateScalar op122
    all_goals try rfl
  have p := one (off := 122) code (by decide +kernel) pc live dec122 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec125 : decode ((x86Image.drop 125).take (width 125)) = some ⟨.jcc .ne 36, 2⟩ := by
  rw [show ((x86Image.drop 125).take (width 125)) = [0x75,0x24] by decide +kernel]
  rfl

def op125 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+36) else {s with rip := s.rip+2#64}

theorem single125 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+125) (live : s.ms = none) :
    Path base s [⟨base+125,2,[]⟩] (op125 s) := by
  have h : step ⟨.jcc .ne 36, 2⟩ s = op125 s := by
    evaluateScalar op125
    all_goals try rfl
  have p := one (off := 125) code (by decide +kernel) pc live dec125 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec127 : decode ((x86Image.drop 127).take (width 127)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩ := by
  rw [show ((x86Image.drop 127).take (width 127)) = [0x48,0x89,0x54,0x24,0x40] by decide +kernel]
  rfl

def op127 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) (s.regs.rdx), rip := s.rip+5#64}

theorem single127 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+127) (live : s.ms = none) :
    Path base s [⟨base+127,5,[(.write,s.regs.rsp+64,8)]⟩] (op127 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩ s = op127 s := by
    evaluateScalar op127
    all_goals try rfl
  have p := one (off := 127) code (by decide +kernel) pc live dec127 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec132 : decode ((x86Image.drop 132).take (width 132)) = some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show ((x86Image.drop 132).take (width 132)) = [0x48,0x8d,0x0c,0x17] by decide +kernel]
  rfl

def op132 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single132 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+132) (live : s.ms = none) :
    Path base s [⟨base+132,4,[]⟩] (op132 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op132 s := by
    evaluateScalar op132
    all_goals try rfl
  have p := one (off := 132) code (by decide +kernel) pc live dec132 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec136 : decode ((x86Image.drop 136).take (width 136)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩ := by
  rw [show ((x86Image.drop 136).take (width 136)) = [0x48,0x89,0x4c,0x24,0x48] by decide +kernel]
  rfl

def op136 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) (s.regs.rcx), rip := s.rip+5#64}

theorem single136 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+136) (live : s.ms = none) :
    Path base s [⟨base+136,5,[(.write,s.regs.rsp+72,8)]⟩] (op136 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩ s = op136 s := by
    evaluateScalar op136
    all_goals try rfl
  have p := one (off := 136) code (by decide +kernel) pc live dec136 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec141 : decode ((x86Image.drop 141).take (width 141)) = some ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩ := by
  rw [show ((x86Image.drop 141).take (width 141)) = [0x48,0x8d,0x54,0x24,0x40] by decide +kernel]
  rfl

def op141 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+64}, rip := s.rip+5#64}

theorem single141 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+141) (live : s.ms = none) :
    Path base s [⟨base+141,5,[]⟩] (op141 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩ s = op141 s := by
    evaluateScalar op141
    all_goals try rfl
  have p := one (off := 141) code (by decide +kernel) pc live dec141 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec146 : decode ((x86Image.drop 146).take (width 146)) = some ⟨.call (.rel (-21143)), 5⟩ := by
  rw [show ((x86Image.drop 146).take (width 146)) = [0xe8,0x69,0xad,0xff,0xff] by decide +kernel]
  rfl

theorem dec151 : decode ((x86Image.drop 151).take (width 151)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ := by
  rw [show ((x86Image.drop 151).take (width 151)) = [0x48,0x8b,0x54,0x24,0x40] by decide +kernel]
  rfl

def op151 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+64)}, rip := s.rip+5#64}

theorem single151 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+151) (live : s.ms = none) :
    Path base s [⟨base+151,5,[(.read,s.regs.rsp+64,8)]⟩] (op151 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ s = op151 s := by
    evaluateScalar op151
    all_goals try rfl
  have p := one (off := 151) code (by decide +kernel) pc live dec151 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec156 : decode ((x86Image.drop 156).take (width 156)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩ := by
  rw [show ((x86Image.drop 156).take (width 156)) = [0x48,0x8b,0x44,0x24,0x48] by decide +kernel]
  rfl

def op156 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+72)}, rip := s.rip+5#64}

theorem single156 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+156) (live : s.ms = none) :
    Path base s [⟨base+156,5,[(.read,s.regs.rsp+72,8)]⟩] (op156 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩ s = op156 s := by
    evaluateScalar op156
    all_goals try rfl
  have p := one (off := 156) code (by decide +kernel) pc live dec156 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec161 : decode ((x86Image.drop 161).take (width 161)) = some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show ((x86Image.drop 161).take (width 161)) = [0xeb,0x08] by decide +kernel]
  rfl

def op161 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single161 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+161) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+161,2,[]⟩] (op161 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op161 s := by
    clear pc
    evaluateScalar op161
    all_goals try rfl
  have p := one (off := 161) code (by decide +kernel) pc live dec161 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.KeyUpdate.X86_64
