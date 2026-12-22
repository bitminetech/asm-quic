import Proofs.QuicSendVNX86Frame
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val}


theorem allOnes (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def op10 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-88}, flags := Flags.sub .q s.regs.rsp (88) s.flags, rip := s.rip+4#64}

theorem single10 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+10) (live : s.ms = none) :
    Path base s [⟨base+10,4,[]⟩] (op10 s) := by
  have h : step ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ s = op10 s := by
    evaluateScalar op10
    all_goals try rfl
  have p := one (off := 10) code (by decide +kernel) pc live dec10 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rdi}, rip := s.rip+3#64}

theorem single14 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+14) (live : s.ms = none) :
    Path base s [⟨base+14,3,[]⟩] (op14 s) := by
  have h : step ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩ s = op14 s := by
    evaluateScalar op14
    all_goals try rfl
  have p := one (off := 14) code (by decide +kernel) pc live dec14 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rsi}, rip := s.rip+3#64}

theorem single17 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,3,[]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live dec17 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rbp+8)}, rip := s.rip+4#64}

theorem single20 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,4,[(.read,s.regs.rbp+8,8)]⟩] (op20 s) := by
  have h : step ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 8}), 4⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live dec20 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op24 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.r13+s.mem.readSize .q (s.regs.rbp+24)}, flags := Flags.add .q s.regs.r13 (s.mem.readSize .q (s.regs.rbp+24)) s.flags, rip := s.rip+4#64}

theorem single24 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+24) (live : s.ms = none) :
    Path base s [⟨base+24,4,[(.read,s.regs.rbp+24,8)]⟩] (op24 s) := by
  have h : step ⟨.bin .add .q (.reg .r13) (.mem {base := some .rbp, disp := 24}), 4⟩ s = op24 s := by
    evaluateScalar op24
    all_goals try rfl
  have p := one (off := 24) code (by decide +kernel) pc live dec24 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op28 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.r13+11}, flags := Flags.add .q s.regs.r13 (11) s.flags, rip := s.rip+4#64}

theorem single28 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+28) (live : s.ms = none) :
    Path base s [⟨base+28,4,[]⟩] (op28 s) := by
  have h : step ⟨.bin .add .q (.reg .r13) (.imm 11), 4⟩ s = op28 s := by
    evaluateScalar op28
    all_goals try rfl
  have p := one (off := 28) code (by decide +kernel) pc live dec28 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op32 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13+71}, rip := s.rip+4#64}

theorem single32 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+32) (live : s.ms = none) :
    Path base s [⟨base+32,4,[]⟩] (op32 s) := by
  have h : step ⟨.lea .q .rsi {base := some .r13, disp := 71}, 4⟩ s = op32 s := by
    evaluateScalar op32
    all_goals try rfl
  have p := one (off := 32) code (by decide +kernel) pc live dec32 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op36 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rsi := s.regs.rsi &&& (-8)}, flags := Flags.logic .q (s.regs.rsi &&& (-8)) s.undefBit.1 s.flags, rip := s.rip+4#64}

theorem single36 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+36) (live : s.ms = none) :
    Path base s [⟨base+36,4,[]⟩] (op36 s) := by
  have h : step ⟨.bin .and .q (.reg .rsi) (.imm (-8)), 4⟩ s = op36 s := by
    evaluateScalar op36
    all_goals try rfl
  have p := one (off := 36) code (by decide +kernel) pc live dec36 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op40 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := 1}, rip := s.rip+5#64}

theorem single40 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+40) (live : s.ms = none) :
    Path base s [⟨base+40,5,[]⟩] (op40 s) := by
  have h : step ⟨.mov .d (.reg .rdi) (.imm 1), 5⟩ s = op40 s := by
    evaluateScalar op40
    all_goals try rfl
  have p := one (off := 40) code (by decide +kernel) pc live dec40 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op45 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) (s.regs.rdi), rip := s.rip+5#64}

theorem single45 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+45) (live : s.ms = none) :
    Path base s [⟨base+45,5,[(.write,s.regs.rsp+48,8)]⟩] (op45 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rdi), 5⟩ s = op45 s := by
    evaluateScalar op45
    all_goals try rfl
  have p := one (off := 45) code (by decide +kernel) pc live dec45 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op50 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) (s.regs.rsi), rip := s.rip+5#64}

theorem single50 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+50) (live : s.ms = none) :
    Path base s [⟨base+50,5,[(.write,s.regs.rsp+56,8)]⟩] (op50 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rsi), 5⟩ s = op50 s := by
    evaluateScalar op50
    all_goals try rfl
  have p := one (off := 50) code (by decide +kernel) pc live dec50 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op55 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.r14+8)}, rip := s.rip+4#64}

theorem single55 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+55) (live : s.ms = none) :
    Path base s [⟨base+55,4,[(.read,s.regs.r14+8,8)]⟩] (op55 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.mem {base := some .r14, disp := 8}), 4⟩ s = op55 s := by
    evaluateScalar op55
    all_goals try rfl
  have p := one (off := 55) code (by decide +kernel) pc live dec55 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op59 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+48}, rip := s.rip+5#64}

theorem single59 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+59) (live : s.ms = none) :
    Path base s [⟨base+59,5,[]⟩] (op59 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 48}, 5⟩ s = op59 s := by
    evaluateScalar op59
    all_goals try rfl
  have p := one (off := 59) code (by decide +kernel) pc live dec59 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op64 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+64}, rip := s.rip+5#64}

theorem single64 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+64) (live : s.ms = none) :
    Path base s [⟨base+64,5,[]⟩] (op64 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩ s = op64 s := by
    evaluateScalar op64
    all_goals try rfl
  have p := one (off := 64) code (by decide +kernel) pc live dec64 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op74 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single74 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+74) (live : s.ms = none) :
    Path base s [⟨base+74,3,[]⟩] (op74 s) := by
  have h : step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = op74 s := by
    evaluateScalar op74
    all_goals try rfl
  have p := one (off := 74) code (by decide +kernel) pc live dec74 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op83 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+64)}, rip := s.rip+5#64}

theorem single83 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+83) (live : s.ms = none) :
    Path base s [⟨base+83,5,[(.read,s.regs.rsp+64,8)]⟩] (op83 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 64}), 5⟩ s = op83 s := by
    evaluateScalar op83
    all_goals try rfl
  have p := one (off := 83) code (by decide +kernel) pc live dec83 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op88 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+s.mem.readSize .q (s.regs.r14+8)}, flags := Flags.add .q s.regs.rax (s.mem.readSize .q (s.regs.r14+8)) s.flags, rip := s.rip+4#64}

theorem single88 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+88) (live : s.ms = none) :
    Path base s [⟨base+88,4,[(.read,s.regs.r14+8,8)]⟩] (op88 s) := by
  have h : step ⟨.bin .add .q (.reg .rax) (.mem {base := some .r14, disp := 8}), 4⟩ s = op88 s := by
    evaluateScalar op88
    all_goals try rfl
  have p := one (off := 88) code (by decide +kernel) pc live dec88 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op92 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp) (s.regs.rax), rip := s.rip+4#64}

theorem single92 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+92) (live : s.ms = none) :
    Path base s [⟨base+92,4,[(.write,s.regs.rsp,8)]⟩] (op92 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ s = op92 s := by
    evaluateScalar op92
    all_goals try rfl
  have p := one (off := 92) code (by decide +kernel) pc live dec92 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op96 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r12+16)}, rip := s.rip+5#64}

theorem single96 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+96) (live : s.ms = none) :
    Path base s [⟨base+96,5,[(.read,s.regs.r12+16,8)]⟩] (op96 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 16}), 5⟩ s = op96 s := by
    evaluateScalar op96
    all_goals try rfl
  have p := one (off := 96) code (by decide +kernel) pc live dec96 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op101 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+16) (s.regs.rcx), rip := s.rip+4#64}

theorem single101 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+101) (live : s.ms = none) :
    Path base s [⟨base+101,4,[(.write,s.regs.rax+16,8)]⟩] (op101 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rax, disp := 16}) (.reg .rcx), 4⟩ s = op101 s := by
    evaluateScalar op101
    all_goals try rfl
  have p := one (off := 101) code (by decide +kernel) pc live dec101 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op105 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax+24}, rip := s.rip+4#64}

theorem single105 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+105) (live : s.ms = none) :
    Path base s [⟨base+105,4,[]⟩] (op105 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rax, disp := 24}, 4⟩ s = op105 s := by
    evaluateScalar op105
    all_goals try rfl
  have p := one (off := 105) code (by decide +kernel) pc live dec105 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op109 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12+24}, rip := s.rip+5#64}

theorem single109 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+109) (live : s.ms = none) :
    Path base s [⟨base+109,5,[]⟩] (op109 s) := by
  have h : step ⟨.lea .q .rsi {base := some .r12, disp := 24}, 5⟩ s = op109 s := by
    evaluateScalar op109
    all_goals try rfl
  have p := one (off := 109) code (by decide +kernel) pc live dec109 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op114 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 32}, rip := s.rip+5#64}

theorem single114 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+114) (live : s.ms = none) :
    Path base s [⟨base+114,5,[]⟩] (op114 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ s = op114 s := by
    evaluateScalar op114
    all_goals try rfl
  have p := one (off := 114) code (by decide +kernel) pc live dec114 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op119 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single119 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+119) (live : s.ms = none) :
    Path base s [⟨base+119,3,[]⟩] (op119 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op119 s := by
    evaluateScalar op119
    all_goals try rfl
  have p := one (off := 119) code (by decide +kernel) pc live dec119 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op122 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single122 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+122) (live : s.ms = none) :
    Path base s [⟨base+122,3,[]⟩] (op122 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op122 s := by
    evaluateScalar op122
    all_goals try rfl
  have p := one (off := 122) code (by decide +kernel) pc live dec122 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op125 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single125 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+125) (live : s.ms = none) :
    Path base s [⟨base+125,3,[]⟩] (op125 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op125 s := by
    evaluateScalar op125
    all_goals try rfl
  have p := one (off := 125) code (by decide +kernel) pc live dec125 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op130 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) (s.regs.rdx), rip := s.rip+5#64}

theorem single130 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+130) (live : s.ms = none) :
    Path base s [⟨base+130,5,[(.write,s.regs.rsp+32,8)]⟩] (op130 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩ s = op130 s := by
    evaluateScalar op130
    all_goals try rfl
  have p := one (off := 130) code (by decide +kernel) pc live dec130 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op135 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single135 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+135) (live : s.ms = none) :
    Path base s [⟨base+135,4,[]⟩] (op135 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op135 s := by
    evaluateScalar op135
    all_goals try rfl
  have p := one (off := 135) code (by decide +kernel) pc live dec135 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op139 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) (s.regs.rcx), rip := s.rip+5#64}

theorem single139 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+139) (live : s.ms = none) :
    Path base s [⟨base+139,5,[(.write,s.regs.rsp+40,8)]⟩] (op139 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩ s = op139 s := by
    evaluateScalar op139
    all_goals try rfl
  have p := one (off := 139) code (by decide +kernel) pc live dec139 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op144 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single144 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+144) (live : s.ms = none) :
    Path base s [⟨base+144,5,[]⟩] (op144 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s = op144 s := by
    evaluateScalar op144
    all_goals try rfl
  have p := one (off := 144) code (by decide +kernel) pc live dec144 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op154 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+32)}, rip := s.rip+5#64}

theorem single154 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+154) (live : s.ms = none) :
    Path base s [⟨base+154,5,[(.read,s.regs.rsp+32,8)]⟩] (op154 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ s = op154 s := by
    evaluateScalar op154
    all_goals try rfl
  have p := one (off := 154) code (by decide +kernel) pc live dec154 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op159 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5#64}

theorem single159 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+159) (live : s.ms = none) :
    Path base s [⟨base+159,5,[(.read,s.regs.rsp+40,8)]⟩] (op159 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op159 s := by
    evaluateScalar op159
    all_goals try rfl
  have p := one (off := 159) code (by decide +kernel) pc live dec159 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op166 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3#64}

theorem single166 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+166) (live : s.ms = none) :
    Path base s [⟨base+166,3,[]⟩] (op166 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op166 s := by
    evaluateScalar op166
    all_goals try rfl
  have p := one (off := 166) code (by decide +kernel) pc live dec166 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op171 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3#64}

theorem single171 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+171) (live : s.ms = none) :
    Path base s [⟨base+171,3,[]⟩] (op171 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op171 s := by
    evaluateScalar op171
    all_goals try rfl
  have p := one (off := 171) code (by decide +kernel) pc live dec171 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op174 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp)}, rip := s.rip+4#64}

theorem single174 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+174) (live : s.ms = none) :
    Path base s [⟨base+174,4,[(.read,s.regs.rsp,8)]⟩] (op174 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp}), 4⟩ s = op174 s := by
    evaluateScalar op174
    all_goals try rfl
  have p := one (off := 174) code (by decide +kernel) pc live dec174 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op178 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+56) (s.regs.r13), rip := s.rip+4#64}

theorem single178 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+178) (live : s.ms = none) :
    Path base s [⟨base+178,4,[(.write,s.regs.rax+56,8)]⟩] (op178 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rax, disp := 56}) (.reg .r13), 4⟩ s = op178 s := by
    evaluateScalar op178
    all_goals try rfl
  have p := one (off := 178) code (by decide +kernel) pc live dec178 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op182 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax+64}, rip := s.rip+4#64}

theorem single182 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+182) (live : s.ms = none) :
    Path base s [⟨base+182,4,[]⟩] (op182 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rax, disp := 64}, 4⟩ s = op182 s := by
    evaluateScalar op182
    all_goals try rfl
  have p := one (off := 182) code (by decide +kernel) pc live dec182 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op186 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) (s.regs.rdi), rip := s.rip+5#64}

theorem single186 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+186) (live : s.ms = none) :
    Path base s [⟨base+186,5,[(.write,s.regs.rsp+8,8)]⟩] (op186 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .rdi), 5⟩ s = op186 s := by
    evaluateScalar op186
    all_goals try rfl
  have p := one (off := 186) code (by decide +kernel) pc live dec186 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op191 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 1}, rip := s.rip+5#64}

theorem single191 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+191) (live : s.ms = none) :
    Path base s [⟨base+191,5,[]⟩] (op191 s) := by
  have h : step ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩ s = op191 s := by
    evaluateScalar op191
    all_goals try rfl
  have p := one (off := 191) code (by decide +kernel) pc live dec191 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op201 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5#64}

theorem single201 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+201) (live : s.ms = none) :
    Path base s [⟨base+201,5,[(.read,s.regs.rsp+8,8)]⟩] (op201 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op201 s := by
    evaluateScalar op201
    all_goals try rfl
  have p := one (off := 201) code (by decide +kernel) pc live dec201 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op206 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .b (s.regs.rax) ((s.mem.readSize .b (s.regs.rax) ||| 128) &&& 255#64), flags := Flags.logic .b ((s.mem.readSize .b (s.regs.rax) ||| 128) &&& 255#64) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single206 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+206) (live : s.ms = none) :
    Path base s [⟨base+206,3,[(.read,s.regs.rax,1),(.write,s.regs.rax,1)]⟩] (op206 s) := by
  have h : step ⟨.bin .or .b (.mem {base := some .rax}) (.imm (-128)), 3⟩ s = op206 s := by
    evaluateScalar op206
    all_goals try rfl
  have p := one (off := 206) code (by decide +kernel) pc live dec206 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op209 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rax+1) (0), rip := s.rip+7#64}

theorem single209 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+209) (live : s.ms = none) :
    Path base s [⟨base+209,7,[(.write,s.regs.rax+1,4)]⟩] (op209 s) := by
  have h : step ⟨.mov .d (.mem {base := some .rax, disp := 1}) (.imm 0), 7⟩ s = op209 s := by
    evaluateScalar op209
    all_goals try rfl
  have p := one (off := 209) code (by decide +kernel) pc live dec209 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op216 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rbp+24)}, rip := s.rip+4#64}

theorem single216 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+216) (live : s.ms = none) :
    Path base s [⟨base+216,4,[(.read,s.regs.rbp+24,8)]⟩] (op216 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 24}), 4⟩ s = op216 s := by
    evaluateScalar op216
    all_goals try rfl
  have p := one (off := 216) code (by decide +kernel) pc live dec216 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op220 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax+5) (s.regs.rdx &&& 255#64), rip := s.rip+3#64}

theorem single220 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+220) (live : s.ms = none) :
    Path base s [⟨base+220,3,[(.write,s.regs.rax+5,1)]⟩] (op220 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rax, disp := 5}) (.reg .rdx), 3⟩ s = op220 s := by
    evaluateScalar op220
    all_goals try rfl
  have p := one (off := 220) code (by decide +kernel) pc live dec220 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op223 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax+6}, rip := s.rip+4#64}

theorem single223 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+223) (live : s.ms = none) :
    Path base s [⟨base+223,4,[]⟩] (op223 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rax, disp := 6}, 4⟩ s = op223 s := by
    evaluateScalar op223
    all_goals try rfl
  have p := one (off := 223) code (by decide +kernel) pc live dec223 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op227 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rbp+16)}, rip := s.rip+4#64}

theorem single227 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+227) (live : s.ms = none) :
    Path base s [⟨base+227,4,[(.read,s.regs.rbp+16,8)]⟩] (op227 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp, disp := 16}), 4⟩ s = op227 s := by
    evaluateScalar op227
    all_goals try rfl
  have p := one (off := 227) code (by decide +kernel) pc live dec227 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op231 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single231 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+231) (live : s.ms = none) :
    Path base s [⟨base+231,3,[]⟩] (op231 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op231 s := by
    evaluateScalar op231
    all_goals try rfl
  have p := one (off := 231) code (by decide +kernel) pc live dec231 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op234 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single234 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+234) (live : s.ms = none) :
    Path base s [⟨base+234,3,[]⟩] (op234 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op234 s := by
    evaluateScalar op234
    all_goals try rfl
  have p := one (off := 234) code (by decide +kernel) pc live dec234 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op237 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single237 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+237) (live : s.ms = none) :
    Path base s [⟨base+237,3,[]⟩] (op237 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op237 s := by
    evaluateScalar op237
    all_goals try rfl
  have p := one (off := 237) code (by decide +kernel) pc live dec237 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op242 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) (s.regs.rdx), rip := s.rip+5#64}

theorem single242 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+242) (live : s.ms = none) :
    Path base s [⟨base+242,5,[(.write,s.regs.rsp+32,8)]⟩] (op242 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩ s = op242 s := by
    evaluateScalar op242
    all_goals try rfl
  have p := one (off := 242) code (by decide +kernel) pc live dec242 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op247 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single247 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+247) (live : s.ms = none) :
    Path base s [⟨base+247,4,[]⟩] (op247 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op247 s := by
    evaluateScalar op247
    all_goals try rfl
  have p := one (off := 247) code (by decide +kernel) pc live dec247 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op251 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) (s.regs.rcx), rip := s.rip+5#64}

theorem single251 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+251) (live : s.ms = none) :
    Path base s [⟨base+251,5,[(.write,s.regs.rsp+40,8)]⟩] (op251 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩ s = op251 s := by
    evaluateScalar op251
    all_goals try rfl
  have p := one (off := 251) code (by decide +kernel) pc live dec251 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op256 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single256 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+256) (live : s.ms = none) :
    Path base s [⟨base+256,5,[]⟩] (op256 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s = op256 s := by
    evaluateScalar op256
    all_goals try rfl
  have p := one (off := 256) code (by decide +kernel) pc live dec256 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op266 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+32)}, rip := s.rip+5#64}

theorem single266 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+266) (live : s.ms = none) :
    Path base s [⟨base+266,5,[(.read,s.regs.rsp+32,8)]⟩] (op266 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ s = op266 s := by
    evaluateScalar op266
    all_goals try rfl
  have p := one (off := 266) code (by decide +kernel) pc live dec266 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op271 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5#64}

theorem single271 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+271) (live : s.ms = none) :
    Path base s [⟨base+271,5,[(.read,s.regs.rsp+40,8)]⟩] (op271 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op271 s := by
    evaluateScalar op271
    all_goals try rfl
  have p := one (off := 271) code (by decide +kernel) pc live dec271 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op278 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3#64}

theorem single278 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+278) (live : s.ms = none) :
    Path base s [⟨base+278,3,[]⟩] (op278 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op278 s := by
    evaluateScalar op278
    all_goals try rfl
  have p := one (off := 278) code (by decide +kernel) pc live dec278 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op283 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3#64}

theorem single283 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+283) (live : s.ms = none) :
    Path base s [⟨base+283,3,[]⟩] (op283 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op283 s := by
    evaluateScalar op283
    all_goals try rfl
  have p := one (off := 283) code (by decide +kernel) pc live dec283 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op286 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rbp+8)}, rip := s.rip+4#64}

theorem single286 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+286) (live : s.ms = none) :
    Path base s [⟨base+286,4,[(.read,s.regs.rbp+8,8)]⟩] (op286 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rbp, disp := 8}), 4⟩ s = op286 s := by
    evaluateScalar op286
    all_goals try rfl
  have p := one (off := 286) code (by decide +kernel) pc live dec286 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op290 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax) (s.regs.rdx &&& 255#64), rip := s.rip+2#64}

theorem single290 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+290) (live : s.ms = none) :
    Path base s [⟨base+290,2,[(.write,s.regs.rax,1)]⟩] (op290 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rax}) (.reg .rdx), 2⟩ s = op290 s := by
    evaluateScalar op290
    all_goals try rfl
  have p := one (off := 290) code (by decide +kernel) pc live dec290 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op292 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax+1}, rip := s.rip+4#64}

theorem single292 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+292) (live : s.ms = none) :
    Path base s [⟨base+292,4,[]⟩] (op292 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rax, disp := 1}, 4⟩ s = op292 s := by
    evaluateScalar op292
    all_goals try rfl
  have p := one (off := 292) code (by decide +kernel) pc live dec292 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op296 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.mem.readSize .q (s.regs.rbp)}, rip := s.rip+4#64}

theorem single296 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+296) (live : s.ms = none) :
    Path base s [⟨base+296,4,[(.read,s.regs.rbp,8)]⟩] (op296 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.mem {base := some .rbp}), 4⟩ s = op296 s := by
    evaluateScalar op296
    all_goals try rfl
  have p := one (off := 296) code (by decide +kernel) pc live dec296 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op300 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single300 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+300) (live : s.ms = none) :
    Path base s [⟨base+300,3,[]⟩] (op300 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op300 s := by
    evaluateScalar op300
    all_goals try rfl
  have p := one (off := 300) code (by decide +kernel) pc live dec300 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op303 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single303 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+303) (live : s.ms = none) :
    Path base s [⟨base+303,3,[]⟩] (op303 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op303 s := by
    evaluateScalar op303
    all_goals try rfl
  have p := one (off := 303) code (by decide +kernel) pc live dec303 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op306 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single306 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+306) (live : s.ms = none) :
    Path base s [⟨base+306,3,[]⟩] (op306 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op306 s := by
    evaluateScalar op306
    all_goals try rfl
  have p := one (off := 306) code (by decide +kernel) pc live dec306 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op311 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) (s.regs.rdx), rip := s.rip+5#64}

theorem single311 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+311) (live : s.ms = none) :
    Path base s [⟨base+311,5,[(.write,s.regs.rsp+32,8)]⟩] (op311 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩ s = op311 s := by
    evaluateScalar op311
    all_goals try rfl
  have p := one (off := 311) code (by decide +kernel) pc live dec311 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op316 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single316 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+316) (live : s.ms = none) :
    Path base s [⟨base+316,4,[]⟩] (op316 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op316 s := by
    evaluateScalar op316
    all_goals try rfl
  have p := one (off := 316) code (by decide +kernel) pc live dec316 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op320 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) (s.regs.rcx), rip := s.rip+5#64}

theorem single320 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+320) (live : s.ms = none) :
    Path base s [⟨base+320,5,[(.write,s.regs.rsp+40,8)]⟩] (op320 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩ s = op320 s := by
    evaluateScalar op320
    all_goals try rfl
  have p := one (off := 320) code (by decide +kernel) pc live dec320 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op325 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single325 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+325) (live : s.ms = none) :
    Path base s [⟨base+325,5,[]⟩] (op325 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s = op325 s := by
    evaluateScalar op325
    all_goals try rfl
  have p := one (off := 325) code (by decide +kernel) pc live dec325 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op335 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+32)}, rip := s.rip+5#64}

theorem single335 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+335) (live : s.ms = none) :
    Path base s [⟨base+335,5,[(.read,s.regs.rsp+32,8)]⟩] (op335 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ s = op335 s := by
    evaluateScalar op335
    all_goals try rfl
  have p := one (off := 335) code (by decide +kernel) pc live dec335 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op340 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5#64}

theorem single340 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+340) (live : s.ms = none) :
    Path base s [⟨base+340,5,[(.read,s.regs.rsp+40,8)]⟩] (op340 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op340 s := by
    evaluateScalar op340
    all_goals try rfl
  have p := one (off := 340) code (by decide +kernel) pc live dec340 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op347 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3#64}

theorem single347 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+347) (live : s.ms = none) :
    Path base s [⟨base+347,3,[]⟩] (op347 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op347 s := by
    evaluateScalar op347
    all_goals try rfl
  have p := one (off := 347) code (by decide +kernel) pc live dec347 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op352 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3#64}

theorem single352 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+352) (live : s.ms = none) :
    Path base s [⟨base+352,3,[]⟩] (op352 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op352 s := by
    evaluateScalar op352
    all_goals try rfl
  have p := one (off := 352) code (by decide +kernel) pc live dec352 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op355 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rax) (16777216), rip := s.rip+6#64}

theorem single355 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+355) (live : s.ms = none) :
    Path base s [⟨base+355,6,[(.write,s.regs.rax,4)]⟩] (op355 s) := by
  have h : step ⟨.mov .d (.mem {base := some .rax}) (.imm 16777216), 6⟩ s = op355 s := by
    evaluateScalar op355
    all_goals try rfl
  have p := one (off := 355) code (by decide +kernel) pc live dec355 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op361 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+88}, flags := Flags.add .q s.regs.rsp (88) s.flags, rip := s.rip+4#64}

theorem single361 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+361) (live : s.ms = none) :
    Path base s [⟨base+361,4,[]⟩] (op361 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ s = op361 s := by
    evaluateScalar op361
    all_goals try rfl
  have p := one (off := 361) code (by decide +kernel) pc live dec361 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.SendVN.X86_64
