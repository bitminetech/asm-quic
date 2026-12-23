import Proofs.QuicUnprotectX86Restore
import Proofs.QuicInitialDeriveAllocation

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

def spot (s : Cpu) (k : Nat) := atByte (bottom s) k

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def op14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rdi}, rip := s.rip+3#64}

theorem single14 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+14) (live : s.ms = none) :
    Path base s [⟨base+14,3,[]⟩] (op14 s) := by
  have h : step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ s = op14 s := by
    evaluateScalar op14
    all_goals try rfl
  have p := one (off := 14) code (by decide +kernel) pc live (dec14 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rsi}, rip := s.rip+3#64}

theorem single17 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,3,[]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live (dec17 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdx}, rip := s.rip+3#64}

theorem single20 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,3,[]⟩] (op20 s) := by
  have h : step ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live (dec20 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rcx}, rip := s.rip+3#64}

theorem single23 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+23) (live : s.ms = none) :
    Path base s [⟨base+23,3,[]⟩] (op23 s) := by
  have h : step ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩ s = op23 s := by
    evaluateScalar op23
    all_goals try rfl
  have p := one (off := 23) code (by decide +kernel) pc live (dec23 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op26 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) (s.regs.r8), rip := s.rip+5#64}

theorem single26 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+26) (live : s.ms = none) :
    Path base s [⟨base+26,5,[(.write,s.regs.rsp+8,8)]⟩] (op26 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r8), 5⟩ s = op26 s := by
    evaluateScalar op26
    all_goals try rfl
  have p := one (off := 26) code (by decide +kernel) pc live (dec26 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op31 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 3}, rip := s.rip+5#64}

theorem single31 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+31) (live : s.ms = none) :
    Path base s [⟨base+31,5,[]⟩] (op31 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.imm 3), 5⟩ s = op31 s := by
    evaluateScalar op31
    all_goals try rfl
  have p := one (off := 31) code (by decide +kernel) pc live (dec31 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op36 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r13}, rip := s.rip+3#64}

theorem single36 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+36) (live : s.ms = none) :
    Path base s [⟨base+36,3,[]⟩] (op36 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ s = op36 s := by
    evaluateScalar op36
    all_goals try rfl
  have p := one (off := 36) code (by decide +kernel) pc live (dec36 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op39 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-20}, flags := Flags.sub .q s.regs.rcx 20 s.flags, rip := s.rip+4#64}

theorem single39 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+39) (live : s.ms = none) :
    Path base s [⟨base+39,4,[]⟩] (op39 s) := by
  have h : step ⟨.bin .sub .q (.reg .rcx) (.imm 20), 4⟩ s = op39 s := by
    evaluateScalar op39
    all_goals try rfl
  have p := one (off := 39) code (by decide +kernel) pc live (dec39 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op43 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6#64+234) else {s with rip := s.rip+6#64}

theorem single43 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+43) (live : s.ms = none) :
    Path base s [⟨base+43,6,[]⟩] (op43 s) := by
  have h : step ⟨.jcc .b 234, 6⟩ s = op43 s := by
    evaluateScalar op43
    all_goals try rfl
  have p := one (off := 43) code (by decide +kernel) pc live (dec43 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op49 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.rcx s.flags, rip := s.rip+3#64}

theorem single49 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+49) (live : s.ms = none) :
    Path base s [⟨base+49,3,[]⟩] (op49 s) := by
  have h : step ⟨.bin .cmp .q (.reg .r12) (.reg .rcx), 3⟩ s = op49 s := by
    evaluateScalar op49
    all_goals try rfl
  have p := one (off := 49) code (by decide +kernel) pc live (dec49 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op52 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6#64+225) else {s with rip := s.rip+6#64}

theorem single52 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+52) (live : s.ms = none) :
    Path base s [⟨base+52,6,[]⟩] (op52 s) := by
  have h : step ⟨.jcc .a 225, 6⟩ s = op52 s := by
    evaluateScalar op52
    all_goals try rfl
  have p := one (off := 52) code (by decide +kernel) pc live (dec52 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op58 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5#64}

theorem single58 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+58) (live : s.ms = none) :
    Path base s [⟨base+58,5,[(.read,s.regs.rsp+8,8)]⟩] (op58 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op58 s := by
    evaluateScalar op58
    all_goals try rfl
  have p := one (off := 58) code (by decide +kernel) pc live (dec58 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op63 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rcx+3368}, rip := s.rip+7#64}

theorem single63 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+63) (live : s.ms = none) :
    Path base s [⟨base+63,7,[]⟩] (op63 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rcx, disp := 3368}, 7⟩ s = op63 s := by
    evaluateScalar op63
    all_goals try rfl
  have p := one (off := 63) code (by decide +kernel) pc live (dec63 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op70 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp+s.regs.r12+4}, rip := s.rip+5#64}

theorem single70 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+70) (live : s.ms = none) :
    Path base s [⟨base+70,5,[]⟩] (op70 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbp, index := some .r12, disp := 4}, 5⟩ s = op70 s := by
    evaluateScalar op70
    all_goals try rfl
  have p := one (off := 70) code (by decide +kernel) pc live (dec70 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op75 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 16}, rip := s.rip+5#64}

theorem single75 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+75) (live : s.ms = none) :
    Path base s [⟨base+75,5,[]⟩] (op75 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 16), 5⟩ s = op75 s := by
    evaluateScalar op75
    all_goals try rfl
  have p := one (off := 75) code (by decide +kernel) pc live (dec75 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op80 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single80 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+80) (live : s.ms = none) :
    Path base s [⟨base+80,3,[]⟩] (op80 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op80 s := by
    evaluateScalar op80
    all_goals try rfl
  have p := one (off := 80) code (by decide +kernel) pc live (dec80 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op83 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single83 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+83) (live : s.ms = none) :
    Path base s [⟨base+83,3,[]⟩] (op83 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op83 s := by
    evaluateScalar op83
    all_goals try rfl
  have p := one (off := 83) code (by decide +kernel) pc live (dec83 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op86 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single86 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+86) (live : s.ms = none) :
    Path base s [⟨base+86,3,[]⟩] (op86 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op86 s := by
    evaluateScalar op86
    all_goals try rfl
  have p := one (off := 86) code (by decide +kernel) pc live (dec86 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op89 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+36) else {s with rip := s.rip+2#64}

theorem single89 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+89) (live : s.ms = none) :
    Path base s [⟨base+89,2,[]⟩] (op89 s) := by
  have h : step ⟨.jcc .ne 36, 2⟩ s = op89 s := by
    evaluateScalar op89
    all_goals try rfl
  have p := one (off := 89) code (by decide +kernel) pc live (dec89 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op91 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) (s.regs.rdx), rip := s.rip+5#64}

theorem single91 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+91) (live : s.ms = none) :
    Path base s [⟨base+91,5,[(.write,s.regs.rsp+32,8)]⟩] (op91 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rdx), 5⟩ s = op91 s := by
    evaluateScalar op91
    all_goals try rfl
  have p := one (off := 91) code (by decide +kernel) pc live (dec91 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op96 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single96 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+96) (live : s.ms = none) :
    Path base s [⟨base+96,4,[]⟩] (op96 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op96 s := by
    evaluateScalar op96
    all_goals try rfl
  have p := one (off := 96) code (by decide +kernel) pc live (dec96 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op100 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) (s.regs.rcx), rip := s.rip+5#64}

theorem single100 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+100) (live : s.ms = none) :
    Path base s [⟨base+100,5,[(.write,s.regs.rsp+40,8)]⟩] (op100 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩ s = op100 s := by
    evaluateScalar op100
    all_goals try rfl
  have p := one (off := 100) code (by decide +kernel) pc live (dec100 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op105 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single105 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+105) (live : s.ms = none) :
    Path base s [⟨base+105,5,[]⟩] (op105 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s = op105 s := by
    evaluateScalar op105
    all_goals try rfl
  have p := one (off := 105) code (by decide +kernel) pc live (dec105 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op115 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+32)}, rip := s.rip+5#64}

theorem single115 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+115) (live : s.ms = none) :
    Path base s [⟨base+115,5,[(.read,s.regs.rsp+32,8)]⟩] (op115 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 32}), 5⟩ s = op115 s := by
    evaluateScalar op115
    all_goals try rfl
  have p := one (off := 115) code (by decide +kernel) pc live (dec115 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op120 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5#64}

theorem single120 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+120) (live : s.ms = none) :
    Path base s [⟨base+120,5,[(.read,s.regs.rsp+40,8)]⟩] (op120 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op120 s := by
    evaluateScalar op120
    all_goals try rfl
  have p := one (off := 120) code (by decide +kernel) pc live (dec120 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op125 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2#64+8)

theorem single125 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+125) (live : s.ms = none) :
    Path base s [⟨base+125,2,[]⟩] (op125 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op125 s := by
    evaluateScalar op125
    all_goals try rfl
  have p := one (off := 125) code (by decide +kernel) pc live (dec125 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op127 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3#64}

theorem single127 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+127) (live : s.ms = none) :
    Path base s [⟨base+127,3,[]⟩] (op127 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op127 s := by
    evaluateScalar op127
    all_goals try rfl
  have p := one (off := 127) code (by decide +kernel) pc live (dec127 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op132 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3#64}

theorem single132 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+132) (live : s.ms = none) :
    Path base s [⟨base+132,3,[]⟩] (op132 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op132 s := by
    evaluateScalar op132
    all_goals try rfl
  have p := one (off := 132) code (by decide +kernel) pc live (dec132 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op135 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx+32}, rip := s.rip+4#64}

theorem single135 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+135) (live : s.ms = none) :
    Path base s [⟨base+135,4,[]⟩] (op135 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbx, disp := 32}, 4⟩ s = op135 s := by
    evaluateScalar op135
    all_goals try rfl
  have p := one (off := 135) code (by decide +kernel) pc live (dec135 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op139 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5#64}

theorem single139 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+139) (live : s.ms = none) :
    Path base s [⟨base+139,5,[(.read,s.regs.rsp+8,8)]⟩] (op139 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op139 s := by
    evaluateScalar op139
    all_goals try rfl
  have p := one (off := 139) code (by decide +kernel) pc live (dec139 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op144 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rcx+3368}, rip := s.rip+7#64}

theorem single144 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+144) (live : s.ms = none) :
    Path base s [⟨base+144,7,[]⟩] (op144 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rcx, disp := 3368}, 7⟩ s = op144 s := by
    evaluateScalar op144
    all_goals try rfl
  have p := one (off := 144) code (by decide +kernel) pc live (dec144 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op151 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rcx+3384}, rip := s.rip+7#64}

theorem single151 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+151) (live : s.ms = none) :
    Path base s [⟨base+151,7,[]⟩] (op151 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rcx, disp := 3384}, 7⟩ s = op151 s := by
    evaluateScalar op151
    all_goals try rfl
  have p := one (off := 151) code (by decide +kernel) pc live (dec151 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op163 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single163 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+163) (live : s.ms = none) :
    Path base s [⟨base+163,3,[]⟩] (op163 s) := by
  have h : step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = op163 s := by
    evaluateScalar op163
    all_goals try rfl
  have p := one (off := 163) code (by decide +kernel) pc live (dec163 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op166 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+115) else {s with rip := s.rip+2#64}

theorem single166 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+166) (live : s.ms = none) :
    Path base s [⟨base+166,2,[]⟩] (op166 s) := by
  have h : step ⟨.jcc .ne 115, 2⟩ s = op166 s := by
    evaluateScalar op166
    all_goals try rfl
  have p := one (off := 166) code (by decide +kernel) pc live (dec166 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op168 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .b (s.mem.readSize .b (s.regs.rbp))}, rip := s.rip+4#64}

theorem single168 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+168) (live : s.ms = none) :
    Path base s [⟨base+168,4,[(.read,s.regs.rbp,1)]⟩] (op168 s) := by
  have h : step ⟨.movx .zero .d .b .rax (.mem {base := some .rbp}), 4⟩ s = op168 s := by
    evaluateScalar op168
    all_goals try rfl
  have p := one (off := 168) code (by decide +kernel) pc live (dec168 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op172 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5#64}

theorem single172 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+172) (live : s.ms = none) :
    Path base s [⟨base+172,5,[(.read,s.regs.rsp+8,8)]⟩] (op172 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op172 s := by
    evaluateScalar op172
    all_goals try rfl
  have p := one (off := 172) code (by decide +kernel) pc live (dec172 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op177 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := Value.writeView .b s.regs.rax (Value.trunc .b (Value.trunc .b s.regs.rax ^^^ s.mem.readSize .b (s.regs.rcx+3384)))}, flags := Flags.logic .b (Value.trunc .b (Value.trunc .b s.regs.rax ^^^ s.mem.readSize .b (s.regs.rcx+3384))) s.undefBit.1 s.flags, rip := s.rip+6#64}

theorem single177 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+177) (live : s.ms = none) :
    Path base s [⟨base+177,6,[(.read,s.regs.rcx+3384,1)]⟩] (op177 s) := by
  have h : step ⟨.bin .xor .b (.reg .rax) (.mem {base := some .rcx, disp := 3384}), 6⟩ s = op177 s := by
    evaluateScalar op177
    all_goals try rfl
  have p := one (off := 177) code (by decide +kernel) pc live (dec177 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op183 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rax := s.regs.rax &&& 3}, flags := Flags.logic .d (s.regs.rax &&& 3) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single183 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+183) (live : s.ms = none) :
    Path base s [⟨base+183,3,[]⟩] (op183 s) := by
  have h : step ⟨.bin .and .d (.reg .rax) (.imm 3), 3⟩ s = op183 s := by
    evaluateScalar op183
    all_goals try rfl
  have p := one (off := 183) code (by decide +kernel) pc live (dec183 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op186 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .d (Value.trunc .d s.regs.rax+1)}, flags := Flags.inc .d (Value.trunc .d s.regs.rax) s.flags, rip := s.rip+2#64}

theorem single186 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+186) (live : s.ms = none) :
    Path base s [⟨base+186,2,[]⟩] (op186 s) := by
  have h : step ⟨.un .inc .d (.reg .rax), 2⟩ s = op186 s := by
    evaluateScalar op186
    all_goals try rfl
  have p := one (off := 186) code (by decide +kernel) pc live (dec186 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op188 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) (s.regs.rax), rip := s.rip+5#64}

theorem single188 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+188) (live : s.ms = none) :
    Path base s [⟨base+188,5,[(.write,s.regs.rsp+24,8)]⟩] (op188 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ s = op188 s := by
    evaluateScalar op188
    all_goals try rfl
  have p := one (off := 188) code (by decide +kernel) pc live (dec188 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op193 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5#64}

theorem single193 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+193) (live : s.ms = none) :
    Path base s [⟨base+193,5,[(.read,s.regs.rsp+8,8)]⟩] (op193 s) := by
  have h : step ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op193 s := by
    evaluateScalar op193
    all_goals try rfl
  have p := one (off := 193) code (by decide +kernel) pc live (dec193 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op198 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r11+3368}, rip := s.rip+7#64}

theorem single198 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+198) (live : s.ms = none) :
    Path base s [⟨base+198,7,[]⟩] (op198 s) := by
  have h : step ⟨.lea .q .rdi {base := some .r11, disp := 3368}, 7⟩ s = op198 s := by
    evaluateScalar op198
    all_goals try rfl
  have p := one (off := 198) code (by decide +kernel) pc live (dec198 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op205 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rdi+8}, rip := s.rip+4#64}

theorem single205 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+205) (live : s.ms = none) :
    Path base s [⟨base+205,4,[]⟩] (op205 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rdi, disp := 8}, 4⟩ s = op205 s := by
    evaluateScalar op205
    all_goals try rfl
  have p := one (off := 205) code (by decide +kernel) pc live (dec205 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op209 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r11+3384}, rip := s.rip+7#64}

theorem single209 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+209) (live : s.ms = none) :
    Path base s [⟨base+209,7,[]⟩] (op209 s) := by
  have h : step ⟨.lea .q .rdx {base := some .r11, disp := 3384}, 7⟩ s = op209 s := by
    evaluateScalar op209
    all_goals try rfl
  have p := one (off := 209) code (by decide +kernel) pc live (dec209 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op216 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+24)}, rip := s.rip+5#64}

theorem single216 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+216) (live : s.ms = none) :
    Path base s [⟨base+216,5,[(.read,s.regs.rsp+24,8)]⟩] (op216 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ s = op216 s := by
    evaluateScalar op216
    all_goals try rfl
  have p := one (off := 216) code (by decide +kernel) pc live (dec216 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op221 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsi) (s.regs.rax), rip := s.rip+3#64}

theorem single221 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+221) (live : s.ms = none) :
    Path base s [⟨base+221,3,[(.write,s.regs.rsi,8)]⟩] (op221 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ s = op221 s := by
    evaluateScalar op221
    all_goals try rfl
  have p := one (off := 221) code (by decide +kernel) pc live (dec221 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op224 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .b (s.mem.readSize .b (s.regs.rbp))}, rip := s.rip+4#64}

theorem single224 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+224) (live : s.ms = none) :
    Path base s [⟨base+224,4,[(.read,s.regs.rbp,1)]⟩] (op224 s) := by
  have h : step ⟨.movx .zero .d .b .rax (.mem {base := some .rbp}), 4⟩ s = op224 s := by
    evaluateScalar op224
    all_goals try rfl
  have p := one (off := 224) code (by decide +kernel) pc live (dec224 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op228 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rdi) (s.regs.rax), rip := s.rip+3#64}

theorem single228 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+228) (live : s.ms = none) :
    Path base s [⟨base+228,3,[(.write,s.regs.rdi,8)]⟩] (op228 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩ s = op228 s := by
    evaluateScalar op228
    all_goals try rfl
  have p := one (off := 228) code (by decide +kernel) pc live (dec228 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op231 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.r12}, rip := s.rip+3#64}

theorem single231 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+231) (live : s.ms = none) :
    Path base s [⟨base+231,3,[]⟩] (op231 s) := by
  have h : step ⟨.mov .q (.reg .r10) (.reg .r12), 3⟩ s = op231 s := by
    evaluateScalar op231
    all_goals try rfl
  have p := one (off := 231) code (by decide +kernel) pc live (dec231 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op234 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .d (s.mem.readSize .d (s.regs.rbp+s.regs.r10))}, rip := s.rip+5#64}

theorem single234 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+234) (live : s.ms = none) :
    Path base s [⟨base+234,5,[(.read,s.regs.rbp+s.regs.r10,4)]⟩] (op234 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.mem {base := some .rbp, index := some .r10}), 5⟩ s = op234 s := by
    evaluateScalar op234
    all_goals try rfl
  have p := one (off := 234) code (by decide +kernel) pc live (dec234 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op239 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rdi+1) (Value.trunc .d s.regs.rax), rip := s.rip+3#64}

theorem single239 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+239) (live : s.ms = none) :
    Path base s [⟨base+239,3,[(.write,s.regs.rdi+1,4)]⟩] (op239 s) := by
  have h : step ⟨.mov .d (.mem {base := some .rdi, disp := 1}) (.reg .rax), 3⟩ s = op239 s := by
    evaluateScalar op239
    all_goals try rfl
  have p := one (off := 239) code (by decide +kernel) pc live (dec239 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op247 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r11 := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5#64}

theorem single247 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+247) (live : s.ms = none) :
    Path base s [⟨base+247,5,[(.read,s.regs.rsp+8,8)]⟩] (op247 s) := by
  have h : step ⟨.mov .q (.reg .r11) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op247 s := by
    evaluateScalar op247
    all_goals try rfl
  have p := one (off := 247) code (by decide +kernel) pc live (dec247 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op252 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.r12}, rip := s.rip+3#64}

theorem single252 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+252) (live : s.ms = none) :
    Path base s [⟨base+252,3,[]⟩] (op252 s) := by
  have h : step ⟨.mov .q (.reg .r10) (.reg .r12), 3⟩ s = op252 s := by
    evaluateScalar op252
    all_goals try rfl
  have p := one (off := 252) code (by decide +kernel) pc live (dec252 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op255 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .d (s.mem.readSize .d (s.regs.r11+3369))}, rip := s.rip+7#64}

theorem single255 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+255) (live : s.ms = none) :
    Path base s [⟨base+255,7,[(.read,s.regs.r11+3369,4)]⟩] (op255 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.mem {base := some .r11, disp := 3369}), 7⟩ s = op255 s := by
    evaluateScalar op255
    all_goals try rfl
  have p := one (off := 255) code (by decide +kernel) pc live (dec255 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op262 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .d (s.regs.rbp+s.regs.r10) (Value.trunc .d s.regs.rax), rip := s.rip+5#64}

theorem single262 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+262) (live : s.ms = none) :
    Path base s [⟨base+262,5,[(.write,s.regs.rbp+s.regs.r10,4)]⟩] (op262 s) := by
  have h : step ⟨.mov .d (.mem {base := some .rbp, index := some .r10}) (.reg .rax), 5⟩ s = op262 s := by
    evaluateScalar op262
    all_goals try rfl
  have p := one (off := 262) code (by decide +kernel) pc live (dec262 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op267 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .b (s.mem.readSize .b (s.regs.r11+3368))}, rip := s.rip+8#64}

theorem single267 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+267) (live : s.ms = none) :
    Path base s [⟨base+267,8,[(.read,s.regs.r11+3368,1)]⟩] (op267 s) := by
  have h : step ⟨.movx .zero .d .b .rax (.mem {base := some .r11, disp := 3368}), 8⟩ s = op267 s := by
    evaluateScalar op267
    all_goals try rfl
  have p := one (off := 267) code (by decide +kernel) pc live (dec267 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op275 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rbp) (Value.trunc .b s.regs.rax), rip := s.rip+3#64}

theorem single275 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+275) (live : s.ms = none) :
    Path base s [⟨base+275,3,[(.write,s.regs.rbp,1)]⟩] (op275 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rbp}) (.reg .rax), 3⟩ s = op275 s := by
    evaluateScalar op275
    all_goals try rfl
  have p := one (off := 275) code (by decide +kernel) pc live (dec275 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op278 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 0}, rip := s.rip+5#64}

theorem single278 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+278) (live : s.ms = none) :
    Path base s [⟨base+278,5,[]⟩] (op278 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s = op278 s := by
    evaluateScalar op278
    all_goals try rfl
  have p := one (off := 278) code (by decide +kernel) pc live (dec278 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.Unprotect.X86_64
