import Proofs.QuicInitialInstallX86Restore
import Proofs.QuicInitialDeriveAllocation

namespace Quic.InitialInstall.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialInstall.Registered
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

def op17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rdi}, rip := s.rip+3#64}

theorem single17 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,3,[]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .rdi), 3⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live (dec17 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single20 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,5,[]⟩] (op20 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live (dec20 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op30 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rbx+344}, rip := s.rip+7#64}

theorem single30 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+30) (live : s.ms = none) :
    Path base s [⟨base+30,7,[]⟩] (op30 s) := by
  have h : step ⟨.lea .q .rbp {base := some .rbx, disp := 344}, 7⟩ s = op30 s := by
    evaluateScalar op30
    all_goals try rfl
  have p := one (off := 30) code (by decide +kernel) pc live (dec30 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op37 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single37 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+37) (live : s.ms = none) :
    Path base s [⟨base+37,5,[]⟩] (op37 s) := by
  have h : step ⟨.lea .q .r12 {base := some .rsp, disp := 32}, 5⟩ s = op37 s := by
    evaluateScalar op37
    all_goals try rfl
  have p := one (off := 37) code (by decide +kernel) pc live (dec37 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op42 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rsp+80}, rip := s.rip+5#64}

theorem single42 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+42) (live : s.ms = none) :
    Path base s [⟨base+42,5,[]⟩] (op42 s) := by
  have h : step ⟨.lea .q .r13 {base := some .rsp, disp := 80}, 5⟩ s = op42 s := by
    evaluateScalar op42
    all_goals try rfl
  have p := one (off := 42) code (by decide +kernel) pc live (dec42 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op47 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12}, rip := s.rip+3#64}

theorem single47 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+47) (live : s.ms = none) :
    Path base s [⟨base+47,3,[]⟩] (op47 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩ s = op47 s := by
    evaluateScalar op47
    all_goals try rfl
  have p := one (off := 47) code (by decide +kernel) pc live (dec47 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op50 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags, rip := s.rip+5#64}

theorem single50 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+50) (live : s.ms = none) :
    Path base s [⟨base+50,5,[(.read,s.regs.rbx+16,8)]⟩] (op50 s) := by
  have h : step ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ s = op50 s := by
    evaluateScalar op50
    all_goals try rfl
  have p := one (off := 50) code (by decide +kernel) pc live (dec50 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op55 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+3) else {s with rip := s.rip+2#64}

theorem single55 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+55) (live : s.ms = none) :
    Path base s [⟨base+55,2,[]⟩] (op55 s) := by
  have h : step ⟨.jcc .ne 3, 2⟩ s = op55 s := by
    evaluateScalar op55
    all_goals try rfl
  have p := one (off := 55) code (by decide +kernel) pc live (dec55 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op57 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13}, rip := s.rip+3#64}

theorem single57 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+57) (live : s.ms = none) :
    Path base s [⟨base+57,3,[]⟩] (op57 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ s = op57 s := by
    evaluateScalar op57
    all_goals try rfl
  have p := one (off := 57) code (by decide +kernel) pc live (dec57 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op60 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp+272}, rip := s.rip+7#64}

theorem single60 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+60) (live : s.ms = none) :
    Path base s [⟨base+60,7,[]⟩] (op60 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbp, disp := 272}, 7⟩ s = op60 s := by
    evaluateScalar op60
    all_goals try rfl
  have p := one (off := 60) code (by decide +kernel) pc live (dec60 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op67 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 48}, rip := s.rip+5#64}

theorem single67 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+67) (live : s.ms = none) :
    Path base s [⟨base+67,5,[]⟩] (op67 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 48), 5⟩ s = op67 s := by
    evaluateScalar op67
    all_goals try rfl
  have p := one (off := 67) code (by decide +kernel) pc live (dec67 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op72 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single72 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+72) (live : s.ms = none) :
    Path base s [⟨base+72,3,[]⟩] (op72 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op72 s := by
    evaluateScalar op72
    all_goals try rfl
  have p := one (off := 72) code (by decide +kernel) pc live (dec72 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op75 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single75 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+75) (live : s.ms = none) :
    Path base s [⟨base+75,3,[]⟩] (op75 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op75 s := by
    evaluateScalar op75
    all_goals try rfl
  have p := one (off := 75) code (by decide +kernel) pc live (dec75 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op78 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single78 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+78) (live : s.ms = none) :
    Path base s [⟨base+78,3,[]⟩] (op78 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op78 s := by
    evaluateScalar op78
    all_goals try rfl
  have p := one (off := 78) code (by decide +kernel) pc live (dec78 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op81 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+51) else {s with rip := s.rip+2#64}

theorem single81 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+81) (live : s.ms = none) :
    Path base s [⟨base+81,2,[]⟩] (op81 s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op81 s := by
    evaluateScalar op81
    all_goals try rfl
  have p := one (off := 81) code (by decide +kernel) pc live (dec81 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op83 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+128) (s.regs.rdx), rip := s.rip+8#64}

theorem single83 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+83) (live : s.ms = none) :
    Path base s [⟨base+83,8,[(.write,s.regs.rsp+128,8)]⟩] (op83 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rdx), 8⟩ s = op83 s := by
    evaluateScalar op83
    all_goals try rfl
  have p := one (off := 83) code (by decide +kernel) pc live (dec83 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op91 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single91 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+91) (live : s.ms = none) :
    Path base s [⟨base+91,4,[]⟩] (op91 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op91 s := by
    evaluateScalar op91
    all_goals try rfl
  have p := one (off := 91) code (by decide +kernel) pc live (dec91 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op95 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+136) (s.regs.rcx), rip := s.rip+8#64}

theorem single95 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+95) (live : s.ms = none) :
    Path base s [⟨base+95,8,[(.write,s.regs.rsp+136,8)]⟩] (op95 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 136}) (.reg .rcx), 8⟩ s = op95 s := by
    evaluateScalar op95
    all_goals try rfl
  have p := one (off := 95) code (by decide +kernel) pc live (dec95 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op103 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+128}, rip := s.rip+8#64}

theorem single103 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+103) (live : s.ms = none) :
    Path base s [⟨base+103,8,[]⟩] (op103 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 128}, 8⟩ s = op103 s := by
    evaluateScalar op103
    all_goals try rfl
  have p := one (off := 103) code (by decide +kernel) pc live (dec103 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op116 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+128)}, rip := s.rip+8#64}

theorem single116 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+116) (live : s.ms = none) :
    Path base s [⟨base+116,8,[(.read,s.regs.rsp+128,8)]⟩] (op116 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 128}), 8⟩ s = op116 s := by
    evaluateScalar op116
    all_goals try rfl
  have p := one (off := 116) code (by decide +kernel) pc live (dec116 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op124 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+136)}, rip := s.rip+8#64}

theorem single124 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+124) (live : s.ms = none) :
    Path base s [⟨base+124,8,[(.read,s.regs.rsp+136,8)]⟩] (op124 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩ s = op124 s := by
    evaluateScalar op124
    all_goals try rfl
  have p := one (off := 124) code (by decide +kernel) pc live (dec124 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op132 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2#64+8)

theorem single132 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+132) (live : s.ms = none) :
    Path base s [⟨base+132,2,[]⟩] (op132 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op132 s := by
    evaluateScalar op132
    all_goals try rfl
  have p := one (off := 132) code (by decide +kernel) pc live (dec132 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op142 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13}, rip := s.rip+3#64}

theorem single142 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+142) (live : s.ms = none) :
    Path base s [⟨base+142,3,[]⟩] (op142 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ s = op142 s := by
    evaluateScalar op142
    all_goals try rfl
  have p := one (off := 142) code (by decide +kernel) pc live (dec142 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op145 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags, rip := s.rip+5#64}

theorem single145 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+145) (live : s.ms = none) :
    Path base s [⟨base+145,5,[(.read,s.regs.rbx+16,8)]⟩] (op145 s) := by
  have h : step ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ s = op145 s := by
    evaluateScalar op145
    all_goals try rfl
  have p := one (off := 145) code (by decide +kernel) pc live (dec145 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op150 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+3) else {s with rip := s.rip+2#64}

theorem single150 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+150) (live : s.ms = none) :
    Path base s [⟨base+150,2,[]⟩] (op150 s) := by
  have h : step ⟨.jcc .ne 3, 2⟩ s = op150 s := by
    evaluateScalar op150
    all_goals try rfl
  have p := one (off := 150) code (by decide +kernel) pc live (dec150 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op152 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12}, rip := s.rip+3#64}

theorem single152 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+152) (live : s.ms = none) :
    Path base s [⟨base+152,3,[]⟩] (op152 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .r12), 3⟩ s = op152 s := by
    evaluateScalar op152
    all_goals try rfl
  have p := one (off := 152) code (by decide +kernel) pc live (dec152 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op155 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp+320}, rip := s.rip+7#64}

theorem single155 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+155) (live : s.ms = none) :
    Path base s [⟨base+155,7,[]⟩] (op155 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbp, disp := 320}, 7⟩ s = op155 s := by
    evaluateScalar op155
    all_goals try rfl
  have p := one (off := 155) code (by decide +kernel) pc live (dec155 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op162 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 48}, rip := s.rip+5#64}

theorem single162 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+162) (live : s.ms = none) :
    Path base s [⟨base+162,5,[]⟩] (op162 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 48), 5⟩ s = op162 s := by
    evaluateScalar op162
    all_goals try rfl
  have p := one (off := 162) code (by decide +kernel) pc live (dec162 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op167 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single167 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+167) (live : s.ms = none) :
    Path base s [⟨base+167,3,[]⟩] (op167 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op167 s := by
    evaluateScalar op167
    all_goals try rfl
  have p := one (off := 167) code (by decide +kernel) pc live (dec167 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op170 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single170 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+170) (live : s.ms = none) :
    Path base s [⟨base+170,3,[]⟩] (op170 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op170 s := by
    evaluateScalar op170
    all_goals try rfl
  have p := one (off := 170) code (by decide +kernel) pc live (dec170 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op173 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single173 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+173) (live : s.ms = none) :
    Path base s [⟨base+173,3,[]⟩] (op173 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op173 s := by
    evaluateScalar op173
    all_goals try rfl
  have p := one (off := 173) code (by decide +kernel) pc live (dec173 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op176 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+51) else {s with rip := s.rip+2#64}

theorem single176 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+176) (live : s.ms = none) :
    Path base s [⟨base+176,2,[]⟩] (op176 s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op176 s := by
    evaluateScalar op176
    all_goals try rfl
  have p := one (off := 176) code (by decide +kernel) pc live (dec176 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op178 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+128) (s.regs.rdx), rip := s.rip+8#64}

theorem single178 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+178) (live : s.ms = none) :
    Path base s [⟨base+178,8,[(.write,s.regs.rsp+128,8)]⟩] (op178 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rdx), 8⟩ s = op178 s := by
    evaluateScalar op178
    all_goals try rfl
  have p := one (off := 178) code (by decide +kernel) pc live (dec178 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op186 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single186 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+186) (live : s.ms = none) :
    Path base s [⟨base+186,4,[]⟩] (op186 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op186 s := by
    evaluateScalar op186
    all_goals try rfl
  have p := one (off := 186) code (by decide +kernel) pc live (dec186 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op190 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+136) (s.regs.rcx), rip := s.rip+8#64}

theorem single190 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+190) (live : s.ms = none) :
    Path base s [⟨base+190,8,[(.write,s.regs.rsp+136,8)]⟩] (op190 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 136}) (.reg .rcx), 8⟩ s = op190 s := by
    evaluateScalar op190
    all_goals try rfl
  have p := one (off := 190) code (by decide +kernel) pc live (dec190 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op198 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+128}, rip := s.rip+8#64}

theorem single198 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+198) (live : s.ms = none) :
    Path base s [⟨base+198,8,[]⟩] (op198 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 128}, 8⟩ s = op198 s := by
    evaluateScalar op198
    all_goals try rfl
  have p := one (off := 198) code (by decide +kernel) pc live (dec198 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op211 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+128)}, rip := s.rip+8#64}

theorem single211 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+211) (live : s.ms = none) :
    Path base s [⟨base+211,8,[(.read,s.regs.rsp+128,8)]⟩] (op211 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 128}), 8⟩ s = op211 s := by
    evaluateScalar op211
    all_goals try rfl
  have p := one (off := 211) code (by decide +kernel) pc live (dec211 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op219 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+136)}, rip := s.rip+8#64}

theorem single219 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+219) (live : s.ms = none) :
    Path base s [⟨base+219,8,[(.read,s.regs.rsp+136,8)]⟩] (op219 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩ s = op219 s := by
    evaluateScalar op219
    all_goals try rfl
  have p := one (off := 219) code (by decide +kernel) pc live (dec219 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op227 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2#64+8)

theorem single227 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+227) (live : s.ms = none) :
    Path base s [⟨base+227,2,[]⟩] (op227 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op227 s := by
    evaluateScalar op227
    all_goals try rfl
  have p := one (off := 227) code (by decide +kernel) pc live (dec227 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op237 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q s.regs.rbp (s.mem.readSize .q s.regs.rbp ||| 3), flags := Flags.logic .q (s.mem.readSize .q s.regs.rbp ||| 3) s.undefBit.1 s.flags, rip := s.rip+5#64}

theorem single237 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+237) (live : s.ms = none) :
    Path base s [⟨base+237,5,[(.read,s.regs.rbp,8),(.write,s.regs.rbp,8)]⟩] (op237 s) := by
  have h : step ⟨.bin .or .q (.mem {base := some .rbp}) (.imm 3), 5⟩ s = op237 s := by
    evaluateScalar op237
    all_goals try rfl
  have p := one (off := 237) code (by decide +kernel) pc live (dec237 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.InitialInstall.X86_64
