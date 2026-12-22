import Proofs.QuicInitialDeriveX86Restore
import Proofs.QuicInitialDeriveAllocation

namespace Quic.InitialDerive.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialDerive.Registered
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
  {s with regs := {s.regs with rbp := s.regs.rdi}, rip := s.rip+3#64}

theorem single17 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,3,[]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live (dec17 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rsi}, rip := s.rip+3#64}

theorem single20 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,3,[]⟩] (op20 s) := by
  have h : step ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live (dec20 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rbx)}, rip := s.rip+3#64}

theorem single23 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+23) (live : s.ms = none) :
    Path base s [⟨base+23,3,[(.read,s.regs.rbx,8)]⟩] (op23 s) := by
  have h : step ⟨.mov .q (.reg .r12) (.mem {base := some .rbx}), 3⟩ s = op23 s := by
    evaluateScalar op23
    all_goals try rfl
  have p := one (off := 23) code (by decide +kernel) pc live (dec23 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op26 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 20}, rip := s.rip+5#64}

theorem single26 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+26) (live : s.ms = none) :
    Path base s [⟨base+26,5,[]⟩] (op26 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.imm 20), 5⟩ s = op26 s := by
    evaluateScalar op26
    all_goals try rfl
  have p := one (off := 26) code (by decide +kernel) pc live (dec26 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op31 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) (s.regs.rax), rip := s.rip+5#64}

theorem single31 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+31) (live : s.ms = none) :
    Path base s [⟨base+31,5,[(.write,s.regs.rsp+48,8)]⟩] (op31 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ s = op31 s := by
    evaluateScalar op31
    all_goals try rfl
  have p := one (off := 31) code (by decide +kernel) pc live (dec31 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op36 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) (48), rip := s.rip+9#64}

theorem single36 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+36) (live : s.ms = none) :
    Path base s [⟨base+36,9,[(.write,s.regs.rsp+32,8)]⟩] (op36 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 48), 9⟩ s = op36 s := by
    evaluateScalar op36
    all_goals try rfl
  have p := one (off := 36) code (by decide +kernel) pc live (dec36 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op45 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) (24), rip := s.rip+9#64}

theorem single45 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+45) (live : s.ms = none) :
    Path base s [⟨base+45,9,[(.write,s.regs.rsp+40,8)]⟩] (op45 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ s = op45 s := by
    evaluateScalar op45
    all_goals try rfl
  have p := one (off := 45) code (by decide +kernel) pc live (dec45 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op54 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+56}, rip := s.rip+5#64}

theorem single54 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+54) (live : s.ms = none) :
    Path base s [⟨base+54,5,[]⟩] (op54 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 56}, 5⟩ s = op54 s := by
    evaluateScalar op54
    all_goals try rfl
  have p := one (off := 54) code (by decide +kernel) pc live (dec54 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op59 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+3886}, rip := s.rip+7#64}

theorem single59 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+59) (live : s.ms = none) :
    Path base s [⟨base+59,7,[]⟩] (op59 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 3886}, 7⟩ s = op59 s := by
    evaluateScalar op59
    all_goals try rfl
  have p := one (off := 59) code (by decide +kernel) pc live (dec59 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op66 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 20}, rip := s.rip+5#64}

theorem single66 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+66) (live : s.ms = none) :
    Path base s [⟨base+66,5,[]⟩] (op66 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 20), 5⟩ s = op66 s := by
    evaluateScalar op66
    all_goals try rfl
  have p := one (off := 66) code (by decide +kernel) pc live (dec66 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op71 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single71 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+71) (live : s.ms = none) :
    Path base s [⟨base+71,3,[]⟩] (op71 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op71 s := by
    evaluateScalar op71
    all_goals try rfl
  have p := one (off := 71) code (by decide +kernel) pc live (dec71 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op74 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single74 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+74) (live : s.ms = none) :
    Path base s [⟨base+74,3,[]⟩] (op74 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op74 s := by
    evaluateScalar op74
    all_goals try rfl
  have p := one (off := 74) code (by decide +kernel) pc live (dec74 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op77 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single77 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+77) (live : s.ms = none) :
    Path base s [⟨base+77,3,[]⟩] (op77 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op77 s := by
    evaluateScalar op77
    all_goals try rfl
  have p := one (off := 77) code (by decide +kernel) pc live (dec77 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op80 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+51) else {s with rip := s.rip+2#64}

theorem single80 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+80) (live : s.ms = none) :
    Path base s [⟨base+80,2,[]⟩] (op80 s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op80 s := by
    evaluateScalar op80
    all_goals try rfl
  have p := one (off := 80) code (by decide +kernel) pc live (dec80 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op82 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+320) (s.regs.rdx), rip := s.rip+8#64}

theorem single82 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+82) (live : s.ms = none) :
    Path base s [⟨base+82,8,[(.write,s.regs.rsp+320,8)]⟩] (op82 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 320}) (.reg .rdx), 8⟩ s = op82 s := by
    evaluateScalar op82
    all_goals try rfl
  have p := one (off := 82) code (by decide +kernel) pc live (dec82 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op90 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single90 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+90) (live : s.ms = none) :
    Path base s [⟨base+90,4,[]⟩] (op90 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op90 s := by
    evaluateScalar op90
    all_goals try rfl
  have p := one (off := 90) code (by decide +kernel) pc live (dec90 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op94 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+328) (s.regs.rcx), rip := s.rip+8#64}

theorem single94 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+94) (live : s.ms = none) :
    Path base s [⟨base+94,8,[(.write,s.regs.rsp+328,8)]⟩] (op94 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 328}) (.reg .rcx), 8⟩ s = op94 s := by
    evaluateScalar op94
    all_goals try rfl
  have p := one (off := 94) code (by decide +kernel) pc live (dec94 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op102 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+320}, rip := s.rip+8#64}

theorem single102 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+102) (live : s.ms = none) :
    Path base s [⟨base+102,8,[]⟩] (op102 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 320}, 8⟩ s = op102 s := by
    evaluateScalar op102
    all_goals try rfl
  have p := one (off := 102) code (by decide +kernel) pc live (dec102 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op115 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+320)}, rip := s.rip+8#64}

theorem single115 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+115) (live : s.ms = none) :
    Path base s [⟨base+115,8,[(.read,s.regs.rsp+320,8)]⟩] (op115 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 320}), 8⟩ s = op115 s := by
    evaluateScalar op115
    all_goals try rfl
  have p := one (off := 115) code (by decide +kernel) pc live (dec115 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op123 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+328)}, rip := s.rip+8#64}

theorem single123 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+123) (live : s.ms = none) :
    Path base s [⟨base+123,8,[(.read,s.regs.rsp+328,8)]⟩] (op123 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 328}), 8⟩ s = op123 s := by
    evaluateScalar op123
    all_goals try rfl
  have p := one (off := 123) code (by decide +kernel) pc live (dec123 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op131 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2#64+8)

theorem single131 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+131) (live : s.ms = none) :
    Path base s [⟨base+131,2,[]⟩] (op131 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op131 s := by
    evaluateScalar op131
    all_goals try rfl
  have p := one (off := 131) code (by decide +kernel) pc live (dec131 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op141 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) (s.regs.r12), rip := s.rip+5#64}

theorem single141 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+141) (live : s.ms = none) :
    Path base s [⟨base+141,5,[(.write,s.regs.rsp+96,8)]⟩] (op141 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .r12), 5⟩ s = op141 s := by
    evaluateScalar op141
    all_goals try rfl
  have p := one (off := 141) code (by decide +kernel) pc live (dec141 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op146 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) (48), rip := s.rip+9#64}

theorem single146 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+146) (live : s.ms = none) :
    Path base s [⟨base+146,9,[(.write,s.regs.rsp+80,8)]⟩] (op146 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.imm 48), 9⟩ s = op146 s := by
    evaluateScalar op146
    all_goals try rfl
  have p := one (off := 146) code (by decide +kernel) pc live (dec146 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op155 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) (24), rip := s.rip+9#64}

theorem single155 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+155) (live : s.ms = none) :
    Path base s [⟨base+155,9,[(.write,s.regs.rsp+88,8)]⟩] (op155 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 24), 9⟩ s = op155 s := by
    evaluateScalar op155
    all_goals try rfl
  have p := one (off := 155) code (by decide +kernel) pc live (dec155 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op164 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+104}, rip := s.rip+5#64}

theorem single164 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+164) (live : s.ms = none) :
    Path base s [⟨base+164,5,[]⟩] (op164 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 104}, 5⟩ s = op164 s := by
    evaluateScalar op164
    all_goals try rfl
  have p := one (off := 164) code (by decide +kernel) pc live (dec164 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op169 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx+8}, rip := s.rip+4#64}

theorem single169 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+169) (live : s.ms = none) :
    Path base s [⟨base+169,4,[]⟩] (op169 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbx, disp := 8}, 4⟩ s = op169 s := by
    evaluateScalar op169
    all_goals try rfl
  have p := one (off := 169) code (by decide +kernel) pc live (dec169 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op173 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r12}, rip := s.rip+3#64}

theorem single173 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+173) (live : s.ms = none) :
    Path base s [⟨base+173,3,[]⟩] (op173 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩ s = op173 s := by
    evaluateScalar op173
    all_goals try rfl
  have p := one (off := 173) code (by decide +kernel) pc live (dec173 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op176 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single176 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+176) (live : s.ms = none) :
    Path base s [⟨base+176,3,[]⟩] (op176 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op176 s := by
    evaluateScalar op176
    all_goals try rfl
  have p := one (off := 176) code (by decide +kernel) pc live (dec176 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op179 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single179 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+179) (live : s.ms = none) :
    Path base s [⟨base+179,3,[]⟩] (op179 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op179 s := by
    evaluateScalar op179
    all_goals try rfl
  have p := one (off := 179) code (by decide +kernel) pc live (dec179 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op182 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single182 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+182) (live : s.ms = none) :
    Path base s [⟨base+182,3,[]⟩] (op182 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op182 s := by
    evaluateScalar op182
    all_goals try rfl
  have p := one (off := 182) code (by decide +kernel) pc live (dec182 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op185 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+51) else {s with rip := s.rip+2#64}

theorem single185 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+185) (live : s.ms = none) :
    Path base s [⟨base+185,2,[]⟩] (op185 s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op185 s := by
    evaluateScalar op185
    all_goals try rfl
  have p := one (off := 185) code (by decide +kernel) pc live (dec185 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op187 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+320) (s.regs.rdx), rip := s.rip+8#64}

theorem single187 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+187) (live : s.ms = none) :
    Path base s [⟨base+187,8,[(.write,s.regs.rsp+320,8)]⟩] (op187 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 320}) (.reg .rdx), 8⟩ s = op187 s := by
    evaluateScalar op187
    all_goals try rfl
  have p := one (off := 187) code (by decide +kernel) pc live (dec187 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op195 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single195 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+195) (live : s.ms = none) :
    Path base s [⟨base+195,4,[]⟩] (op195 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op195 s := by
    evaluateScalar op195
    all_goals try rfl
  have p := one (off := 195) code (by decide +kernel) pc live (dec195 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op199 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+328) (s.regs.rcx), rip := s.rip+8#64}

theorem single199 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+199) (live : s.ms = none) :
    Path base s [⟨base+199,8,[(.write,s.regs.rsp+328,8)]⟩] (op199 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 328}) (.reg .rcx), 8⟩ s = op199 s := by
    evaluateScalar op199
    all_goals try rfl
  have p := one (off := 199) code (by decide +kernel) pc live (dec199 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op207 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+320}, rip := s.rip+8#64}

theorem single207 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+207) (live : s.ms = none) :
    Path base s [⟨base+207,8,[]⟩] (op207 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 320}, 8⟩ s = op207 s := by
    evaluateScalar op207
    all_goals try rfl
  have p := one (off := 207) code (by decide +kernel) pc live (dec207 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op220 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+320)}, rip := s.rip+8#64}

theorem single220 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+220) (live : s.ms = none) :
    Path base s [⟨base+220,8,[(.read,s.regs.rsp+320,8)]⟩] (op220 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 320}), 8⟩ s = op220 s := by
    evaluateScalar op220
    all_goals try rfl
  have p := one (off := 220) code (by decide +kernel) pc live (dec220 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op228 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+328)}, rip := s.rip+8#64}

theorem single228 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+228) (live : s.ms = none) :
    Path base s [⟨base+228,8,[(.read,s.regs.rsp+328,8)]⟩] (op228 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 328}), 8⟩ s = op228 s := by
    evaluateScalar op228
    all_goals try rfl
  have p := one (off := 228) code (by decide +kernel) pc live (dec228 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op236 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2#64+8)

theorem single236 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+236) (live : s.ms = none) :
    Path base s [⟨base+236,2,[]⟩] (op236 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op236 s := by
    evaluateScalar op236
    all_goals try rfl
  have p := one (off := 236) code (by decide +kernel) pc live (dec236 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op246 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+192) (128), rip := s.rip+12#64}

theorem single246 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+246) (live : s.ms = none) :
    Path base s [⟨base+246,12,[(.write,s.regs.rsp+192,8)]⟩] (op246 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 192}) (.imm 128), 12⟩ s = op246 s := by
    evaluateScalar op246
    all_goals try rfl
  have p := one (off := 246) code (by decide +kernel) pc live (dec246 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op258 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single258 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+258) (live : s.ms = none) :
    Path base s [⟨base+258,5,[]⟩] (op258 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = op258 s := by
    evaluateScalar op258
    all_goals try rfl
  have p := one (off := 258) code (by decide +kernel) pc live (dec258 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op263 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+80}, rip := s.rip+5#64}

theorem single263 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+263) (live : s.ms = none) :
    Path base s [⟨base+263,5,[]⟩] (op263 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 80}, 5⟩ s = op263 s := by
    evaluateScalar op263
    all_goals try rfl
  have p := one (off := 263) code (by decide +kernel) pc live (dec263 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op268 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+192}, rip := s.rip+8#64}

theorem single268 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+268) (live : s.ms = none) :
    Path base s [⟨base+268,8,[]⟩] (op268 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 192}, 8⟩ s = op268 s := by
    evaluateScalar op268
    all_goals try rfl
  have p := one (off := 268) code (by decide +kernel) pc live (dec268 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op276 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+128}, rip := s.rip+8#64}

theorem single276 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+276) (live : s.ms = none) :
    Path base s [⟨base+276,8,[]⟩] (op276 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rsp, disp := 128}, 8⟩ s = op276 s := by
    evaluateScalar op276
    all_goals try rfl
  have p := one (off := 276) code (by decide +kernel) pc live (dec276 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op289 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+128}, rip := s.rip+8#64}

theorem single289 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+289) (live : s.ms = none) :
    Path base s [⟨base+289,8,[]⟩] (op289 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 128}, 8⟩ s = op289 s := by
    evaluateScalar op289
    all_goals try rfl
  have p := one (off := 289) code (by decide +kernel) pc live (dec289 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op297 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+3668}, rip := s.rip+7#64}

theorem single297 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+297) (live : s.ms = none) :
    Path base s [⟨base+297,7,[]⟩] (op297 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 3668}, 7⟩ s = op297 s := by
    evaluateScalar op297
    all_goals try rfl
  have p := one (off := 297) code (by decide +kernel) pc live (dec297 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op304 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 9}, rip := s.rip+5#64}

theorem single304 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+304) (live : s.ms = none) :
    Path base s [⟨base+304,5,[]⟩] (op304 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 9), 5⟩ s = op304 s := by
    evaluateScalar op304
    all_goals try rfl
  have p := one (off := 304) code (by decide +kernel) pc live (dec304 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op309 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with rcx := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+2#64}

theorem single309 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+309) (live : s.ms = none) :
    Path base s [⟨base+309,2,[]⟩] (op309 s) := by
  have h : step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op309 s := by
    evaluateScalar op309
    all_goals try rfl
  have p := one (off := 309) code (by decide +kernel) pc live (dec309 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op311 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with r8 := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+3#64}

theorem single311 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+311) (live : s.ms = none) :
    Path base s [⟨base+311,3,[]⟩] (op311 s) := by
  have h : step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = op311 s := by
    evaluateScalar op311
    all_goals try rfl
  have p := one (off := 311) code (by decide +kernel) pc live (dec311 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op314 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := 32}, rip := s.rip+6#64}

theorem single314 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+314) (live : s.ms = none) :
    Path base s [⟨base+314,6,[]⟩] (op314 s) := by
  have h : step ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ s = op314 s := by
    evaluateScalar op314
    all_goals try rfl
  have p := one (off := 314) code (by decide +kernel) pc live (dec314 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op320 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.rsp+160}, rip := s.rip+8#64}

theorem single320 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+320) (live : s.ms = none) :
    Path base s [⟨base+320,8,[]⟩] (op320 s) := by
  have h : step ⟨.lea .q .r10 {base := some .rsp, disp := 160}, 8⟩ s = op320 s := by
    evaluateScalar op320
    all_goals try rfl
  have p := one (off := 320) code (by decide +kernel) pc live (dec320 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op333 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+160}, rip := s.rip+8#64}

theorem single333 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+333) (live : s.ms = none) :
    Path base s [⟨base+333,8,[]⟩] (op333 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 160}, 8⟩ s = op333 s := by
    evaluateScalar op333
    all_goals try rfl
  have p := one (off := 333) code (by decide +kernel) pc live (dec333 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op341 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp}, rip := s.rip+4#64}

theorem single341 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+341) (live : s.ms = none) :
    Path base s [⟨base+341,4,[]⟩] (op341 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbp}, 4⟩ s = op341 s := by
    evaluateScalar op341
    all_goals try rfl
  have p := one (off := 341) code (by decide +kernel) pc live (dec341 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op350 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+128}, rip := s.rip+8#64}

theorem single350 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+350) (live : s.ms = none) :
    Path base s [⟨base+350,8,[]⟩] (op350 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 128}, 8⟩ s = op350 s := by
    evaluateScalar op350
    all_goals try rfl
  have p := one (off := 350) code (by decide +kernel) pc live (dec350 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op358 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+3616}, rip := s.rip+7#64}

theorem single358 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+358) (live : s.ms = none) :
    Path base s [⟨base+358,7,[]⟩] (op358 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 3616}, 7⟩ s = op358 s := by
    evaluateScalar op358
    all_goals try rfl
  have p := one (off := 358) code (by decide +kernel) pc live (dec358 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op365 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 9}, rip := s.rip+5#64}

theorem single365 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+365) (live : s.ms = none) :
    Path base s [⟨base+365,5,[]⟩] (op365 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 9), 5⟩ s = op365 s := by
    evaluateScalar op365
    all_goals try rfl
  have p := one (off := 365) code (by decide +kernel) pc live (dec365 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op370 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with rcx := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+2#64}

theorem single370 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+370) (live : s.ms = none) :
    Path base s [⟨base+370,2,[]⟩] (op370 s) := by
  have h : step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op370 s := by
    evaluateScalar op370
    all_goals try rfl
  have p := one (off := 370) code (by decide +kernel) pc live (dec370 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op372 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with r8 := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+3#64}

theorem single372 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+372) (live : s.ms = none) :
    Path base s [⟨base+372,3,[]⟩] (op372 s) := by
  have h : step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = op372 s := by
    evaluateScalar op372
    all_goals try rfl
  have p := one (off := 372) code (by decide +kernel) pc live (dec372 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op375 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := 32}, rip := s.rip+6#64}

theorem single375 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+375) (live : s.ms = none) :
    Path base s [⟨base+375,6,[]⟩] (op375 s) := by
  have h : step ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ s = op375 s := by
    evaluateScalar op375
    all_goals try rfl
  have p := one (off := 375) code (by decide +kernel) pc live (dec375 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op381 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.rsp+160}, rip := s.rip+8#64}

theorem single381 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+381) (live : s.ms = none) :
    Path base s [⟨base+381,8,[]⟩] (op381 s) := by
  have h : step ⟨.lea .q .r10 {base := some .rsp, disp := 160}, 8⟩ s = op381 s := by
    evaluateScalar op381
    all_goals try rfl
  have p := one (off := 381) code (by decide +kernel) pc live (dec381 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op394 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+160}, rip := s.rip+8#64}

theorem single394 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+394) (live : s.ms = none) :
    Path base s [⟨base+394,8,[]⟩] (op394 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 160}, 8⟩ s = op394 s := by
    evaluateScalar op394
    all_goals try rfl
  have p := one (off := 394) code (by decide +kernel) pc live (dec394 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op402 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp+48}, rip := s.rip+4#64}

theorem single402 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+402) (live : s.ms = none) :
    Path base s [⟨base+402,4,[]⟩] (op402 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbp, disp := 48}, 4⟩ s = op402 s := by
    evaluateScalar op402
    all_goals try rfl
  have p := one (off := 402) code (by decide +kernel) pc live (dec402 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.InitialDerive.X86_64
