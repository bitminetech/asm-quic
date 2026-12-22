import Proofs.QuicRandomX86Sites
namespace Quic.Random.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Random.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {win : Bool} {base : Val} {s t u : Cpu} {a : Val}


theorem allOnes (x : Val) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def op17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rdi}, rip := s.rip+3#64}

theorem single17 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,3,[]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .rbp) (.reg .rdi), 3⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live (dec17 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rsi}, rip := s.rip+3#64}

theorem single20 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,3,[]⟩] (op20 s) := by
  have h : step ⟨.mov .q (.reg .r12) (.reg .rsi), 3⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live (dec20 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op23 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.r12 s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single23 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+23) (live : s.ms = none) :
    Path base s [⟨base+23,3,[]⟩] (op23 s) := by
  have h : step ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩ s = op23 s := by
    evaluateScalar op23
    all_goals try rfl
  have p := one (off := 23) code (by decide +kernel) pc live (dec23 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op26Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+6#64+213#64}

theorem single26Yes (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+26) (live : s.ms = none)
    (taken : Cc.e.eval s.flags = true) (valid : canonical (s.rip+6#64+213#64) = true) :
    Path base s [⟨base+26,6,[]⟩] (op26Yes s) := by
  have h : step ⟨.jcc .e 213, 6⟩ s = op26Yes s := by
    clear pc
    evaluateScalar op26Yes
    all_goals try rfl
  have p := one (off := 26) code (by decide +kernel) pc live (dec26 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op26No (s : Cpu) : Cpu :=
  {s with rip := s.rip+6#64}

theorem single26No (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+26) (live : s.ms = none)
    (taken : Cc.e.eval s.flags = false) :
    Path base s [⟨base+26,6,[]⟩] (op26No s) := by
  have h : step ⟨.jcc .e 213, 6⟩ s = op26No s := by
    evaluateScalar op26No
    all_goals try rfl
  have p := one (off := 26) code (by decide +kernel) pc live (dec26 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op32 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 64, rip := s.rip+9#64}

theorem single32 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+32) (live : s.ms = none) :
    Path base s [⟨base+32,9,[(.write,s.regs.rsp+32,8)]⟩] (op32 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 64), 9⟩ s = op32 s := by
    evaluateScalar op32
    all_goals try rfl
  have p := one (off := 32) code (by decide +kernel) pc live (dec32 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op41 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 24, rip := s.rip+9#64}

theorem single41 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+41) (live : s.ms = none) :
    Path base s [⟨base+41,9,[(.write,s.regs.rsp+40,8)]⟩] (op41 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ s = op41 s := by
    evaluateScalar op41
    all_goals try rfl
  have p := one (off := 41) code (by decide +kernel) pc live (dec41 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op50 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 40, rip := s.rip+9#64}

theorem single50 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+50) (live : s.ms = none) :
    Path base s [⟨base+50,9,[(.write,s.regs.rsp+48,8)]⟩] (op50 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 40), 9⟩ s = op50 s := by
    evaluateScalar op50
    all_goals try rfl
  have p := one (off := 50) code (by decide +kernel) pc live (dec50 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op59 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+224)}, rip := s.rip+7#64}

theorem single59 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+59) (live : s.ms = none) :
    Path base s [⟨base+59,7,[(.read,s.regs.r15+224,8)]⟩] (op59 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 224}), 7⟩ s = op59 s := by
    evaluateScalar op59
    all_goals try rfl
  have p := one (off := 59) code (by decide +kernel) pc live (dec59 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op66 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rax, rip := s.rip+5#64}

theorem single66 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+66) (live : s.ms = none) :
    Path base s [⟨base+66,5,[(.write,s.regs.rsp+56,8)]⟩] (op66 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩ s = op66 s := by
    evaluateScalar op66
    all_goals try rfl
  have p := one (off := 66) code (by decide +kernel) pc live (dec66 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op71 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+232)}, rip := s.rip+7#64}

theorem single71 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+71) (live : s.ms = none) :
    Path base s [⟨base+71,7,[(.read,s.regs.r15+232,8)]⟩] (op71 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 232}), 7⟩ s = op71 s := by
    evaluateScalar op71
    all_goals try rfl
  have p := one (off := 71) code (by decide +kernel) pc live (dec71 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op78 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rax, rip := s.rip+5#64}

theorem single78 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+78) (live : s.ms = none) :
    Path base s [⟨base+78,5,[(.write,s.regs.rsp+64,8)]⟩] (op78 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩ s = op78 s := by
    evaluateScalar op78
    all_goals try rfl
  have p := one (off := 78) code (by decide +kernel) pc live (dec78 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op83 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+240)}, rip := s.rip+7#64}

theorem single83 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+83) (live : s.ms = none) :
    Path base s [⟨base+83,7,[(.read,s.regs.r15+240,8)]⟩] (op83 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 240}), 7⟩ s = op83 s := by
    evaluateScalar op83
    all_goals try rfl
  have p := one (off := 83) code (by decide +kernel) pc live (dec83 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op90 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rax, rip := s.rip+5#64}

theorem single90 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+90) (live : s.ms = none) :
    Path base s [⟨base+90,5,[(.write,s.regs.rsp+72,8)]⟩] (op90 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩ s = op90 s := by
    evaluateScalar op90
    all_goals try rfl
  have p := one (off := 90) code (by decide +kernel) pc live (dec90 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op95 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+248)}, rip := s.rip+7#64}

theorem single95 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+95) (live : s.ms = none) :
    Path base s [⟨base+95,7,[(.read,s.regs.r15+248,8)]⟩] (op95 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 248}), 7⟩ s = op95 s := by
    evaluateScalar op95
    all_goals try rfl
  have p := one (off := 95) code (by decide +kernel) pc live (dec95 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op102 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.rax, rip := s.rip+5#64}

theorem single102 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+102) (live : s.ms = none) :
    Path base s [⟨base+102,5,[(.write,s.regs.rsp+80,8)]⟩] (op102 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩ s = op102 s := by
    evaluateScalar op102
    all_goals try rfl
  have p := one (off := 102) code (by decide +kernel) pc live (dec102 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op107 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+256)}, rip := s.rip+7#64}

theorem single107 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+107) (live : s.ms = none) :
    Path base s [⟨base+107,7,[(.read,s.regs.r15+256,8)]⟩] (op107 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 256}), 7⟩ s = op107 s := by
    evaluateScalar op107
    all_goals try rfl
  have p := one (off := 107) code (by decide +kernel) pc live (dec107 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op114 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) s.regs.rax, rip := s.rip+5#64}

theorem single114 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+114) (live : s.ms = none) :
    Path base s [⟨base+114,5,[(.write,s.regs.rsp+88,8)]⟩] (op114 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩ s = op114 s := by
    evaluateScalar op114
    all_goals try rfl
  have p := one (off := 114) code (by decide +kernel) pc live (dec114 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op119 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+1},flags := Flags.inc .q s.regs.rax s.flags, rip := s.rip+3#64}

theorem single119 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+119) (live : s.ms = none) :
    Path base s [⟨base+119,3,[]⟩] (op119 s) := by
  have h : step ⟨.un .inc .q (.reg .rax), 3⟩ s = op119 s := by
    evaluateScalar op119
    all_goals try rfl
  have p := one (off := 119) code (by decide +kernel) pc live (dec119 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op122 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r15+256) s.regs.rax, rip := s.rip+7#64}

theorem single122 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+122) (live : s.ms = none) :
    Path base s [⟨base+122,7,[(.write,s.regs.r15+256,8)]⟩] (op122 s) := by
  have h : step ⟨.mov .q (.mem {base := some .r15, disp := 256}) (.reg .rax), 7⟩ s = op122 s := by
    evaluateScalar op122
    all_goals try rfl
  have p := one (off := 122) code (by decide +kernel) pc live (dec122 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op129 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single129 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+129) (live : s.ms = none) :
    Path base s [⟨base+129,5,[]⟩] (op129 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = op129 s := by
    evaluateScalar op129
    all_goals try rfl
  have p := one (off := 129) code (by decide +kernel) pc live (dec129 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op134 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+96}, rip := s.rip+5#64}

theorem single134 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+134) (live : s.ms = none) :
    Path base s [⟨base+134,5,[]⟩] (op134 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 96}, 5⟩ s = op134 s := by
    evaluateScalar op134
    all_goals try rfl
  have p := one (off := 134) code (by decide +kernel) pc live (dec134 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op144 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 32}, rip := s.rip+5#64}

theorem single144 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+144) (live : s.ms = none) :
    Path base s [⟨base+144,5,[]⟩] (op144 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ s = op144 s := by
    evaluateScalar op144
    all_goals try rfl
  have p := one (off := 144) code (by decide +kernel) pc live (dec144 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op149 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 s.regs.rdx s.flags, rip := s.rip+3#64}

theorem single149 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+149) (live : s.ms = none) :
    Path base s [⟨base+149,3,[]⟩] (op149 s) := by
  have h : step ⟨.bin .cmp .q (.reg .r12) (.reg .rdx), 3⟩ s = op149 s := by
    evaluateScalar op149
    all_goals try rfl
  have p := one (off := 149) code (by decide +kernel) pc live (dec149 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op152 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := if Cc.b.eval s.flags then s.regs.r12 else s.regs.rdx}, rip := s.rip+4#64}

theorem single152 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+152) (live : s.ms = none) :
    Path base s [⟨base+152,4,[]⟩] (op152 s) := by
  have h : step ⟨.cmov .b .q .rdx (.reg .r12), 4⟩ s = op152 s := by
    evaluateScalar op152
    all_goals try rfl
  have p := one (off := 152) code (by decide +kernel) pc live (dec152 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op156 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.r12 - s.regs.rdx},flags := Flags.sub .q s.regs.r12 s.regs.rdx s.flags, rip := s.rip+3#64}

theorem single156 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+156) (live : s.ms = none) :
    Path base s [⟨base+156,3,[]⟩] (op156 s) := by
  have h : step ⟨.bin .sub .q (.reg .r12) (.reg .rdx), 3⟩ s = op156 s := by
    evaluateScalar op156
    all_goals try rfl
  have p := one (off := 156) code (by decide +kernel) pc live (dec156 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op159 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp}, rip := s.rip+3#64}

theorem single159 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+159) (live : s.ms = none) :
    Path base s [⟨base+159,3,[]⟩] (op159 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ s = op159 s := by
    evaluateScalar op159
    all_goals try rfl
  have p := one (off := 159) code (by decide +kernel) pc live (dec159 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op162 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+96}, rip := s.rip+5#64}

theorem single162 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+162) (live : s.ms = none) :
    Path base s [⟨base+162,5,[]⟩] (op162 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 96}, 5⟩ s = op162 s := by
    evaluateScalar op162
    all_goals try rfl
  have p := one (off := 162) code (by decide +kernel) pc live (dec162 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op167 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single167 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+167) (live : s.ms = none) :
    Path base s [⟨base+167,3,[]⟩] (op167 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op167 s := by
    evaluateScalar op167
    all_goals try rfl
  have p := one (off := 167) code (by decide +kernel) pc live (dec167 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op170 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single170 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+170) (live : s.ms = none) :
    Path base s [⟨base+170,3,[]⟩] (op170 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op170 s := by
    evaluateScalar op170
    all_goals try rfl
  have p := one (off := 170) code (by decide +kernel) pc live (dec170 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op173 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single173 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+173) (live : s.ms = none) :
    Path base s [⟨base+173,3,[]⟩] (op173 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op173 s := by
    evaluateScalar op173
    all_goals try rfl
  have p := one (off := 173) code (by decide +kernel) pc live (dec173 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op176Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+51#64}

theorem single176Yes (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+176) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = true) (valid : canonical (s.rip+2#64+51#64) = true) :
    Path base s [⟨base+176,2,[]⟩] (op176Yes s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op176Yes s := by
    clear pc
    evaluateScalar op176Yes
    all_goals try rfl
  have p := one (off := 176) code (by decide +kernel) pc live (dec176 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op176No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single176No (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+176) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+176,2,[]⟩] (op176No s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op176No s := by
    evaluateScalar op176No
    all_goals try rfl
  have p := one (off := 176) code (by decide +kernel) pc live (dec176 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op178 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+128) s.regs.rdx, rip := s.rip+8#64}

theorem single178 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+178) (live : s.ms = none) :
    Path base s [⟨base+178,8,[(.write,s.regs.rsp+128,8)]⟩] (op178 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 128}) (.reg .rdx), 8⟩ s = op178 s := by
    evaluateScalar op178
    all_goals try rfl
  have p := one (off := 178) code (by decide +kernel) pc live (dec178 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op186 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single186 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+186) (live : s.ms = none) :
    Path base s [⟨base+186,4,[]⟩] (op186 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op186 s := by
    evaluateScalar op186
    all_goals try rfl
  have p := one (off := 186) code (by decide +kernel) pc live (dec186 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op190 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+136) s.regs.rcx, rip := s.rip+8#64}

theorem single190 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+190) (live : s.ms = none) :
    Path base s [⟨base+190,8,[(.write,s.regs.rsp+136,8)]⟩] (op190 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 136}) (.reg .rcx), 8⟩ s = op190 s := by
    evaluateScalar op190
    all_goals try rfl
  have p := one (off := 190) code (by decide +kernel) pc live (dec190 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op198 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+128}, rip := s.rip+8#64}

theorem single198 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+198) (live : s.ms = none) :
    Path base s [⟨base+198,8,[]⟩] (op198 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 128}, 8⟩ s = op198 s := by
    evaluateScalar op198
    all_goals try rfl
  have p := one (off := 198) code (by decide +kernel) pc live (dec198 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op211 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+128)}, rip := s.rip+8#64}

theorem single211 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+211) (live : s.ms = none) :
    Path base s [⟨base+211,8,[(.read,s.regs.rsp+128,8)]⟩] (op211 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 128}), 8⟩ s = op211 s := by
    evaluateScalar op211
    all_goals try rfl
  have p := one (off := 211) code (by decide +kernel) pc live (dec211 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op219 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+136)}, rip := s.rip+8#64}

theorem single219 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+219) (live : s.ms = none) :
    Path base s [⟨base+219,8,[(.read,s.regs.rsp+136,8)]⟩] (op219 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 136}), 8⟩ s = op219 s := by
    evaluateScalar op219
    all_goals try rfl
  have p := one (off := 219) code (by decide +kernel) pc live (dec219 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op227 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single227 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+227) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+227,2,[]⟩] (op227 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op227 s := by
    clear pc
    evaluateScalar op227
    all_goals try rfl
  have p := one (off := 227) code (by decide +kernel) pc live (dec227 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op229 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3#64}

theorem single229 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+229) (live : s.ms = none) :
    Path base s [⟨base+229,3,[]⟩] (op229 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op229 s := by
    evaluateScalar op229
    all_goals try rfl
  have p := one (off := 229) code (by decide +kernel) pc live (dec229 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op234 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3#64}

theorem single234 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+234) (live : s.ms = none) :
    Path base s [⟨base+234,3,[]⟩] (op234 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op234 s := by
    evaluateScalar op234
    all_goals try rfl
  have p := one (off := 234) code (by decide +kernel) pc live (dec234 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op237 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rax}, rip := s.rip+3#64}

theorem single237 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+237) (live : s.ms = none) :
    Path base s [⟨base+237,3,[]⟩] (op237 s) := by
  have h : step ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩ s = op237 s := by
    evaluateScalar op237
    all_goals try rfl
  have p := one (off := 237) code (by decide +kernel) pc live (dec237 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op240 (s : Cpu) : Cpu :=
  {s with rip := s.rip+5#64+(-222#64)}

theorem single240 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+240) (live : s.ms = none) (valid : canonical (s.rip+5#64+(-222#64)) = true) :
    Path base s [⟨base+240,5,[]⟩] (op240 s) := by
  have h : step ⟨.jmp (.rel (-222)), 5⟩ s = op240 s := by
    clear pc
    change canonical (s.rip+5#64+18446744073709551394#64) = true at valid
    evaluateScalar op240
    all_goals try rfl
  have p := one (off := 240) code (by decide +kernel) pc live (dec240 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op245 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+152}, flags := Flags.add .q s.regs.rsp 152 s.flags, rip := s.rip+7#64}

theorem single245 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+245) (live : s.ms = none) :
    Path base s [⟨base+245,7,[]⟩] (op245 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 152), 7⟩ s = op245 s := by
    evaluateScalar op245
    all_goals try rfl
  have p := one (off := 245) code (by decide +kernel) pc live (dec245 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.Random.X86_64
