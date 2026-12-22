import Proofs.QuicPeerIDOkX86Prefix
namespace Quic.PeerIDOk.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.PeerIDOk.Registered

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
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rbp+312)}, rip := s.rip+7#64}

theorem single17 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,7,[(.read,s.regs.rbp+312,8)]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .r12) (.mem {base := some .rbp, disp := 312}), 7⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live (dec17 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op24 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 42 s.flags, rip := s.rip+4#64}

theorem single24 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+24) (live : s.ms = none) :
    Path base s [⟨base+24,4,[]⟩] (op24 s) := by
  have h : step ⟨.bin .cmp .q (.reg .r12) (.imm 42), 4⟩ s = op24 s := by
    evaluateScalar op24
    all_goals try rfl
  have p := one (off := 24) code (by decide +kernel) pc live (dec24 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op28Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+114#64}

theorem single28Yes (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+28) (live : s.ms = none)
    (taken : Cc.a.eval s.flags = true) (valid : canonical (s.rip+2#64+114#64) = true) :
    Path base s [⟨base+28,2,[]⟩] (op28Yes s) := by
  have h : step ⟨.jcc .a 114, 2⟩ s = op28Yes s := by
    clear pc
    evaluateScalar op28Yes
    all_goals try rfl
  have p := one (off := 28) code (by decide +kernel) pc live (dec28 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op28No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single28No (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+28) (live : s.ms = none)
    (taken : Cc.a.eval s.flags = false) :
    Path base s [⟨base+28,2,[]⟩] (op28No s) := by
  have h : step ⟨.jcc .a 114, 2⟩ s = op28No s := by
    evaluateScalar op28No
    all_goals try rfl
  have p := one (off := 28) code (by decide +kernel) pc live (dec28 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op30 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+190) 0, rip := s.rip+8#64}

theorem single30 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+30) (live : s.ms = none) :
    Path base s [⟨base+30,8,[(.write,s.regs.rsp+190,1)]⟩] (op30 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rsp, disp := 190}) (.imm 0), 8⟩ s = op30 s := by
    evaluateScalar op30
    all_goals try rfl
  have p := one (off := 30) code (by decide +kernel) pc live (dec30 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op38 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+191) (s.regs.r12 &&& 255#64), rip := s.rip+8#64}

theorem single38 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+38) (live : s.ms = none) :
    Path base s [⟨base+38,8,[(.write,s.regs.rsp+191,1)]⟩] (op38 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rsp, disp := 191}) (.reg .r12), 8⟩ s = op38 s := by
    evaluateScalar op38
    all_goals try rfl
  have p := one (off := 38) code (by decide +kernel) pc live (dec38 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op46 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+192}, rip := s.rip+8#64}

theorem single46 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+46) (live : s.ms = none) :
    Path base s [⟨base+46,8,[]⟩] (op46 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 192}, 8⟩ s = op46 s := by
    evaluateScalar op46
    all_goals try rfl
  have p := one (off := 46) code (by decide +kernel) pc live (dec46 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op54 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp+320}, rip := s.rip+7#64}

theorem single54 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+54) (live : s.ms = none) :
    Path base s [⟨base+54,7,[]⟩] (op54 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbp, disp := 320}, 7⟩ s = op54 s := by
    evaluateScalar op54
    all_goals try rfl
  have p := one (off := 54) code (by decide +kernel) pc live (dec54 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op61 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r12}, rip := s.rip+3#64}

theorem single61 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+61) (live : s.ms = none) :
    Path base s [⟨base+61,3,[]⟩] (op61 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩ s = op61 s := by
    evaluateScalar op61
    all_goals try rfl
  have p := one (off := 61) code (by decide +kernel) pc live (dec61 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op64 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single64 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+64) (live : s.ms = none) :
    Path base s [⟨base+64,3,[]⟩] (op64 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op64 s := by
    evaluateScalar op64
    all_goals try rfl
  have p := one (off := 64) code (by decide +kernel) pc live (dec64 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op67 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single67 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+67) (live : s.ms = none) :
    Path base s [⟨base+67,3,[]⟩] (op67 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op67 s := by
    evaluateScalar op67
    all_goals try rfl
  have p := one (off := 67) code (by decide +kernel) pc live (dec67 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op70 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single70 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+70) (live : s.ms = none) :
    Path base s [⟨base+70,3,[]⟩] (op70 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op70 s := by
    evaluateScalar op70
    all_goals try rfl
  have p := one (off := 70) code (by decide +kernel) pc live (dec70 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op73No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single73No (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+73) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+73,2,[]⟩] (op73No s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op73No s := by
    evaluateScalar op73No
    all_goals try rfl
  have p := one (off := 73) code (by decide +kernel) pc live (dec73 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op75 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+240) s.regs.rdx, rip := s.rip+8#64}

theorem single75 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+75) (live : s.ms = none) :
    Path base s [⟨base+75,8,[(.write,s.regs.rsp+240,8)]⟩] (op75 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 240}) (.reg .rdx), 8⟩ s = op75 s := by
    evaluateScalar op75
    all_goals try rfl
  have p := one (off := 75) code (by decide +kernel) pc live (dec75 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op83 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single83 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+83) (live : s.ms = none) :
    Path base s [⟨base+83,4,[]⟩] (op83 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op83 s := by
    evaluateScalar op83
    all_goals try rfl
  have p := one (off := 83) code (by decide +kernel) pc live (dec83 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op87 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+248) s.regs.rcx, rip := s.rip+8#64}

theorem single87 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+87) (live : s.ms = none) :
    Path base s [⟨base+87,8,[(.write,s.regs.rsp+248,8)]⟩] (op87 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 248}) (.reg .rcx), 8⟩ s = op87 s := by
    evaluateScalar op87
    all_goals try rfl
  have p := one (off := 87) code (by decide +kernel) pc live (dec87 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op95 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+240}, rip := s.rip+8#64}

theorem single95 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+95) (live : s.ms = none) :
    Path base s [⟨base+95,8,[]⟩] (op95 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 240}, 8⟩ s = op95 s := by
    evaluateScalar op95
    all_goals try rfl
  have p := one (off := 95) code (by decide +kernel) pc live (dec95 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op108 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+240)}, rip := s.rip+8#64}

theorem single108 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+108) (live : s.ms = none) :
    Path base s [⟨base+108,8,[(.read,s.regs.rsp+240,8)]⟩] (op108 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 240}), 8⟩ s = op108 s := by
    evaluateScalar op108
    all_goals try rfl
  have p := one (off := 108) code (by decide +kernel) pc live (dec108 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op116 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+248)}, rip := s.rip+8#64}

theorem single116 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+116) (live : s.ms = none) :
    Path base s [⟨base+116,8,[(.read,s.regs.rsp+248,8)]⟩] (op116 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 248}), 8⟩ s = op116 s := by
    evaluateScalar op116
    all_goals try rfl
  have p := one (off := 116) code (by decide +kernel) pc live (dec116 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op124 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single124 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+124) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+124,2,[]⟩] (op124 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op124 s := by
    clear pc
    evaluateScalar op124
    all_goals try rfl
  have p := one (off := 124) code (by decide +kernel) pc live (dec124 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op134 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.r12+2}, rip := s.rip+5#64}

theorem single134 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+134) (live : s.ms = none) :
    Path base s [⟨base+134,5,[]⟩] (op134 s) := by
  have h : step ⟨.lea .q .r13 {base := some .r12, disp := 2}, 5⟩ s = op134 s := by
    evaluateScalar op134
    all_goals try rfl
  have p := one (off := 134) code (by decide +kernel) pc live (dec134 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op139 (s : Cpu) : Cpu :=
  {s with rip := s.rip+5#64+148#64}

theorem single139 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+139) (live : s.ms = none) (valid : canonical (s.rip+5#64+148#64) = true) :
    Path base s [⟨base+139,5,[]⟩] (op139 s) := by
  have h : step ⟨.jmp (.rel 148), 5⟩ s = op139 s := by
    clear pc
    evaluateScalar op139
    all_goals try rfl
  have p := one (off := 139) code (by decide +kernel) pc live (dec139 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op144 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) s.regs.r12, rip := s.rip+5#64}

theorem single144 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+144) (live : s.ms = none) :
    Path base s [⟨base+144,5,[(.write,s.regs.rsp+48,8)]⟩] (op144 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .r12), 5⟩ s = op144 s := by
    evaluateScalar op144
    all_goals try rfl
  have p := one (off := 144) code (by decide +kernel) pc live (dec144 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op149 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 152, rip := s.rip+9#64}

theorem single149 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+149) (live : s.ms = none) :
    Path base s [⟨base+149,9,[(.write,s.regs.rsp+32,8)]⟩] (op149 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 152), 9⟩ s = op149 s := by
    evaluateScalar op149
    all_goals try rfl
  have p := one (off := 149) code (by decide +kernel) pc live (dec149 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op158 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 24, rip := s.rip+9#64}

theorem single158 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+158) (live : s.ms = none) :
    Path base s [⟨base+158,9,[(.write,s.regs.rsp+40,8)]⟩] (op158 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ s = op158 s := by
    evaluateScalar op158
    all_goals try rfl
  have p := one (off := 158) code (by decide +kernel) pc live (dec158 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op167 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+56}, rip := s.rip+5#64}

theorem single167 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+167) (live : s.ms = none) :
    Path base s [⟨base+167,5,[]⟩] (op167 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 56}, 5⟩ s = op167 s := by
    evaluateScalar op167
    all_goals try rfl
  have p := one (off := 167) code (by decide +kernel) pc live (dec167 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op172 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp+320}, rip := s.rip+7#64}

theorem single172 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+172) (live : s.ms = none) :
    Path base s [⟨base+172,7,[]⟩] (op172 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbp, disp := 320}, 7⟩ s = op172 s := by
    evaluateScalar op172
    all_goals try rfl
  have p := one (off := 172) code (by decide +kernel) pc live (dec172 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op179 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r12}, rip := s.rip+3#64}

theorem single179 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+179) (live : s.ms = none) :
    Path base s [⟨base+179,3,[]⟩] (op179 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩ s = op179 s := by
    evaluateScalar op179
    all_goals try rfl
  have p := one (off := 179) code (by decide +kernel) pc live (dec179 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op182 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single182 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+182) (live : s.ms = none) :
    Path base s [⟨base+182,3,[]⟩] (op182 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op182 s := by
    evaluateScalar op182
    all_goals try rfl
  have p := one (off := 182) code (by decide +kernel) pc live (dec182 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op185 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single185 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+185) (live : s.ms = none) :
    Path base s [⟨base+185,3,[]⟩] (op185 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op185 s := by
    evaluateScalar op185
    all_goals try rfl
  have p := one (off := 185) code (by decide +kernel) pc live (dec185 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op188 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single188 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+188) (live : s.ms = none) :
    Path base s [⟨base+188,3,[]⟩] (op188 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op188 s := by
    evaluateScalar op188
    all_goals try rfl
  have p := one (off := 188) code (by decide +kernel) pc live (dec188 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op191No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single191No (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+191) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+191,2,[]⟩] (op191No s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op191No s := by
    evaluateScalar op191No
    all_goals try rfl
  have p := one (off := 191) code (by decide +kernel) pc live (dec191 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op193 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+240) s.regs.rdx, rip := s.rip+8#64}

theorem single193 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+193) (live : s.ms = none) :
    Path base s [⟨base+193,8,[(.write,s.regs.rsp+240,8)]⟩] (op193 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 240}) (.reg .rdx), 8⟩ s = op193 s := by
    evaluateScalar op193
    all_goals try rfl
  have p := one (off := 193) code (by decide +kernel) pc live (dec193 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op201 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single201 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+201) (live : s.ms = none) :
    Path base s [⟨base+201,4,[]⟩] (op201 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op201 s := by
    evaluateScalar op201
    all_goals try rfl
  have p := one (off := 201) code (by decide +kernel) pc live (dec201 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op205 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+248) s.regs.rcx, rip := s.rip+8#64}

theorem single205 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+205) (live : s.ms = none) :
    Path base s [⟨base+205,8,[(.write,s.regs.rsp+248,8)]⟩] (op205 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 248}) (.reg .rcx), 8⟩ s = op205 s := by
    evaluateScalar op205
    all_goals try rfl
  have p := one (off := 205) code (by decide +kernel) pc live (dec205 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op213 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+240}, rip := s.rip+8#64}

theorem single213 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+213) (live : s.ms = none) :
    Path base s [⟨base+213,8,[]⟩] (op213 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 240}, 8⟩ s = op213 s := by
    evaluateScalar op213
    all_goals try rfl
  have p := one (off := 213) code (by decide +kernel) pc live (dec213 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op226 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+240)}, rip := s.rip+8#64}

theorem single226 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+226) (live : s.ms = none) :
    Path base s [⟨base+226,8,[(.read,s.regs.rsp+240,8)]⟩] (op226 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 240}), 8⟩ s = op226 s := by
    evaluateScalar op226
    all_goals try rfl
  have p := one (off := 226) code (by decide +kernel) pc live (dec226 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op234 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+248)}, rip := s.rip+8#64}

theorem single234 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+234) (live : s.ms = none) :
    Path base s [⟨base+234,8,[(.read,s.regs.rsp+248,8)]⟩] (op234 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 248}), 8⟩ s = op234 s := by
    evaluateScalar op234
    all_goals try rfl
  have p := one (off := 234) code (by decide +kernel) pc live (dec234 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op242 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single242 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+242) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+242,2,[]⟩] (op242 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op242 s := by
    clear pc
    evaluateScalar op242
    all_goals try rfl
  have p := one (off := 242) code (by decide +kernel) pc live (dec242 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op252 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+190) 18, rip := s.rip+8#64}

theorem single252 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+252) (live : s.ms = none) :
    Path base s [⟨base+252,8,[(.write,s.regs.rsp+190,1)]⟩] (op252 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rsp, disp := 190}) (.imm 18), 8⟩ s = op252 s := by
    evaluateScalar op252
    all_goals try rfl
  have p := one (off := 252) code (by decide +kernel) pc live (dec252 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op260 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+191) 32, rip := s.rip+8#64}

theorem single260 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+260) (live : s.ms = none) :
    Path base s [⟨base+260,8,[(.write,s.regs.rsp+191,1)]⟩] (op260 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rsp, disp := 191}) (.imm 32), 8⟩ s = op260 s := by
    evaluateScalar op260
    all_goals try rfl
  have p := one (off := 260) code (by decide +kernel) pc live (dec260 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op268 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single268 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+268) (live : s.ms = none) :
    Path base s [⟨base+268,5,[]⟩] (op268 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = op268 s := by
    evaluateScalar op268
    all_goals try rfl
  have p := one (off := 268) code (by decide +kernel) pc live (dec268 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op273 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+192}, rip := s.rip+8#64}

theorem single273 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+273) (live : s.ms = none) :
    Path base s [⟨base+273,8,[]⟩] (op273 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 192}, 8⟩ s = op273 s := by
    evaluateScalar op273
    all_goals try rfl
  have p := one (off := 273) code (by decide +kernel) pc live (dec273 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op286 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := 34}, rip := s.rip+6#64}

theorem single286 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+286) (live : s.ms = none) :
    Path base s [⟨base+286,6,[]⟩] (op286 s) := by
  have h : step ⟨.mov .d (.reg .r13) (.imm 34), 6⟩ s = op286 s := by
    evaluateScalar op286
    all_goals try rfl
  have p := one (off := 286) code (by decide +kernel) pc live (dec286 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op292 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+190}, rip := s.rip+8#64}

theorem single292 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+292) (live : s.ms = none) :
    Path base s [⟨base+292,8,[]⟩] (op292 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 190}, 8⟩ s = op292 s := by
    evaluateScalar op292
    all_goals try rfl
  have p := one (off := 292) code (by decide +kernel) pc live (dec292 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op300 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13}, rip := s.rip+3#64}

theorem single300 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+300) (live : s.ms = none) :
    Path base s [⟨base+300,3,[]⟩] (op300 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ s = op300 s := by
    evaluateScalar op300
    all_goals try rfl
  have p := one (off := 300) code (by decide +kernel) pc live (dec300 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op303 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rbp+656}, rip := s.rip+7#64}

theorem single303 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+303) (live : s.ms = none) :
    Path base s [⟨base+303,7,[]⟩] (op303 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rbp, disp := 656}, 7⟩ s = op303 s := by
    evaluateScalar op303
    all_goals try rfl
  have p := one (off := 303) code (by decide +kernel) pc live (dec303 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op310 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbp+648)}, rip := s.rip+7#64}

theorem single310 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+310) (live : s.ms = none) :
    Path base s [⟨base+310,7,[(.read,s.regs.rbp+648,8)]⟩] (op310 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbp, disp := 648}), 7⟩ s = op310 s := by
    evaluateScalar op310
    all_goals try rfl
  have p := one (off := 310) code (by decide +kernel) pc live (dec310 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op317 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+256) s.regs.rsi, rip := s.rip+8#64}

theorem single317 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+317) (live : s.ms = none) :
    Path base s [⟨base+317,8,[(.write,s.regs.rsp+256,8)]⟩] (op317 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 256}) (.reg .rsi), 8⟩ s = op317 s := by
    evaluateScalar op317
    all_goals try rfl
  have p := one (off := 317) code (by decide +kernel) pc live (dec317 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op325 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+264) s.regs.rcx, rip := s.rip+8#64}

theorem single325 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+325) (live : s.ms = none) :
    Path base s [⟨base+325,8,[(.write,s.regs.rsp+264,8)]⟩] (op325 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 264}) (.reg .rcx), 8⟩ s = op325 s := by
    evaluateScalar op325
    all_goals try rfl
  have p := one (off := 325) code (by decide +kernel) pc live (dec325 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op333 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+256}, rip := s.rip+8#64}

theorem single333 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+333) (live : s.ms = none) :
    Path base s [⟨base+333,8,[]⟩] (op333 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 256}, 8⟩ s = op333 s := by
    evaluateScalar op333
    all_goals try rfl
  have p := one (off := 333) code (by decide +kernel) pc live (dec333 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op341 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+264}, rip := s.rip+8#64}

theorem single341 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+341) (live : s.ms = none) :
    Path base s [⟨base+341,8,[]⟩] (op341 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rsp, disp := 264}, 8⟩ s = op341 s := by
    evaluateScalar op341
    all_goals try rfl
  have p := one (off := 341) code (by decide +kernel) pc live (dec341 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op349 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+272}, rip := s.rip+8#64}

theorem single349 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+349) (live : s.ms = none) :
    Path base s [⟨base+349,8,[]⟩] (op349 s) := by
  have h : step ⟨.lea .q .r8 {base := some .rsp, disp := 272}, 8⟩ s = op349 s := by
    evaluateScalar op349
    all_goals try rfl
  have p := one (off := 349) code (by decide +kernel) pc live (dec349 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op362 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+272)}, rip := s.rip+8#64}

theorem single362 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+362) (live : s.ms = none) :
    Path base s [⟨base+362,8,[(.read,s.regs.rsp+272,8)]⟩] (op362 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 272}), 8⟩ s = op362 s := by
    evaluateScalar op362
    all_goals try rfl
  have p := one (off := 362) code (by decide +kernel) pc live (dec362 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op370 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+296}, flags := Flags.add .q s.regs.rsp 296 s.flags, rip := s.rip+7#64}

theorem single370 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+370) (live : s.ms = none) :
    Path base s [⟨base+370,7,[]⟩] (op370 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 296), 7⟩ s = op370 s := by
    evaluateScalar op370
    all_goals try rfl
  have p := one (off := 370) code (by decide +kernel) pc live (dec370 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.PeerIDOk.X86_64
