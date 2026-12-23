import Proofs.QuicHpCoreX86Restore
import Proofs.QuicInitialDeriveAllocation

namespace Quic.HpCore.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HpCore.Registered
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
  {s with regs := {s.regs with rbp := s.regs.rdx}, rip := s.rip+3#64}

theorem single17 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,3,[]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live (dec17 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsi)}, rip := s.rip+3#64}

theorem single20 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,3,[(.read,s.regs.rsi,8)]⟩] (op20 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live (dec20 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsi+8)}, rip := s.rip+4#64}

theorem single23 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+23) (live : s.ms = none) :
    Path base s [⟨base+23,4,[(.read,s.regs.rsi+8,8)]⟩] (op23 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi, disp := 8}), 4⟩ s = op23 s := by
    evaluateScalar op23
    all_goals try rfl
  have p := one (off := 23) code (by decide +kernel) pc live (dec23 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op27 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+112) (s.regs.rax), rip := s.rip+5#64}

theorem single27 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+27) (live : s.ms = none) :
    Path base s [⟨base+27,5,[(.write,s.regs.rsp+112,8)]⟩] (op27 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩ s = op27 s := by
    evaluateScalar op27
    all_goals try rfl
  have p := one (off := 27) code (by decide +kernel) pc live (dec27 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op32 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+120) (s.regs.rcx), rip := s.rip+5#64}

theorem single32 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+32) (live : s.ms = none) :
    Path base s [⟨base+32,5,[(.write,s.regs.rsp+120,8)]⟩] (op32 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 120}) (.reg .rcx), 5⟩ s = op32 s := by
    evaluateScalar op32
    all_goals try rfl
  have p := one (off := 32) code (by decide +kernel) pc live (dec32 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op37 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 16}, rip := s.rip+5#64}

theorem single37 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+37) (live : s.ms = none) :
    Path base s [⟨base+37,5,[]⟩] (op37 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.imm 16), 5⟩ s = op37 s := by
    evaluateScalar op37
    all_goals try rfl
  have p := one (off := 37) code (by decide +kernel) pc live (dec37 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op42 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) (s.regs.rax), rip := s.rip+5#64}

theorem single42 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+42) (live : s.ms = none) :
    Path base s [⟨base+42,5,[(.write,s.regs.rsp+48,8)]⟩] (op42 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ s = op42 s := by
    evaluateScalar op42
    all_goals try rfl
  have p := one (off := 42) code (by decide +kernel) pc live (dec42 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op47 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) (40), rip := s.rip+9#64}

theorem single47 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+47) (live : s.ms = none) :
    Path base s [⟨base+47,9,[(.write,s.regs.rsp+32,8)]⟩] (op47 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 40), 9⟩ s = op47 s := by
    evaluateScalar op47
    all_goals try rfl
  have p := one (off := 47) code (by decide +kernel) pc live (dec47 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op56 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) (24), rip := s.rip+9#64}

theorem single56 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+56) (live : s.ms = none) :
    Path base s [⟨base+56,9,[(.write,s.regs.rsp+40,8)]⟩] (op56 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ s = op56 s := by
    evaluateScalar op56
    all_goals try rfl
  have p := one (off := 56) code (by decide +kernel) pc live (dec56 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op65 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) (0), rip := s.rip+9#64}

theorem single65 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+65) (live : s.ms = none) :
    Path base s [⟨base+65,9,[(.write,s.regs.rsp+56,8)]⟩] (op65 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩ s = op65 s := by
    evaluateScalar op65
    all_goals try rfl
  have p := one (off := 65) code (by decide +kernel) pc live (dec65 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op74 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) (0), rip := s.rip+9#64}

theorem single74 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+74) (live : s.ms = none) :
    Path base s [⟨base+74,9,[(.write,s.regs.rsp+64,8)]⟩] (op74 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 0), 9⟩ s = op74 s := by
    evaluateScalar op74
    all_goals try rfl
  have p := one (off := 74) code (by decide +kernel) pc live (dec74 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op83 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) (40), rip := s.rip+9#64}

theorem single83 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+83) (live : s.ms = none) :
    Path base s [⟨base+83,9,[(.write,s.regs.rsp+72,8)]⟩] (op83 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.imm 40), 9⟩ s = op83 s := by
    evaluateScalar op83
    all_goals try rfl
  have p := one (off := 83) code (by decide +kernel) pc live (dec83 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op92 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+112}, rip := s.rip+5#64}

theorem single92 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+92) (live : s.ms = none) :
    Path base s [⟨base+92,5,[]⟩] (op92 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 112}, 5⟩ s = op92 s := by
    evaluateScalar op92
    all_goals try rfl
  have p := one (off := 92) code (by decide +kernel) pc live (dec92 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op97 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single97 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+97) (live : s.ms = none) :
    Path base s [⟨base+97,5,[]⟩] (op97 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ s = op97 s := by
    evaluateScalar op97
    all_goals try rfl
  have p := one (off := 97) code (by decide +kernel) pc live (dec97 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op102 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+72}, rip := s.rip+5#64}

theorem single102 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+102) (live : s.ms = none) :
    Path base s [⟨base+102,5,[]⟩] (op102 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rsp, disp := 72}, 5⟩ s = op102 s := by
    evaluateScalar op102
    all_goals try rfl
  have p := one (off := 102) code (by decide +kernel) pc live (dec102 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op112 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rax &&& s.regs.rax) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single112 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+112) (live : s.ms = none) :
    Path base s [⟨base+112,3,[]⟩] (op112 s) := by
  have h : step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ s = op112 s := by
    evaluateScalar op112
    all_goals try rfl
  have p := one (off := 112) code (by decide +kernel) pc live (dec112 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op115 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+18) else {s with rip := s.rip+2#64}

theorem single115 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+115) (live : s.ms = none) :
    Path base s [⟨base+115,2,[]⟩] (op115 s) := by
  have h : step ⟨.jcc .ne 18, 2⟩ s = op115 s := by
    evaluateScalar op115
    all_goals try rfl
  have p := one (off := 115) code (by decide +kernel) pc live (dec115 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op117 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.mem.readSize .q (s.regs.rsp+96)}, rip := s.rip+5#64}

theorem single117 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+117) (live : s.ms = none) :
    Path base s [⟨base+117,5,[(.read,s.regs.rsp+96,8)]⟩] (op117 s) := by
  have h : step ⟨.mov .q (.reg .r8) (.mem {base := some .rsp, disp := 96}), 5⟩ s = op117 s := by
    evaluateScalar op117
    all_goals try rfl
  have p := one (off := 117) code (by decide +kernel) pc live (dec117 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op122 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+104)}, rip := s.rip+5#64}

theorem single122 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+122) (live : s.ms = none) :
    Path base s [⟨base+122,5,[(.read,s.regs.rsp+104,8)]⟩] (op122 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 104}), 5⟩ s = op122 s := by
    evaluateScalar op122
    all_goals try rfl
  have p := one (off := 122) code (by decide +kernel) pc live (dec122 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op127 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp) (s.regs.r8), rip := s.rip+4#64}

theorem single127 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+127) (live : s.ms = none) :
    Path base s [⟨base+127,4,[(.write,s.regs.rbp,8)]⟩] (op127 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rbp}) (.reg .r8), 4⟩ s = op127 s := by
    evaluateScalar op127
    all_goals try rfl
  have p := one (off := 127) code (by decide +kernel) pc live (dec127 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op131 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+8) (s.regs.rcx), rip := s.rip+4#64}

theorem single131 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+131) (live : s.ms = none) :
    Path base s [⟨base+131,4,[(.write,s.regs.rbp+8,8)]⟩] (op131 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rbp, disp := 8}) (.reg .rcx), 4⟩ s = op131 s := by
    evaluateScalar op131
    all_goals try rfl
  have p := one (off := 131) code (by decide +kernel) pc live (dec131 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.HpCore.X86_64
