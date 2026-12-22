import Proofs.QuicFinishedMacX86Resume

namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within Delta inside plus Header)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

variable {link : LinkProfile}


set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def op138 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single138 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+138) (live : s.ms = none) :
    Path base s [⟨base+138,3,[]⟩] (op138 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op138 s := by
    evaluateScalar op138
    all_goals try rfl
  have p := one (off := 138) code (by decide +kernel) pc live (dec138 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op141 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single141 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+141) (live : s.ms = none) :
    Path base s [⟨base+141,3,[]⟩] (op141 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op141 s := by
    evaluateScalar op141
    all_goals try rfl
  have p := one (off := 141) code (by decide +kernel) pc live (dec141 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op144 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+51) else {s with rip := s.rip+2#64}

theorem single144 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+144) (live : s.ms = none) :
    Path base s [⟨base+144,2,[]⟩] (op144 s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op144 s := by
    evaluateScalar op144
    all_goals try rfl
  have p := one (off := 144) code (by decide +kernel) pc live (dec144 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op146 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+304) (s.regs.rdx), rip := s.rip+8#64}

theorem single146 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+146) (live : s.ms = none) :
    Path base s [⟨base+146,8,[(.write,s.regs.rsp+304,8)]⟩] (op146 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 304}) (.reg .rdx), 8⟩ s = op146 s := by
    evaluateScalar op146
    all_goals try rfl
  have p := one (off := 146) code (by decide +kernel) pc live (dec146 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op154 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single154 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+154) (live : s.ms = none) :
    Path base s [⟨base+154,4,[]⟩] (op154 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op154 s := by
    evaluateScalar op154
    all_goals try rfl
  have p := one (off := 154) code (by decide +kernel) pc live (dec154 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op158 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+312) (s.regs.rcx), rip := s.rip+8#64}

theorem single158 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+158) (live : s.ms = none) :
    Path base s [⟨base+158,8,[(.write,s.regs.rsp+312,8)]⟩] (op158 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 312}) (.reg .rcx), 8⟩ s = op158 s := by
    evaluateScalar op158
    all_goals try rfl
  have p := one (off := 158) code (by decide +kernel) pc live (dec158 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op195 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single195 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+195) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+195,2,[]⟩] (op195 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op195 s := by
    clear pc
    evaluateScalar op195
    all_goals try rfl
  have p := one (off := 195) code (by decide +kernel) pc live (dec195 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op205 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+144) 160, rip := s.rip+12#64}

theorem single205 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+205) (live : s.ms = none) :
    Path base s [⟨base+205,12,[(.write,s.regs.rsp+144,8)]⟩] (op205 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.imm 160), 12⟩ s = op205 s := by
    evaluateScalar op205
    all_goals try rfl
  have p := one (off := 205) code (by decide +kernel) pc live (dec205 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.FinishedMac.X86_64
