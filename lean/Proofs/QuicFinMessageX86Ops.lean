import Proofs.QuicFinMessageX86Prefix

namespace Quic.FinMessage.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinMessage.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {w : Bool} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def op14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi}, rip := s.rip+3}

theorem single14 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+14) (live : s.ms = none) :
    Path base s [⟨base+14,3,[]⟩] (op14 s) := by
  have h : step ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ s = op14 s := by
    evaluateScalar op14
    all_goals try rfl
  have p := one (off := 14) code (by decide +kernel) pc live dec14 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op17 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.r12) 20, rip := s.rip+5}

theorem single17 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,5,[(.write,s.regs.r12,1)]⟩] (op17 s) := by
  have h : step ⟨.mov .b (.mem {base := some .r12}) (.imm 20), 5⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live dec17 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op22 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.r12+1) 0, rip := s.rip+6}

theorem single22 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+22) (live : s.ms = none) :
    Path base s [⟨base+22,6,[(.write,s.regs.r12+1,1)]⟩] (op22 s) := by
  have h : step ⟨.mov .b (.mem {base := some .r12, disp := 1}) (.imm 0), 6⟩ s = op22 s := by
    evaluateScalar op22
    all_goals try rfl
  have p := one (off := 22) code (by decide +kernel) pc live dec22 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op28 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.r12+2) 0, rip := s.rip+6}

theorem single28 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+28) (live : s.ms = none) :
    Path base s [⟨base+28,6,[(.write,s.regs.r12+2,1)]⟩] (op28 s) := by
  have h : step ⟨.mov .b (.mem {base := some .r12, disp := 2}) (.imm 0), 6⟩ s = op28 s := by
    evaluateScalar op28
    all_goals try rfl
  have p := one (off := 28) code (by decide +kernel) pc live dec28 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op34 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.r12+3) 32, rip := s.rip+6}

theorem single34 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+34) (live : s.ms = none) :
    Path base s [⟨base+34,6,[(.write,s.regs.r12+3,1)]⟩] (op34 s) := by
  have h : step ⟨.mov .b (.mem {base := some .r12, disp := 3}) (.imm 32), 6⟩ s = op34 s := by
    evaluateScalar op34
    all_goals try rfl
  have p := one (off := 34) code (by decide +kernel) pc live dec34 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op40 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsi}, rip := s.rip+3}

theorem single40 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+40) (live : s.ms = none) :
    Path base s [⟨base+40,3,[]⟩] (op40 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .rsi), 3⟩ s = op40 s := by
    evaluateScalar op40
    all_goals try rfl
  have p := one (off := 40) code (by decide +kernel) pc live dec40 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op43 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12+4}, rip := s.rip+5}

theorem single43 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+43) (live : s.ms = none) :
    Path base s [⟨base+43,5,[]⟩] (op43 s) := by
  have h : step ⟨.lea .q .rsi {base := some .r12, disp := 4}, 5⟩ s = op43 s := by
    evaluateScalar op43
    all_goals try rfl
  have p := one (off := 43) code (by decide +kernel) pc live dec43 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op53 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r12+36}, rip := s.rip+5}

theorem single53 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+53) (live : s.ms = none) :
    Path base s [⟨base+53,5,[]⟩] (op53 s) := by
  have h : step ⟨.lea .q .rax {base := some .r12, disp := 36}, 5⟩ s = op53 s := by
    evaluateScalar op53
    all_goals try rfl
  have p := one (off := 53) code (by decide +kernel) pc live dec53 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

end Quic.FinMessage.X86_64
