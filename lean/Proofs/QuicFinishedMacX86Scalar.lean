import Proofs.QuicFinishedMacX86Frame
namespace Quic.FinishedMac.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.FinishedMac.Registered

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

def op10 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp-328}, flags := Flags.sub .q s.regs.rsp (328) s.flags, rip := s.rip+7#64}

theorem single10 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+10) (live : s.ms = none) :
    Path base s [⟨base+10,7,[]⟩] (op10 s) := by
  have h : step ⟨.bin .sub .q (.reg .rsp) (.imm 328), 7⟩ s = op10 s := by
    evaluateScalar op10
    all_goals try rfl
  have p := one (off := 10) code (by decide +kernel) pc live (dec10 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi}, rip := s.rip+3#64}

theorem single17 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,3,[]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live (dec17 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rsi}, rip := s.rip+3#64}

theorem single20 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,3,[]⟩] (op20 s) := by
  have h : step ⟨.mov .q (.reg .r13) (.reg .rsi), 3⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live (dec20 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 32}, rip := s.rip+5#64}

theorem single23 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+23) (live : s.ms = none) :
    Path base s [⟨base+23,5,[]⟩] (op23 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.imm 32), 5⟩ s = op23 s := by
    evaluateScalar op23
    all_goals try rfl
  have p := one (off := 23) code (by decide +kernel) pc live (dec23 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op28 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) (s.regs.rax), rip := s.rip+5#64}

theorem single28 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+28) (live : s.ms = none) :
    Path base s [⟨base+28,5,[(.write,s.regs.rsp+48,8)]⟩] (op28 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ s = op28 s := by
    evaluateScalar op28
    all_goals try rfl
  have p := one (off := 28) code (by decide +kernel) pc live (dec28 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op33 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) (56), rip := s.rip+9#64}

theorem single33 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+33) (live : s.ms = none) :
    Path base s [⟨base+33,9,[(.write,s.regs.rsp+32,8)]⟩] (op33 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 56), 9⟩ s = op33 s := by
    evaluateScalar op33
    all_goals try rfl
  have p := one (off := 33) code (by decide +kernel) pc live (dec33 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op42 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) (24), rip := s.rip+9#64}

theorem single42 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+42) (live : s.ms = none) :
    Path base s [⟨base+42,9,[(.write,s.regs.rsp+40,8)]⟩] (op42 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ s = op42 s := by
    evaluateScalar op42
    all_goals try rfl
  have p := one (off := 42) code (by decide +kernel) pc live (dec42 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op51 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+104) (s.regs.rax), rip := s.rip+5#64}

theorem single51 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+51) (live : s.ms = none) :
    Path base s [⟨base+51,5,[(.write,s.regs.rsp+104,8)]⟩] (op51 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rax), 5⟩ s = op51 s := by
    evaluateScalar op51
    all_goals try rfl
  have p := one (off := 51) code (by decide +kernel) pc live (dec51 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op56 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) (56), rip := s.rip+9#64}

theorem single56 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+56) (live : s.ms = none) :
    Path base s [⟨base+56,9,[(.write,s.regs.rsp+88,8)]⟩] (op56 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 56), 9⟩ s = op56 s := by
    evaluateScalar op56
    all_goals try rfl
  have p := one (off := 56) code (by decide +kernel) pc live (dec56 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op65 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) (24), rip := s.rip+9#64}

theorem single65 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+65) (live : s.ms = none) :
    Path base s [⟨base+65,9,[(.write,s.regs.rsp+96,8)]⟩] (op65 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 24), 9⟩ s = op65 s := by
    evaluateScalar op65
    all_goals try rfl
  have p := one (off := 65) code (by decide +kernel) pc live (dec65 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.FinishedMac.X86_64
