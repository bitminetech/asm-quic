import Proofs.QuicInitialKeysX86Restore
import Proofs.QuicInitialDeriveAllocation

namespace Quic.InitialKeys.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.InitialKeys.Registered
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
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rbx)}, rip := s.rip+3#64}

theorem single20 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,3,[(.read,s.regs.rbx,8)]⟩] (op20 s) := by
  have h : step ⟨.mov .q (.reg .r12) (.mem {base := some .rbx}), 3⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live (dec20 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 2}, rip := s.rip+5#64}

theorem single23 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+23) (live : s.ms = none) :
    Path base s [⟨base+23,5,[]⟩] (op23 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.imm 2), 5⟩ s = op23 s := by
    evaluateScalar op23
    all_goals try rfl
  have p := one (off := 23) code (by decide +kernel) pc live (dec23 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op28 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.r12 20 s.flags, rip := s.rip+4#64}

theorem single28 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+28) (live : s.ms = none) :
    Path base s [⟨base+28,4,[]⟩] (op28 s) := by
  have h : step ⟨.bin .cmp .q (.reg .r12) (.imm 20), 4⟩ s = op28 s := by
    evaluateScalar op28
    all_goals try rfl
  have p := one (off := 28) code (by decide +kernel) pc live (dec28 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op32 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+2#64+16) else {s with rip := s.rip+2#64}

theorem single32 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+32) (live : s.ms = none) :
    Path base s [⟨base+32,2,[]⟩] (op32 s) := by
  have h : step ⟨.jcc .a 16, 2⟩ s = op32 s := by
    evaluateScalar op32
    all_goals try rfl
  have p := one (off := 32) code (by decide +kernel) pc live (dec32 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op34 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp}, rip := s.rip+3#64}

theorem single34 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+34) (live : s.ms = none) :
    Path base s [⟨base+34,3,[]⟩] (op34 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ s = op34 s := by
    evaluateScalar op34
    all_goals try rfl
  have p := one (off := 34) code (by decide +kernel) pc live (dec34 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op37 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx}, rip := s.rip+3#64}

theorem single37 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+37) (live : s.ms = none) :
    Path base s [⟨base+37,3,[]⟩] (op37 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩ s = op37 s := by
    evaluateScalar op37
    all_goals try rfl
  have p := one (off := 37) code (by decide +kernel) pc live (dec37 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op45 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 0}, rip := s.rip+5#64}

theorem single45 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+45) (live : s.ms = none) :
    Path base s [⟨base+45,5,[]⟩] (op45 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.imm 0), 5⟩ s = op45 s := by
    evaluateScalar op45
    all_goals try rfl
  have p := one (off := 45) code (by decide +kernel) pc live (dec45 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.InitialKeys.X86_64
