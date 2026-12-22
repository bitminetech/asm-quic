import Proofs.QuicExpandLabelX86Restore
namespace Quic.ExpandLabel.X86_64
open Quic.HkdfExtract
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def op172Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+51#64}

theorem single172Yes (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+172) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = true) (valid : canonical (s.rip+2#64+51#64) = true) :
    Path base s [⟨base+172,2,[]⟩] (op172Yes s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op172Yes s := by
    clear pc
    evaluateScalar op172Yes
    all_goals try rfl
  have p := one (off := 172) code (by decide +kernel) pc live (dec172 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op172No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single172No (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+172) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+172,2,[]⟩] (op172No s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op172No s := by
    evaluateScalar op172No
    all_goals try rfl
  have p := one (off := 172) code (by decide +kernel) pc live (dec172 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op223 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single223 (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+223) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+223,2,[]⟩] (op223 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op223 s := by
    clear pc
    evaluateScalar op223
    all_goals try rfl
  have p := one (off := 223) code (by decide +kernel) pc live (dec223 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p


def op259Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+51#64}

theorem single259Yes (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+259) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = true) (valid : canonical (s.rip+2#64+51#64) = true) :
    Path base s [⟨base+259,2,[]⟩] (op259Yes s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op259Yes s := by
    clear pc
    evaluateScalar op259Yes
    all_goals try rfl
  have p := one (off := 259) code (by decide +kernel) pc live (dec259 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op259No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single259No (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+259) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+259,2,[]⟩] (op259No s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op259No s := by
    evaluateScalar op259No
    all_goals try rfl
  have p := one (off := 259) code (by decide +kernel) pc live (dec259 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op310 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single310 (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+310) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+310,2,[]⟩] (op310 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op310 s := by
    clear pc
    evaluateScalar op310
    all_goals try rfl
  have p := one (off := 310) code (by decide +kernel) pc live (dec310 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p


def op451Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+51#64}

theorem single451Yes (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+451) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = true) (valid : canonical (s.rip+2#64+51#64) = true) :
    Path base s [⟨base+451,2,[]⟩] (op451Yes s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op451Yes s := by
    clear pc
    evaluateScalar op451Yes
    all_goals try rfl
  have p := one (off := 451) code (by decide +kernel) pc live (dec451 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op451No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single451No (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+451) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+451,2,[]⟩] (op451No s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op451No s := by
    evaluateScalar op451No
    all_goals try rfl
  have p := one (off := 451) code (by decide +kernel) pc live (dec451 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op502 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single502 (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+502) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+502,2,[]⟩] (op502 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op502 s := by
    clear pc
    evaluateScalar op502
    all_goals try rfl
  have p := one (off := 502) code (by decide +kernel) pc live (dec502 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.ExpandLabel.X86_64
