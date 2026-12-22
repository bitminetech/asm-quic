import Proofs.QuicHkdfExtractX86Restore
namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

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

def op142Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+83#64}

theorem single142Yes (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+142) (live : s.ms = none)
    (taken : Cc.e.eval s.flags = true) (valid : canonical (s.rip+2#64+83#64) = true) :
    Path base s [⟨base+142,2,[]⟩] (op142Yes s) := by
  have h : step ⟨.jcc .e 83, 2⟩ s = op142Yes s := by
    clear pc
    evaluateScalar op142Yes
    all_goals try rfl
  have p := one (off := 142) code (by decide +kernel) pc live (dec142 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op142No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single142No (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+142) (live : s.ms = none)
    (taken : Cc.e.eval s.flags = false) :
    Path base s [⟨base+142,2,[]⟩] (op142No s) := by
  have h : step ⟨.jcc .e 83, 2⟩ s = op142No s := by
    evaluateScalar op142No
    all_goals try rfl
  have p := one (off := 142) code (by decide +kernel) pc live (dec142 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op166Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+51#64}

theorem single166Yes (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+166) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = true) (valid : canonical (s.rip+2#64+51#64) = true) :
    Path base s [⟨base+166,2,[]⟩] (op166Yes s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op166Yes s := by
    clear pc
    evaluateScalar op166Yes
    all_goals try rfl
  have p := one (off := 166) code (by decide +kernel) pc live (dec166 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op166No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single166No (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+166) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+166,2,[]⟩] (op166No s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op166No s := by
    evaluateScalar op166No
    all_goals try rfl
  have p := one (off := 166) code (by decide +kernel) pc live (dec166 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op217 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single217 (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+217) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+217,2,[]⟩] (op217 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op217 s := by
    clear pc
    evaluateScalar op217
    all_goals try rfl
  have p := one (off := 217) code (by decide +kernel) pc live (dec217 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op230Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+83#64}

theorem single230Yes (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+230) (live : s.ms = none)
    (taken : Cc.e.eval s.flags = true) (valid : canonical (s.rip+2#64+83#64) = true) :
    Path base s [⟨base+230,2,[]⟩] (op230Yes s) := by
  have h : step ⟨.jcc .e 83, 2⟩ s = op230Yes s := by
    clear pc
    evaluateScalar op230Yes
    all_goals try rfl
  have p := one (off := 230) code (by decide +kernel) pc live (dec230 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op230No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single230No (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+230) (live : s.ms = none)
    (taken : Cc.e.eval s.flags = false) :
    Path base s [⟨base+230,2,[]⟩] (op230No s) := by
  have h : step ⟨.jcc .e 83, 2⟩ s = op230No s := by
    evaluateScalar op230No
    all_goals try rfl
  have p := one (off := 230) code (by decide +kernel) pc live (dec230 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op254Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+51#64}

theorem single254Yes (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+254) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = true) (valid : canonical (s.rip+2#64+51#64) = true) :
    Path base s [⟨base+254,2,[]⟩] (op254Yes s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op254Yes s := by
    clear pc
    evaluateScalar op254Yes
    all_goals try rfl
  have p := one (off := 254) code (by decide +kernel) pc live (dec254 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op254No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single254No (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+254) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+254,2,[]⟩] (op254No s) := by
  have h : step ⟨.jcc .ne 51, 2⟩ s = op254No s := by
    evaluateScalar op254No
    all_goals try rfl
  have p := one (off := 254) code (by decide +kernel) pc live (dec254 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op305 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single305 (code : readsImage s.mem.read base (x86Image (win os)))
    (pc : s.rip = base+305) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+305,2,[]⟩] (op305 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op305 s := by
    clear pc
    evaluateScalar op305
    all_goals try rfl
  have p := one (off := 305) code (by decide +kernel) pc live (dec305 (win os)) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.HkdfExtract.X86_64
