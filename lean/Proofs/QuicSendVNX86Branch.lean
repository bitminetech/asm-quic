import Proofs.QuicSendVNX86Return
namespace Quic.SendVN.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.SendVN.Registered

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

def op77Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+6#64+278#64}

theorem single77Yes (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+77) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = true) (valid : canonical (s.rip+6#64+278#64) = true) :
    Path base s [⟨base+77,6,[]⟩] (op77Yes s) := by
  have h : step ⟨.jcc .ne 278, 6⟩ s = op77Yes s := by
    clear pc
    evaluateScalar op77Yes
    all_goals try rfl
  have p := one (off := 77) code (by decide +kernel) pc live (dec77) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op77No (s : Cpu) : Cpu :=
  {s with rip := s.rip+6#64}

theorem single77No (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+77) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+77,6,[]⟩] (op77No s) := by
  have h : step ⟨.jcc .ne 278, 6⟩ s = op77No s := by
    evaluateScalar op77No
    all_goals try rfl
  have p := one (off := 77) code (by decide +kernel) pc live (dec77) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op128Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+36#64}

theorem single128Yes (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+128) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = true) (valid : canonical (s.rip+2#64+36#64) = true) :
    Path base s [⟨base+128,2,[]⟩] (op128Yes s) := by
  have h : step ⟨.jcc .ne 36, 2⟩ s = op128Yes s := by
    clear pc
    evaluateScalar op128Yes
    all_goals try rfl
  have p := one (off := 128) code (by decide +kernel) pc live (dec128) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op128No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single128No (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+128) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+128,2,[]⟩] (op128No s) := by
  have h : step ⟨.jcc .ne 36, 2⟩ s = op128No s := by
    evaluateScalar op128No
    all_goals try rfl
  have p := one (off := 128) code (by decide +kernel) pc live (dec128) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op240Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+36#64}

theorem single240Yes (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+240) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = true) (valid : canonical (s.rip+2#64+36#64) = true) :
    Path base s [⟨base+240,2,[]⟩] (op240Yes s) := by
  have h : step ⟨.jcc .ne 36, 2⟩ s = op240Yes s := by
    clear pc
    evaluateScalar op240Yes
    all_goals try rfl
  have p := one (off := 240) code (by decide +kernel) pc live (dec240) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op240No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single240No (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+240) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+240,2,[]⟩] (op240No s) := by
  have h : step ⟨.jcc .ne 36, 2⟩ s = op240No s := by
    evaluateScalar op240No
    all_goals try rfl
  have p := one (off := 240) code (by decide +kernel) pc live (dec240) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op309Yes (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+36#64}

theorem single309Yes (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+309) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = true) (valid : canonical (s.rip+2#64+36#64) = true) :
    Path base s [⟨base+309,2,[]⟩] (op309Yes s) := by
  have h : step ⟨.jcc .ne 36, 2⟩ s = op309Yes s := by
    clear pc
    evaluateScalar op309Yes
    all_goals try rfl
  have p := one (off := 309) code (by decide +kernel) pc live (dec309) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op309No (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64}

theorem single309No (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+309) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = false) :
    Path base s [⟨base+309,2,[]⟩] (op309No s) := by
  have h : step ⟨.jcc .ne 36, 2⟩ s = op309No s := by
    evaluateScalar op309No
    all_goals try rfl
  have p := one (off := 309) code (by decide +kernel) pc live (dec309) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op164 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single164 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+164) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+164,2,[]⟩] (op164 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op164 s := by
    clear pc
    evaluateScalar op164
    all_goals try rfl
  have p := one (off := 164) code (by decide +kernel) pc live (dec164) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op276 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single276 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+276) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+276,2,[]⟩] (op276 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op276 s := by
    clear pc
    evaluateScalar op276
    all_goals try rfl
  have p := one (off := 276) code (by decide +kernel) pc live (dec276) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op345 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single345 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+345) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+345,2,[]⟩] (op345 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op345 s := by
    clear pc
    evaluateScalar op345
    all_goals try rfl
  have p := one (off := 345) code (by decide +kernel) pc live (dec345) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.SendVN.X86_64
