import Proofs.QuicFinishedMacX86Init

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

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def op74 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12}, rip := s.rip+3}

theorem single74 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+74) (live : s.ms = none) :
    Path base s [⟨base+74,3,[]⟩] (op74 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ s = op74 s := by
    evaluateScalar op74
    all_goals try rfl
  have p := one (off := 74) code (by decide +kernel) pc live (dec74 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op77 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+18723}, rip := s.rip+7}

theorem single77 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+77) (live : s.ms = none) :
    Path base s [⟨base+77,7,[]⟩] (op77 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 18723}, 7⟩ s = op77 s := by
    evaluateScalar op77
    all_goals try rfl
  have p := one (off := 77) code (by decide +kernel) pc live (dec77 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op84 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 8}, rip := s.rip+5}

theorem single84 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+84) (live : s.ms = none) :
    Path base s [⟨base+84,5,[]⟩] (op84 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩ s = op84 s := by
    evaluateScalar op84
    all_goals try rfl
  have p := one (off := 84) code (by decide +kernel) pc live (dec84 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op89 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with rcx := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+2}

theorem single89 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+89) (live : s.ms = none) :
    Path base s [⟨base+89,2,[]⟩] (op89 s) := by
  have h : step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op89 s := by
    evaluateScalar op89
    all_goals try rfl
  have p := one (off := 89) code (by decide +kernel) pc live (dec89 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op91 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with r8 := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+3}

theorem single91 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+91) (live : s.ms = none) :
    Path base s [⟨base+91,3,[]⟩] (op91 s) := by
  have h : step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = op91 s := by
    evaluateScalar op91
    all_goals try rfl
  have p := one (off := 91) code (by decide +kernel) pc live (dec91 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op94 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := 32}, rip := s.rip+6}

theorem single94 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+94) (live : s.ms = none) :
    Path base s [⟨base+94,6,[]⟩] (op94 s) := by
  have h : step ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ s = op94 s := by
    evaluateScalar op94
    all_goals try rfl
  have p := one (off := 94) code (by decide +kernel) pc live (dec94 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op100 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.rsp+56}, rip := s.rip+5}

theorem single100 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+100) (live : s.ms = none) :
    Path base s [⟨base+100,5,[]⟩] (op100 s) := by
  have h : step ⟨.lea .q .r10 {base := some .rsp, disp := 56}, 5⟩ s = op100 s := by
    evaluateScalar op100
    all_goals try rfl
  have p := one (off := 100) code (by decide +kernel) pc live (dec100 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op110 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp}, rip := s.rip+3}

theorem single110 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+110) (live : s.ms = none) :
    Path base s [⟨base+110,3,[]⟩] (op110 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩ s = op110 s := by
    evaluateScalar op110
    all_goals try rfl
  have p := one (off := 110) code (by decide +kernel) pc live (dec110 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op118 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+112}, rip := s.rip+5}

theorem single118 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+118) (live : s.ms = none) :
    Path base s [⟨base+118,5,[]⟩] (op118 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 112}, 5⟩ s = op118 s := by
    evaluateScalar op118
    all_goals try rfl
  have p := one (off := 118) code (by decide +kernel) pc live (dec118 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op123 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp+616}, rip := s.rip+7}

theorem single123 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+123) (live : s.ms = none) :
    Path base s [⟨base+123,7,[]⟩] (op123 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbp, disp := 616}, 7⟩ s = op123 s := by
    evaluateScalar op123
    all_goals try rfl
  have p := one (off := 123) code (by decide +kernel) pc live (dec123 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op130 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 32}, rip := s.rip+5}

theorem single130 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+130) (live : s.ms = none) :
    Path base s [⟨base+130,5,[]⟩] (op130 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ s = op130 s := by
    evaluateScalar op130
    all_goals try rfl
  have p := one (off := 130) code (by decide +kernel) pc live (dec130 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op135 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3}

theorem single135 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+135) (live : s.ms = none) :
    Path base s [⟨base+135,3,[]⟩] (op135 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op135 s := by
    evaluateScalar op135
    all_goals try rfl
  have p := one (off := 135) code (by decide +kernel) pc live (dec135 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op166 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+304}, rip := s.rip+8}

theorem single166 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+166) (live : s.ms = none) :
    Path base s [⟨base+166,8,[]⟩] (op166 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 304}, 8⟩ s = op166 s := by
    evaluateScalar op166
    all_goals try rfl
  have p := one (off := 166) code (by decide +kernel) pc live (dec166 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op179 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+304)}, rip := s.rip+8}

theorem single179 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+179) (live : s.ms = none) :
    Path base s [⟨base+179,8,[(.read,s.regs.rsp+304,8)]⟩] (op179 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 304}), 8⟩ s = op179 s := by
    evaluateScalar op179
    all_goals try rfl
  have p := one (off := 179) code (by decide +kernel) pc live (dec179 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op187 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+312)}, rip := s.rip+8}

theorem single187 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+187) (live : s.ms = none) :
    Path base s [⟨base+187,8,[(.read,s.regs.rsp+312,8)]⟩] (op187 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 312}), 8⟩ s = op187 s := by
    evaluateScalar op187
    all_goals try rfl
  have p := one (off := 187) code (by decide +kernel) pc live (dec187 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op217 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32}, rip := s.rip+5}

theorem single217 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+217) (live : s.ms = none) :
    Path base s [⟨base+217,5,[]⟩] (op217 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = op217 s := by
    evaluateScalar op217
    all_goals try rfl
  have p := one (off := 217) code (by decide +kernel) pc live (dec217 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op222 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+88}, rip := s.rip+5}

theorem single222 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+222) (live : s.ms = none) :
    Path base s [⟨base+222,5,[]⟩] (op222 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩ s = op222 s := by
    evaluateScalar op222
    all_goals try rfl
  have p := one (off := 222) code (by decide +kernel) pc live (dec222 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op227 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+144}, rip := s.rip+8}

theorem single227 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+227) (live : s.ms = none) :
    Path base s [⟨base+227,8,[]⟩] (op227 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 144}, 8⟩ s = op227 s := by
    evaluateScalar op227
    all_goals try rfl
  have p := one (off := 227) code (by decide +kernel) pc live (dec227 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op235 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r13}, rip := s.rip+3}

theorem single235 (code : readsImage s.mem.read base (x86Image w))
    (pc : s.rip = base+235) (live : s.ms = none) :
    Path base s [⟨base+235,3,[]⟩] (op235 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .r13), 3⟩ s = op235 s := by
    evaluateScalar op235
    all_goals try rfl
  have p := one (off := 235) code (by decide +kernel) pc live (dec235 w) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.FinishedMac.X86_64
