import Proofs.QuicMessageHashX86Prefix
import Proofs.QuicMessageHashX86Resume

namespace Quic.MessageHash.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {link : LinkProfile} {base : Val} {s t u : Cpu} {a : Val}

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

theorem dec22 : decode ((x86Image.drop 22).take (width 22)) = some ⟨.mov .b (.mem {base := some .rbp, disp := 728}) (.imm (-2)), 7⟩ := by
  rw [show ((x86Image.drop 22).take (width 22)) = [0xc6,0x85,0xd8,0x02,0x00,0x00,0xfe] by decide +kernel]
  rfl

def op22 (s : Cpu) : Cpu :=
  {s with mem := s.mem.write (s.regs.rbp+728) 254, rip := s.rip+7}

theorem single22 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+22) (live : s.ms = none) :
    Path base s [⟨base+22,7,[(.write,tls s+728,1)]⟩] (op22 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rbp, disp := 728}) (.imm (-2)), 7⟩ s = op22 s := by
    evaluateScalar op22
    all_goals try rfl
  have p := one (off := 22) code (by decide +kernel) pc live dec22 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec29 : decode ((x86Image.drop 29).take (width 29)) = some ⟨.mov .b (.mem {base := some .rbp, disp := 729}) (.imm 0), 7⟩ := by
  rw [show ((x86Image.drop 29).take (width 29)) = [0xc6,0x85,0xd9,0x02,0x00,0x00,0x00] by decide +kernel]
  rfl

def op29 (s : Cpu) : Cpu :=
  {s with mem := s.mem.write (s.regs.rbp+729) 0, rip := s.rip+7}

theorem single29 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+29) (live : s.ms = none) :
    Path base s [⟨base+29,7,[(.write,tls s+729,1)]⟩] (op29 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rbp, disp := 729}) (.imm 0), 7⟩ s = op29 s := by
    evaluateScalar op29
    all_goals try rfl
  have p := one (off := 29) code (by decide +kernel) pc live dec29 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec36 : decode ((x86Image.drop 36).take (width 36)) = some ⟨.mov .b (.mem {base := some .rbp, disp := 730}) (.imm 0), 7⟩ := by
  rw [show ((x86Image.drop 36).take (width 36)) = [0xc6,0x85,0xda,0x02,0x00,0x00,0x00] by decide +kernel]
  rfl

def op36 (s : Cpu) : Cpu :=
  {s with mem := s.mem.write (s.regs.rbp+730) 0, rip := s.rip+7}

theorem single36 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+36) (live : s.ms = none) :
    Path base s [⟨base+36,7,[(.write,tls s+730,1)]⟩] (op36 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rbp, disp := 730}) (.imm 0), 7⟩ s = op36 s := by
    evaluateScalar op36
    all_goals try rfl
  have p := one (off := 36) code (by decide +kernel) pc live dec36 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec43 : decode ((x86Image.drop 43).take (width 43)) = some ⟨.mov .b (.mem {base := some .rbp, disp := 731}) (.imm 32), 7⟩ := by
  rw [show ((x86Image.drop 43).take (width 43)) = [0xc6,0x85,0xdb,0x02,0x00,0x00,0x20] by decide +kernel]
  rfl

def op43 (s : Cpu) : Cpu :=
  {s with mem := s.mem.write (s.regs.rbp+731) 32, rip := s.rip+7}

theorem single43 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+43) (live : s.ms = none) :
    Path base s [⟨base+43,7,[(.write,tls s+731,1)]⟩] (op43 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rbp, disp := 731}) (.imm 32), 7⟩ s = op43 s := by
    evaluateScalar op43
    all_goals try rfl
  have p := one (off := 43) code (by decide +kernel) pc live dec43 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec50 : decode ((x86Image.drop 50).take (width 50)) = some ⟨.lea .q .rdi {base := some .rbp, disp := 732}, 7⟩ := by
  rw [show ((x86Image.drop 50).take (width 50)) = [0x48,0x8d,0xbd,0xdc,0x02,0x00,0x00] by decide +kernel]
  rfl

def op50 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbp+732}, rip := s.rip+7}

theorem single50 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+50) (live : s.ms = none) :
    Path base s [⟨base+50,7,[]⟩] (op50 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbp, disp := 732}, 7⟩ s = op50 s := by
    evaluateScalar op50
    all_goals try rfl
  have p := one (off := 50) code (by decide +kernel) pc live dec50 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec57 : decode ((x86Image.drop 57).take (width 57)) = some ⟨.lea .q .rsi {base := some .rbp, disp := 616}, 7⟩ := by
  rw [show ((x86Image.drop 57).take (width 57)) = [0x48,0x8d,0xb5,0x68,0x02,0x00,0x00] by decide +kernel]
  rfl

def op57 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp+616}, rip := s.rip+7}

theorem single57 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+57) (live : s.ms = none) :
    Path base s [⟨base+57,7,[]⟩] (op57 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rbp, disp := 616}, 7⟩ s = op57 s := by
    evaluateScalar op57
    all_goals try rfl
  have p := one (off := 57) code (by decide +kernel) pc live dec57 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec64 : decode ((x86Image.drop 64).take (width 64)) = some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ := by
  rw [show ((x86Image.drop 64).take (width 64)) = [0xba,0x20,0x00,0x00,0x00] by decide +kernel]
  rfl

def op64 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 32}, rip := s.rip+5}

theorem single64 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+64) (live : s.ms = none) :
    Path base s [⟨base+64,5,[]⟩] (op64 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ s = op64 s := by
    evaluateScalar op64
    all_goals try rfl
  have p := one (off := 64) code (by decide +kernel) pc live dec64 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec69 : decode ((x86Image.drop 69).take (width 69)) = some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 69).take (width 69)) = [0x48,0x89,0xf9] by decide +kernel]
  rfl

def op69 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3}

theorem single69 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+69) (live : s.ms = none) :
    Path base s [⟨base+69,3,[]⟩] (op69 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op69 s := by
    evaluateScalar op69
    all_goals try rfl
  have p := one (off := 69) code (by decide +kernel) pc live dec69 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec72 : decode ((x86Image.drop 72).take (width 72)) = some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show ((x86Image.drop 72).take (width 72)) = [0x48,0x09,0xf1] by decide +kernel]
  rfl

def op72 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3}

theorem single72 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+72) (live : s.ms = none) :
    Path base s [⟨base+72,3,[]⟩] (op72 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op72 s := by
    evaluateScalar op72
    all_goals try rfl
  have p := one (off := 72) code (by decide +kernel) pc live dec72 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec75 : decode ((x86Image.drop 75).take (width 75)) = some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show ((x86Image.drop 75).take (width 75)) = [0xf6,0xc1,0x07] by decide +kernel]
  rfl

def op75 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3}

theorem single75 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+75) (live : s.ms = none) :
    Path base s [⟨base+75,3,[]⟩] (op75 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op75 s := by
    evaluateScalar op75
    all_goals try rfl
  have p := one (off := 75) code (by decide +kernel) pc live dec75 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec78 : decode ((x86Image.drop 78).take (width 78)) = some ⟨.jcc .ne 36, 2⟩ := by
  rw [show ((x86Image.drop 78).take (width 78)) = [0x75,0x24] by decide +kernel]
  rfl

def op78 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2+36}

theorem single78 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+78) (live : s.ms = none)
    (taken : Cc.ne.eval s.flags = true) (valid : canonical (s.rip+2#64+36#64) = true) :
    Path base s [⟨base+78,2,[]⟩] (op78 s) := by
  have h : step ⟨.jcc .ne 36, 2⟩ s = op78 s := by
    clear pc
    evaluateScalar op78
    all_goals try rfl
  have p := one (off := 78) code (by decide +kernel) pc live dec78 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec116 : decode ((x86Image.drop 116).take (width 116)) = some ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ := by
  rw [show ((x86Image.drop 116).take (width 116)) = [0x48,0x89,0xd1] by decide +kernel]
  rfl

def op116 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3}

theorem single116 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+116) (live : s.ms = none) :
    Path base s [⟨base+116,3,[]⟩] (op116 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op116 s := by
    evaluateScalar op116
    all_goals try rfl
  have p := one (off := 116) code (by decide +kernel) pc live dec116 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec121 : decode ((x86Image.drop 121).take (width 121)) = some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 121).take (width 121)) = [0x48,0x89,0xf8] by decide +kernel]
  rfl

def op121 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3}

theorem single121 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+121) (live : s.ms = none) :
    Path base s [⟨base+121,3,[]⟩] (op121 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op121 s := by
    evaluateScalar op121
    all_goals try rfl
  have p := one (off := 121) code (by decide +kernel) pc live dec121 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec124 : decode ((x86Image.drop 124).take (width 124)) = some ⟨.mov .q (.mem {base := some .rbp, disp := 720}) (.imm 36), 11⟩ := by
  rw [show ((x86Image.drop 124).take (width 124)) = [0x48,0xc7,0x85,0xd0,0x02,0x00,0x00,0x24,0x00,0x00,0x00] by decide +kernel]
  rfl

def op124 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+720) 36, rip := s.rip+11}

theorem single124 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+124) (live : s.ms = none) :
    Path base s [⟨base+124,11,[(.write,tls s+720,8)]⟩] (op124 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rbp, disp := 720}) (.imm 36), 11⟩ s = op124 s := by
    evaluateScalar op124
    all_goals try rfl
  have p := one (off := 124) code (by decide +kernel) pc live dec124 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

theorem dec135 : decode ((x86Image.drop 135).take (width 135)) = some ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ := by
  rw [show ((x86Image.drop 135).take (width 135)) = [0x48,0x83,0xc4,0x38] by decide +kernel]
  rfl

def op135 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+56}, flags := Flags.add .q s.regs.rsp 56 s.flags, rip := s.rip+4}

theorem single135 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+135) (live : s.ms = none) :
    Path base s [⟨base+135,4,[]⟩] (op135 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ s = op135 s := by
    evaluateScalar op135
    all_goals try rfl
  have p := one (off := 135) code (by decide +kernel) pc live dec135 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,tls,Scale.toVal] using p

end Quic.MessageHash.X86_64
