import Proofs.QuicReseedX86Sites
namespace Quic.Reseed.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Reseed.Registered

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

def op17 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) 88, rip := s.rip+9}

theorem single17 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,9,[(.write,s.regs.rsp+32,8)]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 88), 9⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live (dec17 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op26 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) 24, rip := s.rip+9}

theorem single26 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+26) (live : s.ms = none) :
    Path base s [⟨base+26,9,[(.write,s.regs.rsp+40,8)]⟩] (op26 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ s = op26 s := by
    evaluateScalar op26
    all_goals try rfl
  have p := one (off := 26) code (by decide +kernel) pc live (dec26 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op35 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) 64, rip := s.rip+9}

theorem single35 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+35) (live : s.ms = none) :
    Path base s [⟨base+35,9,[(.write,s.regs.rsp+48,8)]⟩] (op35 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.imm 64), 9⟩ s = op35 s := by
    evaluateScalar op35
    all_goals try rfl
  have p := one (off := 35) code (by decide +kernel) pc live (dec35 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op44 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+224)}, rip := s.rip+7}

theorem single44 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+44) (live : s.ms = none) :
    Path base s [⟨base+44,7,[(.read,s.regs.r15+224,8)]⟩] (op44 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 224}), 7⟩ s = op44 s := by
    evaluateScalar op44
    all_goals try rfl
  have p := one (off := 44) code (by decide +kernel) pc live (dec44 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op51 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) s.regs.rax, rip := s.rip+5}

theorem single51 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+51) (live : s.ms = none) :
    Path base s [⟨base+51,5,[(.write,s.regs.rsp+56,8)]⟩] (op51 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩ s = op51 s := by
    evaluateScalar op51
    all_goals try rfl
  have p := one (off := 51) code (by decide +kernel) pc live (dec51 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op56 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+232)}, rip := s.rip+7}

theorem single56 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+56) (live : s.ms = none) :
    Path base s [⟨base+56,7,[(.read,s.regs.r15+232,8)]⟩] (op56 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 232}), 7⟩ s = op56 s := by
    evaluateScalar op56
    all_goals try rfl
  have p := one (off := 56) code (by decide +kernel) pc live (dec56 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op63 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) s.regs.rax, rip := s.rip+5}

theorem single63 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+63) (live : s.ms = none) :
    Path base s [⟨base+63,5,[(.write,s.regs.rsp+64,8)]⟩] (op63 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rax), 5⟩ s = op63 s := by
    evaluateScalar op63
    all_goals try rfl
  have p := one (off := 63) code (by decide +kernel) pc live (dec63 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op68 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+240)}, rip := s.rip+7}

theorem single68 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+68) (live : s.ms = none) :
    Path base s [⟨base+68,7,[(.read,s.regs.r15+240,8)]⟩] (op68 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 240}), 7⟩ s = op68 s := by
    evaluateScalar op68
    all_goals try rfl
  have p := one (off := 68) code (by decide +kernel) pc live (dec68 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op75 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) s.regs.rax, rip := s.rip+5}

theorem single75 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+75) (live : s.ms = none) :
    Path base s [⟨base+75,5,[(.write,s.regs.rsp+72,8)]⟩] (op75 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩ s = op75 s := by
    evaluateScalar op75
    all_goals try rfl
  have p := one (off := 75) code (by decide +kernel) pc live (dec75 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op80 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r15+248)}, rip := s.rip+7}

theorem single80 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+80) (live : s.ms = none) :
    Path base s [⟨base+80,7,[(.read,s.regs.r15+248,8)]⟩] (op80 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .r15, disp := 248}), 7⟩ s = op80 s := by
    evaluateScalar op80
    all_goals try rfl
  have p := one (off := 80) code (by decide +kernel) pc live (dec80 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op87 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) s.regs.rax, rip := s.rip+5}

theorem single87 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+87) (live : s.ms = none) :
    Path base s [⟨base+87,5,[(.write,s.regs.rsp+80,8)]⟩] (op87 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rax), 5⟩ s = op87 s := by
    evaluateScalar op87
    all_goals try rfl
  have p := one (off := 87) code (by decide +kernel) pc live (dec87 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op92 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rdi+0)}, rip := s.rip+3}

theorem single92 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+92) (live : s.ms = none) :
    Path base s [⟨base+92,3,[(.read,s.regs.rdi+0,8)]⟩] (op92 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0}), 3⟩ s = op92 s := by
    evaluateScalar op92
    all_goals try rfl
  have p := one (off := 92) code (by decide +kernel) pc live (dec92 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op95 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) s.regs.rax, rip := s.rip+5}

theorem single95 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+95) (live : s.ms = none) :
    Path base s [⟨base+95,5,[(.write,s.regs.rsp+88,8)]⟩] (op95 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.reg .rax), 5⟩ s = op95 s := by
    evaluateScalar op95
    all_goals try rfl
  have p := one (off := 95) code (by decide +kernel) pc live (dec95 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op100 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rdi+8)}, rip := s.rip+4}

theorem single100 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+100) (live : s.ms = none) :
    Path base s [⟨base+100,4,[(.read,s.regs.rdi+8,8)]⟩] (op100 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}), 4⟩ s = op100 s := by
    evaluateScalar op100
    all_goals try rfl
  have p := one (off := 100) code (by decide +kernel) pc live (dec100 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op104 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) s.regs.rax, rip := s.rip+5}

theorem single104 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+104) (live : s.ms = none) :
    Path base s [⟨base+104,5,[(.write,s.regs.rsp+96,8)]⟩] (op104 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.reg .rax), 5⟩ s = op104 s := by
    evaluateScalar op104
    all_goals try rfl
  have p := one (off := 104) code (by decide +kernel) pc live (dec104 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op109 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rdi+16)}, rip := s.rip+4}

theorem single109 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+109) (live : s.ms = none) :
    Path base s [⟨base+109,4,[(.read,s.regs.rdi+16,8)]⟩] (op109 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 16}), 4⟩ s = op109 s := by
    evaluateScalar op109
    all_goals try rfl
  have p := one (off := 109) code (by decide +kernel) pc live (dec109 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op113 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+104) s.regs.rax, rip := s.rip+5}

theorem single113 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+113) (live : s.ms = none) :
    Path base s [⟨base+113,5,[(.write,s.regs.rsp+104,8)]⟩] (op113 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rax), 5⟩ s = op113 s := by
    evaluateScalar op113
    all_goals try rfl
  have p := one (off := 113) code (by decide +kernel) pc live (dec113 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op118 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rdi+24)}, rip := s.rip+4}

theorem single118 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+118) (live : s.ms = none) :
    Path base s [⟨base+118,4,[(.read,s.regs.rdi+24,8)]⟩] (op118 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}), 4⟩ s = op118 s := by
    evaluateScalar op118
    all_goals try rfl
  have p := one (off := 118) code (by decide +kernel) pc live (dec118 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op122 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+112) s.regs.rax, rip := s.rip+5}

theorem single122 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+122) (live : s.ms = none) :
    Path base s [⟨base+122,5,[(.write,s.regs.rsp+112,8)]⟩] (op122 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 112}) (.reg .rax), 5⟩ s = op122 s := by
    evaluateScalar op122
    all_goals try rfl
  have p := one (off := 122) code (by decide +kernel) pc live (dec122 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op127 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32}, rip := s.rip+5}

theorem single127 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+127) (live : s.ms = none) :
    Path base s [⟨base+127,5,[]⟩] (op127 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = op127 s := by
    evaluateScalar op127
    all_goals try rfl
  have p := one (off := 127) code (by decide +kernel) pc live (dec127 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op132 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r15+224}, rip := s.rip+7}

theorem single132 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+132) (live : s.ms = none) :
    Path base s [⟨base+132,7,[]⟩] (op132 s) := by
  have h : step ⟨.lea .q .rsi {base := some .r15, disp := 224}, 7⟩ s = op132 s := by
    evaluateScalar op132
    all_goals try rfl
  have p := one (off := 132) code (by decide +kernel) pc live (dec132 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op144 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+136}, flags := Flags.add .q s.regs.rsp 136 s.flags, rip := s.rip+7}

theorem single144 (code : readsImage s.mem.read base (text win))
    (pc : s.rip = base+144) (live : s.ms = none) :
    Path base s [⟨base+144,7,[]⟩] (op144 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩ s = op144 s := by
    evaluateScalar op144
    all_goals try rfl
  have p := one (off := 144) code (by decide +kernel) pc live (dec144 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.Reseed.X86_64
