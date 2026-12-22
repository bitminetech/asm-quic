import Proofs.QuicExpandLabelX86Frame
namespace Quic.ExpandLabel.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.ExpandLabel.Registered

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
  {s with regs := {s.regs with rsp := s.regs.rsp-(520)}, flags := Flags.sub .q s.regs.rsp (520) s.flags, rip := s.rip+7#64}

theorem single10 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+10) (live : s.ms = none) :
    Path base s [⟨base+10,7,[]⟩] (op10 s) := by
  have h : step ⟨.bin .sub .q (.reg .rsp) (.imm 520), 7⟩ s = op10 s := by
    evaluateScalar op10
    all_goals try rfl
  have p := one (off := 10) code (by decide +kernel) pc live (dec10 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.regs.rdi}, rip := s.rip+3#64}

theorem single17 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,3,[]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live (dec17 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbp := s.regs.rsi}, rip := s.rip+3#64}

theorem single20 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,3,[]⟩] (op20 s) := by
  have h : step ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live (dec20 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op23 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdx}, rip := s.rip+3#64}

theorem single23 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+23) (live : s.ms = none) :
    Path base s [⟨base+23,3,[]⟩] (op23 s) := by
  have h : step ⟨.mov .q (.reg .r12) (.reg .rdx), 3⟩ s = op23 s := by
    evaluateScalar op23
    all_goals try rfl
  have p := one (off := 23) code (by decide +kernel) pc live (dec23 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op26 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.rcx}, rip := s.rip+3#64}

theorem single26 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+26) (live : s.ms = none) :
    Path base s [⟨base+26,3,[]⟩] (op26 s) := by
  have h : step ⟨.mov .q (.reg .r13) (.reg .rcx), 3⟩ s = op26 s := by
    evaluateScalar op26
    all_goals try rfl
  have p := one (off := 26) code (by decide +kernel) pc live (dec26 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op29 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp) (s.regs.r8), rip := s.rip+4#64}

theorem single29 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+29) (live : s.ms = none) :
    Path base s [⟨base+29,4,[(.write,s.regs.rsp,8)]⟩] (op29 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp}) (.reg .r8), 4⟩ s = op29 s := by
    evaluateScalar op29
    all_goals try rfl
  have p := one (off := 29) code (by decide +kernel) pc live (dec29 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op33 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+8) (s.regs.r9), rip := s.rip+5#64}

theorem single33 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+33) (live : s.ms = none) :
    Path base s [⟨base+33,5,[(.write,s.regs.rsp+8,8)]⟩] (op33 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 8}) (.reg .r9), 5⟩ s = op33 s := by
    evaluateScalar op33
    all_goals try rfl
  have p := one (off := 33) code (by decide +kernel) pc live (dec33 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op38 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+16) (s.regs.r10), rip := s.rip+5#64}

theorem single38 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+38) (live : s.ms = none) :
    Path base s [⟨base+38,5,[(.write,s.regs.rsp+16,8)]⟩] (op38 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 16}) (.reg .r10), 5⟩ s = op38 s := by
    evaluateScalar op38
    all_goals try rfl
  have p := one (off := 38) code (by decide +kernel) pc live (dec38 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op43 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 32}, rip := s.rip+5#64}

theorem single43 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+43) (live : s.ms = none) :
    Path base s [⟨base+43,5,[]⟩] (op43 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.imm 32), 5⟩ s = op43 s := by
    evaluateScalar op43
    all_goals try rfl
  have p := one (off := 43) code (by decide +kernel) pc live (dec43 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op48 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) (s.regs.rax), rip := s.rip+5#64}

theorem single48 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+48) (live : s.ms = none) :
    Path base s [⟨base+48,5,[(.write,s.regs.rsp+48,8)]⟩] (op48 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ s = op48 s := by
    evaluateScalar op48
    all_goals try rfl
  have p := one (off := 48) code (by decide +kernel) pc live (dec48 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op53 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) (56), rip := s.rip+9#64}

theorem single53 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+53) (live : s.ms = none) :
    Path base s [⟨base+53,9,[(.write,s.regs.rsp+32,8)]⟩] (op53 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 56), 9⟩ s = op53 s := by
    evaluateScalar op53
    all_goals try rfl
  have p := one (off := 53) code (by decide +kernel) pc live (dec53 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op62 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) (24), rip := s.rip+9#64}

theorem single62 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+62) (live : s.ms = none) :
    Path base s [⟨base+62,9,[(.write,s.regs.rsp+40,8)]⟩] (op62 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ s = op62 s := by
    evaluateScalar op62
    all_goals try rfl
  have p := one (off := 62) code (by decide +kernel) pc live (dec62 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op71 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx)}, rip := s.rip+3#64}

theorem single71 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+71) (live : s.ms = none) :
    Path base s [⟨base+71,3,[(.read,s.regs.rbx,8)]⟩] (op71 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx}), 3⟩ s = op71 s := by
    evaluateScalar op71
    all_goals try rfl
  have p := one (off := 71) code (by decide +kernel) pc live (dec71 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op74 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbx+8)}, rip := s.rip+4#64}

theorem single74 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+74) (live : s.ms = none) :
    Path base s [⟨base+74,4,[(.read,s.regs.rbx+8,8)]⟩] (op74 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 8}), 4⟩ s = op74 s := by
    evaluateScalar op74
    all_goals try rfl
  have p := one (off := 74) code (by decide +kernel) pc live (dec74 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op78 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+56) (s.regs.rax), rip := s.rip+5#64}

theorem single78 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+78) (live : s.ms = none) :
    Path base s [⟨base+78,5,[(.write,s.regs.rsp+56,8)]⟩] (op78 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.reg .rax), 5⟩ s = op78 s := by
    evaluateScalar op78
    all_goals try rfl
  have p := one (off := 78) code (by decide +kernel) pc live (dec78 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op83 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) (s.regs.rcx), rip := s.rip+5#64}

theorem single83 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+83) (live : s.ms = none) :
    Path base s [⟨base+83,5,[(.write,s.regs.rsp+64,8)]⟩] (op83 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rcx), 5⟩ s = op83 s := by
    evaluateScalar op83
    all_goals try rfl
  have p := one (off := 83) code (by decide +kernel) pc live (dec83 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op88 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+16)}, rip := s.rip+4#64}

theorem single88 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+88) (live : s.ms = none) :
    Path base s [⟨base+88,4,[(.read,s.regs.rbx+16,8)]⟩] (op88 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rbx, disp := 16}), 4⟩ s = op88 s := by
    evaluateScalar op88
    all_goals try rfl
  have p := one (off := 88) code (by decide +kernel) pc live (dec88 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op92 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbx+24)}, rip := s.rip+4#64}

theorem single92 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+92) (live : s.ms = none) :
    Path base s [⟨base+92,4,[(.read,s.regs.rbx+24,8)]⟩] (op92 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rbx, disp := 24}), 4⟩ s = op92 s := by
    evaluateScalar op92
    all_goals try rfl
  have p := one (off := 92) code (by decide +kernel) pc live (dec92 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op96 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) (s.regs.rax), rip := s.rip+5#64}

theorem single96 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+96) (live : s.ms = none) :
    Path base s [⟨base+96,5,[(.write,s.regs.rsp+72,8)]⟩] (op96 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rax), 5⟩ s = op96 s := by
    evaluateScalar op96
    all_goals try rfl
  have p := one (off := 96) code (by decide +kernel) pc live (dec96 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op101 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+80) (s.regs.rcx), rip := s.rip+5#64}

theorem single101 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+101) (live : s.ms = none) :
    Path base s [⟨base+101,5,[(.write,s.regs.rsp+80,8)]⟩] (op101 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 80}) (.reg .rcx), 5⟩ s = op101 s := by
    evaluateScalar op101
    all_goals try rfl
  have p := one (off := 101) code (by decide +kernel) pc live (dec101 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op106 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rsp+112}, rip := s.rip+5#64}

theorem single106 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+106) (live : s.ms = none) :
    Path base s [⟨base+106,5,[]⟩] (op106 s) := by
  have h : step ⟨.lea .q .rax {base := some .rsp, disp := 112}, 5⟩ s = op106 s := by
    evaluateScalar op106
    all_goals try rfl
  have p := one (off := 106) code (by decide +kernel) pc live (dec106 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op111 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+24) (s.regs.rax), rip := s.rip+5#64}

theorem single111 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+111) (live : s.ms = none) :
    Path base s [⟨base+111,5,[(.write,s.regs.rsp+24,8)]⟩] (op111 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 24}) (.reg .rax), 5⟩ s = op111 s := by
    evaluateScalar op111
    all_goals try rfl
  have p := one (off := 111) code (by decide +kernel) pc live (dec111 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op116 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5#64}

theorem single116 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+116) (live : s.ms = none) :
    Path base s [⟨base+116,5,[(.read,s.regs.rsp+8,8)]⟩] (op116 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op116 s := by
    evaluateScalar op116
    all_goals try rfl
  have p := one (off := 116) code (by decide +kernel) pc live (dec116 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op121 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rcx &&& 4294967295#64}, rip := s.rip+2#64}

theorem single121 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+121) (live : s.ms = none) :
    Path base s [⟨base+121,2,[]⟩] (op121 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.reg .rcx), 2⟩ s = op121 s := by
    evaluateScalar op121
    all_goals try rfl
  have p := one (off := 121) code (by decide +kernel) pc live (dec121 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op123 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rdx := ((s.regs.rdx &&& 4294967295#64) >>> (8 : Nat)) &&& 4294967295#64}, flags := Flags.shiftFlags .shr .d (s.regs.rdx &&& 4294967295#64) ((s.regs.rdx &&& 4294967295#64) >>> (8 : Nat)) 8 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single123 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+123) (live : s.ms = none) :
    Path base s [⟨base+123,3,[]⟩] (op123 s) := by
  have h : step ⟨.shift .shr .d (.reg .rdx) (.imm8 8), 3⟩ s = op123 s := by
    evaluateScalar op123
    all_goals try rfl
  have p := one (off := 123) code (by decide +kernel) pc live (dec123 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op126 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax) (s.regs.rdx &&& 255#64), rip := s.rip+2#64}

theorem single126 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+126) (live : s.ms = none) :
    Path base s [⟨base+126,2,[(.write,s.regs.rax,1)]⟩] (op126 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rax}) (.reg .rdx), 2⟩ s = op126 s := by
    evaluateScalar op126
    all_goals try rfl
  have p := one (off := 126) code (by decide +kernel) pc live (dec126 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op128 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax+1) (s.regs.rcx &&& 255#64), rip := s.rip+3#64}

theorem single128 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+128) (live : s.ms = none) :
    Path base s [⟨base+128,3,[(.write,s.regs.rax+1,1)]⟩] (op128 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rax, disp := 1}) (.reg .rcx), 3⟩ s = op128 s := by
    evaluateScalar op128
    all_goals try rfl
  have p := one (off := 128) code (by decide +kernel) pc live (dec128 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op131 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := (s.regs.r12+6) &&& 4294967295#64}, rip := s.rip+5#64}

theorem single131 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+131) (live : s.ms = none) :
    Path base s [⟨base+131,5,[]⟩] (op131 s) := by
  have h : step ⟨.lea .d .rdx {base := some .r12, disp := 6}, 5⟩ s = op131 s := by
    evaluateScalar op131
    all_goals try rfl
  have p := one (off := 131) code (by decide +kernel) pc live (dec131 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op136 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax+2) (s.regs.rdx &&& 255#64), rip := s.rip+3#64}

theorem single136 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+136) (live : s.ms = none) :
    Path base s [⟨base+136,3,[(.write,s.regs.rax+2,1)]⟩] (op136 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rax, disp := 2}) (.reg .rdx), 3⟩ s = op136 s := by
    evaluateScalar op136
    all_goals try rfl
  have p := one (off := 136) code (by decide +kernel) pc live (dec136 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op139 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 35404245068916}, rip := s.rip+10#64}

theorem single139 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+139) (live : s.ms = none) :
    Path base s [⟨base+139,10,[]⟩] (op139 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.imm 35404245068916), 10⟩ s = op139 s := by
    evaluateScalar op139
    all_goals try rfl
  have p := one (off := 139) code (by decide +kernel) pc live (dec139 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op149 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rax+3) (s.regs.rdx), rip := s.rip+4#64}

theorem single149 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+149) (live : s.ms = none) :
    Path base s [⟨base+149,4,[(.write,s.regs.rax+3,8)]⟩] (op149 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rax, disp := 3}) (.reg .rdx), 4⟩ s = op149 s := by
    evaluateScalar op149
    all_goals try rfl
  have p := one (off := 149) code (by decide +kernel) pc live (dec149 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op153 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax+9}, rip := s.rip+4#64}

theorem single153 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+153) (live : s.ms = none) :
    Path base s [⟨base+153,4,[]⟩] (op153 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rax, disp := 9}, 4⟩ s = op153 s := by
    evaluateScalar op153
    all_goals try rfl
  have p := one (off := 153) code (by decide +kernel) pc live (dec153 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op157 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp}, rip := s.rip+3#64}

theorem single157 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+157) (live : s.ms = none) :
    Path base s [⟨base+157,3,[]⟩] (op157 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ s = op157 s := by
    evaluateScalar op157
    all_goals try rfl
  have p := one (off := 157) code (by decide +kernel) pc live (dec157 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op160 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.r12}, rip := s.rip+3#64}

theorem single160 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+160) (live : s.ms = none) :
    Path base s [⟨base+160,3,[]⟩] (op160 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩ s = op160 s := by
    evaluateScalar op160
    all_goals try rfl
  have p := one (off := 160) code (by decide +kernel) pc live (dec160 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op163 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single163 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+163) (live : s.ms = none) :
    Path base s [⟨base+163,3,[]⟩] (op163 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op163 s := by
    evaluateScalar op163
    all_goals try rfl
  have p := one (off := 163) code (by decide +kernel) pc live (dec163 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op166 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single166 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+166) (live : s.ms = none) :
    Path base s [⟨base+166,3,[]⟩] (op166 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op166 s := by
    evaluateScalar op166
    all_goals try rfl
  have p := one (off := 166) code (by decide +kernel) pc live (dec166 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op169 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single169 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+169) (live : s.ms = none) :
    Path base s [⟨base+169,3,[]⟩] (op169 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op169 s := by
    evaluateScalar op169
    all_goals try rfl
  have p := one (off := 169) code (by decide +kernel) pc live (dec169 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op174 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+496) (s.regs.rdx), rip := s.rip+8#64}

theorem single174 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+174) (live : s.ms = none) :
    Path base s [⟨base+174,8,[(.write,s.regs.rsp+496,8)]⟩] (op174 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 496}) (.reg .rdx), 8⟩ s = op174 s := by
    evaluateScalar op174
    all_goals try rfl
  have p := one (off := 174) code (by decide +kernel) pc live (dec174 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op182 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single182 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+182) (live : s.ms = none) :
    Path base s [⟨base+182,4,[]⟩] (op182 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op182 s := by
    evaluateScalar op182
    all_goals try rfl
  have p := one (off := 182) code (by decide +kernel) pc live (dec182 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op186 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+504) (s.regs.rcx), rip := s.rip+8#64}

theorem single186 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+186) (live : s.ms = none) :
    Path base s [⟨base+186,8,[(.write,s.regs.rsp+504,8)]⟩] (op186 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 504}) (.reg .rcx), 8⟩ s = op186 s := by
    evaluateScalar op186
    all_goals try rfl
  have p := one (off := 186) code (by decide +kernel) pc live (dec186 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op194 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+496}, rip := s.rip+8#64}

theorem single194 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+194) (live : s.ms = none) :
    Path base s [⟨base+194,8,[]⟩] (op194 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 496}, 8⟩ s = op194 s := by
    evaluateScalar op194
    all_goals try rfl
  have p := one (off := 194) code (by decide +kernel) pc live (dec194 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op207 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+496)}, rip := s.rip+8#64}

theorem single207 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+207) (live : s.ms = none) :
    Path base s [⟨base+207,8,[(.read,s.regs.rsp+496,8)]⟩] (op207 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 496}), 8⟩ s = op207 s := by
    evaluateScalar op207
    all_goals try rfl
  have p := one (off := 207) code (by decide +kernel) pc live (dec207 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op215 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+504)}, rip := s.rip+8#64}

theorem single215 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+215) (live : s.ms = none) :
    Path base s [⟨base+215,8,[(.read,s.regs.rsp+504,8)]⟩] (op215 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 504}), 8⟩ s = op215 s := by
    evaluateScalar op215
    all_goals try rfl
  have p := one (off := 215) code (by decide +kernel) pc live (dec215 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op225 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3#64}

theorem single225 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+225) (live : s.ms = none) :
    Path base s [⟨base+225,3,[]⟩] (op225 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op225 s := by
    evaluateScalar op225
    all_goals try rfl
  have p := one (off := 225) code (by decide +kernel) pc live (dec225 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op230 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3#64}

theorem single230 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+230) (live : s.ms = none) :
    Path base s [⟨base+230,3,[]⟩] (op230 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op230 s := by
    evaluateScalar op230
    all_goals try rfl
  have p := one (off := 230) code (by decide +kernel) pc live (dec230 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op233 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp)}, rip := s.rip+4#64}

theorem single233 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+233) (live : s.ms = none) :
    Path base s [⟨base+233,4,[(.read,s.regs.rsp,8)]⟩] (op233 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ s = op233 s := by
    evaluateScalar op233
    all_goals try rfl
  have p := one (off := 233) code (by decide +kernel) pc live (dec233 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op237 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rax) (s.regs.rcx &&& 255#64), rip := s.rip+2#64}

theorem single237 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+237) (live : s.ms = none) :
    Path base s [⟨base+237,2,[(.write,s.regs.rax,1)]⟩] (op237 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rax}) (.reg .rcx), 2⟩ s = op237 s := by
    evaluateScalar op237
    all_goals try rfl
  have p := one (off := 237) code (by decide +kernel) pc live (dec237 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op239 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax+1}, rip := s.rip+4#64}

theorem single239 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+239) (live : s.ms = none) :
    Path base s [⟨base+239,4,[]⟩] (op239 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rax, disp := 1}, 4⟩ s = op239 s := by
    evaluateScalar op239
    all_goals try rfl
  have p := one (off := 239) code (by decide +kernel) pc live (dec239 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op243 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13}, rip := s.rip+3#64}

theorem single243 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+243) (live : s.ms = none) :
    Path base s [⟨base+243,3,[]⟩] (op243 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .r13), 3⟩ s = op243 s := by
    evaluateScalar op243
    all_goals try rfl
  have p := one (off := 243) code (by decide +kernel) pc live (dec243 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op246 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp)}, rip := s.rip+4#64}

theorem single246 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+246) (live : s.ms = none) :
    Path base s [⟨base+246,4,[(.read,s.regs.rsp,8)]⟩] (op246 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp}), 4⟩ s = op246 s := by
    evaluateScalar op246
    all_goals try rfl
  have p := one (off := 246) code (by decide +kernel) pc live (dec246 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op250 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single250 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+250) (live : s.ms = none) :
    Path base s [⟨base+250,3,[]⟩] (op250 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op250 s := by
    evaluateScalar op250
    all_goals try rfl
  have p := one (off := 250) code (by decide +kernel) pc live (dec250 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op253 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single253 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+253) (live : s.ms = none) :
    Path base s [⟨base+253,3,[]⟩] (op253 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op253 s := by
    evaluateScalar op253
    all_goals try rfl
  have p := one (off := 253) code (by decide +kernel) pc live (dec253 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op256 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single256 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+256) (live : s.ms = none) :
    Path base s [⟨base+256,3,[]⟩] (op256 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op256 s := by
    evaluateScalar op256
    all_goals try rfl
  have p := one (off := 256) code (by decide +kernel) pc live (dec256 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op261 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+496) (s.regs.rdx), rip := s.rip+8#64}

theorem single261 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+261) (live : s.ms = none) :
    Path base s [⟨base+261,8,[(.write,s.regs.rsp+496,8)]⟩] (op261 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 496}) (.reg .rdx), 8⟩ s = op261 s := by
    evaluateScalar op261
    all_goals try rfl
  have p := one (off := 261) code (by decide +kernel) pc live (dec261 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op269 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single269 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+269) (live : s.ms = none) :
    Path base s [⟨base+269,4,[]⟩] (op269 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op269 s := by
    evaluateScalar op269
    all_goals try rfl
  have p := one (off := 269) code (by decide +kernel) pc live (dec269 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op273 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+504) (s.regs.rcx), rip := s.rip+8#64}

theorem single273 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+273) (live : s.ms = none) :
    Path base s [⟨base+273,8,[(.write,s.regs.rsp+504,8)]⟩] (op273 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 504}) (.reg .rcx), 8⟩ s = op273 s := by
    evaluateScalar op273
    all_goals try rfl
  have p := one (off := 273) code (by decide +kernel) pc live (dec273 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op281 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+496}, rip := s.rip+8#64}

theorem single281 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+281) (live : s.ms = none) :
    Path base s [⟨base+281,8,[]⟩] (op281 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 496}, 8⟩ s = op281 s := by
    evaluateScalar op281
    all_goals try rfl
  have p := one (off := 281) code (by decide +kernel) pc live (dec281 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op294 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+496)}, rip := s.rip+8#64}

theorem single294 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+294) (live : s.ms = none) :
    Path base s [⟨base+294,8,[(.read,s.regs.rsp+496,8)]⟩] (op294 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 496}), 8⟩ s = op294 s := by
    evaluateScalar op294
    all_goals try rfl
  have p := one (off := 294) code (by decide +kernel) pc live (dec294 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op302 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+504)}, rip := s.rip+8#64}

theorem single302 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+302) (live : s.ms = none) :
    Path base s [⟨base+302,8,[(.read,s.regs.rsp+504,8)]⟩] (op302 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 504}), 8⟩ s = op302 s := by
    evaluateScalar op302
    all_goals try rfl
  have p := one (off := 302) code (by decide +kernel) pc live (dec302 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op312 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3#64}

theorem single312 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+312) (live : s.ms = none) :
    Path base s [⟨base+312,3,[]⟩] (op312 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op312 s := by
    evaluateScalar op312
    all_goals try rfl
  have p := one (off := 312) code (by decide +kernel) pc live (dec312 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op317 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3#64}

theorem single317 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+317) (live : s.ms = none) :
    Path base s [⟨base+317,3,[]⟩] (op317 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op317 s := by
    evaluateScalar op317
    all_goals try rfl
  have p := one (off := 317) code (by decide +kernel) pc live (dec317 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op320 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-(s.mem.readSize .q (s.regs.rsp+24))}, flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rsp+24)) s.flags, rip := s.rip+5#64}

theorem single320 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+320) (live : s.ms = none) :
    Path base s [⟨base+320,5,[(.read,s.regs.rsp+24,8)]⟩] (op320 s) := by
  have h : step ⟨.bin .sub .q (.reg .rax) (.mem {base := some .rsp, disp := 24}), 5⟩ s = op320 s := by
    evaluateScalar op320
    all_goals try rfl
  have p := one (off := 320) code (by decide +kernel) pc live (dec320 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op325 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+104) (s.regs.rax), rip := s.rip+5#64}

theorem single325 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+325) (live : s.ms = none) :
    Path base s [⟨base+325,5,[(.write,s.regs.rsp+104,8)]⟩] (op325 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rax), 5⟩ s = op325 s := by
    evaluateScalar op325
    all_goals try rfl
  have p := one (off := 325) code (by decide +kernel) pc live (dec325 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op330 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) (104), rip := s.rip+9#64}

theorem single330 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+330) (live : s.ms = none) :
    Path base s [⟨base+330,9,[(.write,s.regs.rsp+88,8)]⟩] (op330 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 104), 9⟩ s = op330 s := by
    evaluateScalar op330
    all_goals try rfl
  have p := one (off := 330) code (by decide +kernel) pc live (dec330 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op339 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) (24), rip := s.rip+9#64}

theorem single339 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+339) (live : s.ms = none) :
    Path base s [⟨base+339,9,[(.write,s.regs.rsp+96,8)]⟩] (op339 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 24), 9⟩ s = op339 s := by
    evaluateScalar op339
    all_goals try rfl
  have p := one (off := 339) code (by decide +kernel) pc live (dec339 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op348 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5#64}

theorem single348 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+348) (live : s.ms = none) :
    Path base s [⟨base+348,5,[(.read,s.regs.rsp+8,8)]⟩] (op348 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op348 s := by
    evaluateScalar op348
    all_goals try rfl
  have p := one (off := 348) code (by decide +kernel) pc live (dec348 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op353 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+192) (s.regs.rax), rip := s.rip+8#64}

theorem single353 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+353) (live : s.ms = none) :
    Path base s [⟨base+353,8,[(.write,s.regs.rsp+192,8)]⟩] (op353 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 192}) (.reg .rax), 8⟩ s = op353 s := by
    evaluateScalar op353
    all_goals try rfl
  have p := one (off := 353) code (by decide +kernel) pc live (dec353 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op361 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+200) (208), rip := s.rip+12#64}

theorem single361 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+361) (live : s.ms = none) :
    Path base s [⟨base+361,12,[(.write,s.regs.rsp+200,8)]⟩] (op361 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 200}) (.imm 208), 12⟩ s = op361 s := by
    evaluateScalar op361
    all_goals try rfl
  have p := one (off := 361) code (by decide +kernel) pc live (dec361 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op373 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+408) (88), rip := s.rip+12#64}

theorem single373 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+373) (live : s.ms = none) :
    Path base s [⟨base+373,12,[(.write,s.regs.rsp+408,8)]⟩] (op373 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 408}) (.imm 88), 12⟩ s = op373 s := by
    evaluateScalar op373
    all_goals try rfl
  have p := one (off := 373) code (by decide +kernel) pc live (dec373 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op385 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single385 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+385) (live : s.ms = none) :
    Path base s [⟨base+385,5,[]⟩] (op385 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = op385 s := by
    evaluateScalar op385
    all_goals try rfl
  have p := one (off := 385) code (by decide +kernel) pc live (dec385 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op390 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+88}, rip := s.rip+5#64}

theorem single390 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+390) (live : s.ms = none) :
    Path base s [⟨base+390,5,[]⟩] (op390 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩ s = op390 s := by
    evaluateScalar op390
    all_goals try rfl
  have p := one (off := 390) code (by decide +kernel) pc live (dec390 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op395 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+192}, rip := s.rip+8#64}

theorem single395 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+395) (live : s.ms = none) :
    Path base s [⟨base+395,8,[]⟩] (op395 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 192}, 8⟩ s = op395 s := by
    evaluateScalar op395
    all_goals try rfl
  have p := one (off := 395) code (by decide +kernel) pc live (dec395 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op403 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+200}, rip := s.rip+8#64}

theorem single403 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+403) (live : s.ms = none) :
    Path base s [⟨base+403,8,[]⟩] (op403 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rsp, disp := 200}, 8⟩ s = op403 s := by
    evaluateScalar op403
    all_goals try rfl
  have p := one (off := 403) code (by decide +kernel) pc live (dec403 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op411 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r8 := s.regs.rsp+408}, rip := s.rip+8#64}

theorem single411 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+411) (live : s.ms = none) :
    Path base s [⟨base+411,8,[]⟩] (op411 s) := by
  have h : step ⟨.lea .q .r8 {base := some .rsp, disp := 408}, 8⟩ s = op411 s := by
    evaluateScalar op411
    all_goals try rfl
  have p := one (off := 411) code (by decide +kernel) pc live (dec411 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op424 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+16)}, rip := s.rip+5#64}

theorem single424 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+424) (live : s.ms = none) :
    Path base s [⟨base+424,5,[(.read,s.regs.rsp+16,8)]⟩] (op424 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp, disp := 16}), 5⟩ s = op424 s := by
    evaluateScalar op424
    all_goals try rfl
  have p := one (off := 424) code (by decide +kernel) pc live (dec424 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op429 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+432}, rip := s.rip+8#64}

theorem single429 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+429) (live : s.ms = none) :
    Path base s [⟨base+429,8,[]⟩] (op429 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 432}, 8⟩ s = op429 s := by
    evaluateScalar op429
    all_goals try rfl
  have p := one (off := 429) code (by decide +kernel) pc live (dec429 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op437 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+8)}, rip := s.rip+5#64}

theorem single437 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+437) (live : s.ms = none) :
    Path base s [⟨base+437,5,[(.read,s.regs.rsp+8,8)]⟩] (op437 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 8}), 5⟩ s = op437 s := by
    evaluateScalar op437
    all_goals try rfl
  have p := one (off := 437) code (by decide +kernel) pc live (dec437 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op442 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single442 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+442) (live : s.ms = none) :
    Path base s [⟨base+442,3,[]⟩] (op442 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op442 s := by
    evaluateScalar op442
    all_goals try rfl
  have p := one (off := 442) code (by decide +kernel) pc live (dec442 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op445 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single445 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+445) (live : s.ms = none) :
    Path base s [⟨base+445,3,[]⟩] (op445 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op445 s := by
    evaluateScalar op445
    all_goals try rfl
  have p := one (off := 445) code (by decide +kernel) pc live (dec445 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op448 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single448 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+448) (live : s.ms = none) :
    Path base s [⟨base+448,3,[]⟩] (op448 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op448 s := by
    evaluateScalar op448
    all_goals try rfl
  have p := one (off := 448) code (by decide +kernel) pc live (dec448 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op453 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+496) (s.regs.rdx), rip := s.rip+8#64}

theorem single453 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+453) (live : s.ms = none) :
    Path base s [⟨base+453,8,[(.write,s.regs.rsp+496,8)]⟩] (op453 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 496}) (.reg .rdx), 8⟩ s = op453 s := by
    evaluateScalar op453
    all_goals try rfl
  have p := one (off := 453) code (by decide +kernel) pc live (dec453 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op461 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single461 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+461) (live : s.ms = none) :
    Path base s [⟨base+461,4,[]⟩] (op461 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op461 s := by
    evaluateScalar op461
    all_goals try rfl
  have p := one (off := 461) code (by decide +kernel) pc live (dec461 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op465 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+504) (s.regs.rcx), rip := s.rip+8#64}

theorem single465 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+465) (live : s.ms = none) :
    Path base s [⟨base+465,8,[(.write,s.regs.rsp+504,8)]⟩] (op465 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 504}) (.reg .rcx), 8⟩ s = op465 s := by
    evaluateScalar op465
    all_goals try rfl
  have p := one (off := 465) code (by decide +kernel) pc live (dec465 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op473 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+496}, rip := s.rip+8#64}

theorem single473 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+473) (live : s.ms = none) :
    Path base s [⟨base+473,8,[]⟩] (op473 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 496}, 8⟩ s = op473 s := by
    evaluateScalar op473
    all_goals try rfl
  have p := one (off := 473) code (by decide +kernel) pc live (dec473 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op486 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+496)}, rip := s.rip+8#64}

theorem single486 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+486) (live : s.ms = none) :
    Path base s [⟨base+486,8,[(.read,s.regs.rsp+496,8)]⟩] (op486 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 496}), 8⟩ s = op486 s := by
    evaluateScalar op486
    all_goals try rfl
  have p := one (off := 486) code (by decide +kernel) pc live (dec486 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op494 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+504)}, rip := s.rip+8#64}

theorem single494 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+494) (live : s.ms = none) :
    Path base s [⟨base+494,8,[(.read,s.regs.rsp+504,8)]⟩] (op494 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 504}), 8⟩ s = op494 s := by
    evaluateScalar op494
    all_goals try rfl
  have p := one (off := 494) code (by decide +kernel) pc live (dec494 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op504 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3#64}

theorem single504 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+504) (live : s.ms = none) :
    Path base s [⟨base+504,3,[]⟩] (op504 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op504 s := by
    evaluateScalar op504
    all_goals try rfl
  have p := one (off := 504) code (by decide +kernel) pc live (dec504 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op509 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3#64}

theorem single509 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+509) (live : s.ms = none) :
    Path base s [⟨base+509,3,[]⟩] (op509 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op509 s := by
    evaluateScalar op509
    all_goals try rfl
  have p := one (off := 509) code (by decide +kernel) pc live (dec509 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op512 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+(520)}, flags := Flags.add .q s.regs.rsp (520) s.flags, rip := s.rip+7#64}

theorem single512 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+512) (live : s.ms = none) :
    Path base s [⟨base+512,7,[]⟩] (op512 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 520), 7⟩ s = op512 s := by
    evaluateScalar op512
    all_goals try rfl
  have p := one (off := 512) code (by decide +kernel) pc live (dec512 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.ExpandLabel.X86_64
