import Proofs.QuicHkdfExtractX86Frame
namespace Quic.HkdfExtract.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.HkdfExtract.Registered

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
  {s with regs := {s.regs with rax := 32}, rip := s.rip+5#64}

theorem single26 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+26) (live : s.ms = none) :
    Path base s [⟨base+26,5,[]⟩] (op26 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.imm 32), 5⟩ s = op26 s := by
    evaluateScalar op26
    all_goals try rfl
  have p := one (off := 26) code (by decide +kernel) pc live (dec26 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op31 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+48) (s.regs.rax), rip := s.rip+5#64}

theorem single31 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+31) (live : s.ms = none) :
    Path base s [⟨base+31,5,[(.write,s.regs.rsp+48,8)]⟩] (op31 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ s = op31 s := by
    evaluateScalar op31
    all_goals try rfl
  have p := one (off := 31) code (by decide +kernel) pc live (dec31 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op36 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) (56), rip := s.rip+9#64}

theorem single36 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+36) (live : s.ms = none) :
    Path base s [⟨base+36,9,[(.write,s.regs.rsp+32,8)]⟩] (op36 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 56), 9⟩ s = op36 s := by
    evaluateScalar op36
    all_goals try rfl
  have p := one (off := 36) code (by decide +kernel) pc live (dec36 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op45 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) (24), rip := s.rip+9#64}

theorem single45 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+45) (live : s.ms = none) :
    Path base s [⟨base+45,9,[(.write,s.regs.rsp+40,8)]⟩] (op45 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 24), 9⟩ s = op45 s := by
    evaluateScalar op45
    all_goals try rfl
  have p := one (off := 45) code (by decide +kernel) pc live (dec45 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op54 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+104) (s.regs.rax), rip := s.rip+5#64}

theorem single54 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+54) (live : s.ms = none) :
    Path base s [⟨base+54,5,[(.write,s.regs.rsp+104,8)]⟩] (op54 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 104}) (.reg .rax), 5⟩ s = op54 s := by
    evaluateScalar op54
    all_goals try rfl
  have p := one (off := 54) code (by decide +kernel) pc live (dec54 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op59 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+88) (56), rip := s.rip+9#64}

theorem single59 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+59) (live : s.ms = none) :
    Path base s [⟨base+59,9,[(.write,s.regs.rsp+88,8)]⟩] (op59 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 88}) (.imm 56), 9⟩ s = op59 s := by
    evaluateScalar op59
    all_goals try rfl
  have p := one (off := 59) code (by decide +kernel) pc live (dec59 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op68 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) (24), rip := s.rip+9#64}

theorem single68 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+68) (live : s.ms = none) :
    Path base s [⟨base+68,9,[(.write,s.regs.rsp+96,8)]⟩] (op68 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 24), 9⟩ s = op68 s := by
    evaluateScalar op68
    all_goals try rfl
  have p := one (off := 68) code (by decide +kernel) pc live (dec68 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op77 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+56}, rip := s.rip+5#64}

theorem single77 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+77) (live : s.ms = none) :
    Path base s [⟨base+77,5,[]⟩] (op77 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 56}, 5⟩ s = op77 s := by
    evaluateScalar op77
    all_goals try rfl
  have p := one (off := 77) code (by decide +kernel) pc live (dec77 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op82 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 32}, rip := s.rip+5#64}

theorem single82 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+82) (live : s.ms = none) :
    Path base s [⟨base+82,5,[]⟩] (op82 s) := by
  have h : step ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩ s = op82 s := by
    evaluateScalar op82
    all_goals try rfl
  have p := one (off := 82) code (by decide +kernel) pc live (dec82 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op87 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+304) (s.regs.rsi), rip := s.rip+8#64}

theorem single87 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+87) (live : s.ms = none) :
    Path base s [⟨base+87,8,[(.write,s.regs.rsp+304,8)]⟩] (op87 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 304}) (.reg .rsi), 8⟩ s = op87 s := by
    evaluateScalar op87
    all_goals try rfl
  have p := one (off := 87) code (by decide +kernel) pc live (dec87 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op95 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+304}, rip := s.rip+8#64}

theorem single95 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+95) (live : s.ms = none) :
    Path base s [⟨base+95,8,[]⟩] (op95 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 304}, 8⟩ s = op95 s := by
    evaluateScalar op95
    all_goals try rfl
  have p := one (off := 95) code (by decide +kernel) pc live (dec95 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op108 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+112}, rip := s.rip+5#64}

theorem single108 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+108) (live : s.ms = none) :
    Path base s [⟨base+108,5,[]⟩] (op108 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 112}, 5⟩ s = op108 s := by
    evaluateScalar op108
    all_goals try rfl
  have p := one (off := 108) code (by decide +kernel) pc live (dec108 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op113 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := 32}, rip := s.rip+5#64}

theorem single113 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+113) (live : s.ms = none) :
    Path base s [⟨base+113,5,[]⟩] (op113 s) := by
  have h : step ⟨.mov .d (.reg .rsi) (.imm 32), 5⟩ s = op113 s := by
    evaluateScalar op113
    all_goals try rfl
  have p := one (off := 113) code (by decide +kernel) pc live (dec113 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op118 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+304) (s.regs.rsi), rip := s.rip+8#64}

theorem single118 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+118) (live : s.ms = none) :
    Path base s [⟨base+118,8,[(.write,s.regs.rsp+304,8)]⟩] (op118 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 304}) (.reg .rsi), 8⟩ s = op118 s := by
    evaluateScalar op118
    all_goals try rfl
  have p := one (off := 118) code (by decide +kernel) pc live (dec118 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op126 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+304}, rip := s.rip+8#64}

theorem single126 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+126) (live : s.ms = none) :
    Path base s [⟨base+126,8,[]⟩] (op126 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 304}, 8⟩ s = op126 s := by
    evaluateScalar op126
    all_goals try rfl
  have p := one (off := 126) code (by decide +kernel) pc live (dec126 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op139 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rbx) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single139 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+139) (live : s.ms = none) :
    Path base s [⟨base+139,3,[]⟩] (op139 s) := by
  have h : step ⟨.bin .test .q (.reg .rbx) (.reg .rbx), 3⟩ s = op139 s := by
    evaluateScalar op139
    all_goals try rfl
  have p := one (off := 139) code (by decide +kernel) pc live (dec139 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op144 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+56}, rip := s.rip+5#64}

theorem single144 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+144) (live : s.ms = none) :
    Path base s [⟨base+144,5,[]⟩] (op144 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 56}, 5⟩ s = op144 s := by
    evaluateScalar op144
    all_goals try rfl
  have p := one (off := 144) code (by decide +kernel) pc live (dec144 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op149 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbx}, rip := s.rip+3#64}

theorem single149 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+149) (live : s.ms = none) :
    Path base s [⟨base+149,3,[]⟩] (op149 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩ s = op149 s := by
    evaluateScalar op149
    all_goals try rfl
  have p := one (off := 149) code (by decide +kernel) pc live (dec149 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op152 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 32}, rip := s.rip+5#64}

theorem single152 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+152) (live : s.ms = none) :
    Path base s [⟨base+152,5,[]⟩] (op152 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ s = op152 s := by
    evaluateScalar op152
    all_goals try rfl
  have p := one (off := 152) code (by decide +kernel) pc live (dec152 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op157 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single157 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+157) (live : s.ms = none) :
    Path base s [⟨base+157,3,[]⟩] (op157 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op157 s := by
    evaluateScalar op157
    all_goals try rfl
  have p := one (off := 157) code (by decide +kernel) pc live (dec157 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op160 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single160 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+160) (live : s.ms = none) :
    Path base s [⟨base+160,3,[]⟩] (op160 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op160 s := by
    evaluateScalar op160
    all_goals try rfl
  have p := one (off := 160) code (by decide +kernel) pc live (dec160 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op163 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single163 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+163) (live : s.ms = none) :
    Path base s [⟨base+163,3,[]⟩] (op163 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op163 s := by
    evaluateScalar op163
    all_goals try rfl
  have p := one (off := 163) code (by decide +kernel) pc live (dec163 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op168 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+304) (s.regs.rdx), rip := s.rip+8#64}

theorem single168 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+168) (live : s.ms = none) :
    Path base s [⟨base+168,8,[(.write,s.regs.rsp+304,8)]⟩] (op168 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 304}) (.reg .rdx), 8⟩ s = op168 s := by
    evaluateScalar op168
    all_goals try rfl
  have p := one (off := 168) code (by decide +kernel) pc live (dec168 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op176 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single176 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+176) (live : s.ms = none) :
    Path base s [⟨base+176,4,[]⟩] (op176 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op176 s := by
    evaluateScalar op176
    all_goals try rfl
  have p := one (off := 176) code (by decide +kernel) pc live (dec176 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op180 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+312) (s.regs.rcx), rip := s.rip+8#64}

theorem single180 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+180) (live : s.ms = none) :
    Path base s [⟨base+180,8,[(.write,s.regs.rsp+312,8)]⟩] (op180 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 312}) (.reg .rcx), 8⟩ s = op180 s := by
    evaluateScalar op180
    all_goals try rfl
  have p := one (off := 180) code (by decide +kernel) pc live (dec180 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op188 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+304}, rip := s.rip+8#64}

theorem single188 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+188) (live : s.ms = none) :
    Path base s [⟨base+188,8,[]⟩] (op188 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 304}, 8⟩ s = op188 s := by
    evaluateScalar op188
    all_goals try rfl
  have p := one (off := 188) code (by decide +kernel) pc live (dec188 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op201 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+304)}, rip := s.rip+8#64}

theorem single201 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+201) (live : s.ms = none) :
    Path base s [⟨base+201,8,[(.read,s.regs.rsp+304,8)]⟩] (op201 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 304}), 8⟩ s = op201 s := by
    evaluateScalar op201
    all_goals try rfl
  have p := one (off := 201) code (by decide +kernel) pc live (dec201 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op209 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+312)}, rip := s.rip+8#64}

theorem single209 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+209) (live : s.ms = none) :
    Path base s [⟨base+209,8,[(.read,s.regs.rsp+312,8)]⟩] (op209 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 312}), 8⟩ s = op209 s := by
    evaluateScalar op209
    all_goals try rfl
  have p := one (off := 209) code (by decide +kernel) pc live (dec209 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op219 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3#64}

theorem single219 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+219) (live : s.ms = none) :
    Path base s [⟨base+219,3,[]⟩] (op219 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op219 s := by
    evaluateScalar op219
    all_goals try rfl
  have p := one (off := 219) code (by decide +kernel) pc live (dec219 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op224 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3#64}

theorem single224 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+224) (live : s.ms = none) :
    Path base s [⟨base+224,3,[]⟩] (op224 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op224 s := by
    evaluateScalar op224
    all_goals try rfl
  have p := one (off := 224) code (by decide +kernel) pc live (dec224 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op227 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.rbp) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single227 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+227) (live : s.ms = none) :
    Path base s [⟨base+227,3,[]⟩] (op227 s) := by
  have h : step ⟨.bin .test .q (.reg .rbp) (.reg .rbp), 3⟩ s = op227 s := by
    evaluateScalar op227
    all_goals try rfl
  have p := one (off := 227) code (by decide +kernel) pc live (dec227 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op232 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+112}, rip := s.rip+5#64}

theorem single232 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+232) (live : s.ms = none) :
    Path base s [⟨base+232,5,[]⟩] (op232 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 112}, 5⟩ s = op232 s := by
    evaluateScalar op232
    all_goals try rfl
  have p := one (off := 232) code (by decide +kernel) pc live (dec232 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op237 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rbp}, rip := s.rip+3#64}

theorem single237 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+237) (live : s.ms = none) :
    Path base s [⟨base+237,3,[]⟩] (op237 s) := by
  have h : step ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩ s = op237 s := by
    evaluateScalar op237
    all_goals try rfl
  have p := one (off := 237) code (by decide +kernel) pc live (dec237 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op240 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 32}, rip := s.rip+5#64}

theorem single240 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+240) (live : s.ms = none) :
    Path base s [⟨base+240,5,[]⟩] (op240 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ s = op240 s := by
    evaluateScalar op240
    all_goals try rfl
  have p := one (off := 240) code (by decide +kernel) pc live (dec240 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op245 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single245 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+245) (live : s.ms = none) :
    Path base s [⟨base+245,3,[]⟩] (op245 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op245 s := by
    evaluateScalar op245
    all_goals try rfl
  have p := one (off := 245) code (by decide +kernel) pc live (dec245 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op248 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single248 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+248) (live : s.ms = none) :
    Path base s [⟨base+248,3,[]⟩] (op248 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op248 s := by
    evaluateScalar op248
    all_goals try rfl
  have p := one (off := 248) code (by decide +kernel) pc live (dec248 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op251 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single251 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+251) (live : s.ms = none) :
    Path base s [⟨base+251,3,[]⟩] (op251 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op251 s := by
    evaluateScalar op251
    all_goals try rfl
  have p := one (off := 251) code (by decide +kernel) pc live (dec251 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op256 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+304) (s.regs.rdx), rip := s.rip+8#64}

theorem single256 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+256) (live : s.ms = none) :
    Path base s [⟨base+256,8,[(.write,s.regs.rsp+304,8)]⟩] (op256 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 304}) (.reg .rdx), 8⟩ s = op256 s := by
    evaluateScalar op256
    all_goals try rfl
  have p := one (off := 256) code (by decide +kernel) pc live (dec256 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op264 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single264 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+264) (live : s.ms = none) :
    Path base s [⟨base+264,4,[]⟩] (op264 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op264 s := by
    evaluateScalar op264
    all_goals try rfl
  have p := one (off := 264) code (by decide +kernel) pc live (dec264 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op268 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+312) (s.regs.rcx), rip := s.rip+8#64}

theorem single268 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+268) (live : s.ms = none) :
    Path base s [⟨base+268,8,[(.write,s.regs.rsp+312,8)]⟩] (op268 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 312}) (.reg .rcx), 8⟩ s = op268 s := by
    evaluateScalar op268
    all_goals try rfl
  have p := one (off := 268) code (by decide +kernel) pc live (dec268 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op276 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+304}, rip := s.rip+8#64}

theorem single276 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+276) (live : s.ms = none) :
    Path base s [⟨base+276,8,[]⟩] (op276 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 304}, 8⟩ s = op276 s := by
    evaluateScalar op276
    all_goals try rfl
  have p := one (off := 276) code (by decide +kernel) pc live (dec276 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op289 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+304)}, rip := s.rip+8#64}

theorem single289 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+289) (live : s.ms = none) :
    Path base s [⟨base+289,8,[(.read,s.regs.rsp+304,8)]⟩] (op289 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 304}), 8⟩ s = op289 s := by
    evaluateScalar op289
    all_goals try rfl
  have p := one (off := 289) code (by decide +kernel) pc live (dec289 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op297 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+312)}, rip := s.rip+8#64}

theorem single297 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+297) (live : s.ms = none) :
    Path base s [⟨base+297,8,[(.read,s.regs.rsp+312,8)]⟩] (op297 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 312}), 8⟩ s = op297 s := by
    evaluateScalar op297
    all_goals try rfl
  have p := one (off := 297) code (by decide +kernel) pc live (dec297 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op307 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdx}, rip := s.rip+3#64}

theorem single307 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+307) (live : s.ms = none) :
    Path base s [⟨base+307,3,[]⟩] (op307 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩ s = op307 s := by
    evaluateScalar op307
    all_goals try rfl
  have p := one (off := 307) code (by decide +kernel) pc live (dec307 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op312 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rdi}, rip := s.rip+3#64}

theorem single312 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+312) (live : s.ms = none) :
    Path base s [⟨base+312,3,[]⟩] (op312 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩ s = op312 s := by
    evaluateScalar op312
    all_goals try rfl
  have p := one (off := 312) code (by decide +kernel) pc live (dec312 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op315 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+144) (160), rip := s.rip+12#64}

theorem single315 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+315) (live : s.ms = none) :
    Path base s [⟨base+315,12,[(.write,s.regs.rsp+144,8)]⟩] (op315 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 144}) (.imm 160), 12⟩ s = op315 s := by
    evaluateScalar op315
    all_goals try rfl
  have p := one (off := 315) code (by decide +kernel) pc live (dec315 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op327 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single327 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+327) (live : s.ms = none) :
    Path base s [⟨base+327,5,[]⟩] (op327 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 32}, 5⟩ s = op327 s := by
    evaluateScalar op327
    all_goals try rfl
  have p := one (off := 327) code (by decide +kernel) pc live (dec327 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op332 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+88}, rip := s.rip+5#64}

theorem single332 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+332) (live : s.ms = none) :
    Path base s [⟨base+332,5,[]⟩] (op332 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 88}, 5⟩ s = op332 s := by
    evaluateScalar op332
    all_goals try rfl
  have p := one (off := 332) code (by decide +kernel) pc live (dec332 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op337 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+144}, rip := s.rip+8#64}

theorem single337 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+337) (live : s.ms = none) :
    Path base s [⟨base+337,8,[]⟩] (op337 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 144}, 8⟩ s = op337 s := by
    evaluateScalar op337
    all_goals try rfl
  have p := one (off := 337) code (by decide +kernel) pc live (dec337 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op345 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.r12}, rip := s.rip+3#64}

theorem single345 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+345) (live : s.ms = none) :
    Path base s [⟨base+345,3,[]⟩] (op345 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩ s = op345 s := by
    evaluateScalar op345
    all_goals try rfl
  have p := one (off := 345) code (by decide +kernel) pc live (dec345 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

def op353 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp+328}, flags := Flags.add .q s.regs.rsp (328) s.flags, rip := s.rip+7#64}

theorem single353 (code : readsImage s.mem.read base (x86Image win))
    (pc : s.rip = base+353) (live : s.ms = none) :
    Path base s [⟨base+353,7,[]⟩] (op353 s) := by
  have h : step ⟨.bin .add .q (.reg .rsp) (.imm 328), 7⟩ s = op353 s := by
    evaluateScalar op353
    all_goals try rfl
  have p := one (off := 353) code (by decide +kernel) pc live (dec353 win) h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.HkdfExtract.X86_64
