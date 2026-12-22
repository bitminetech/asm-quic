import Proofs.QuicOnFinX86Prefix

namespace Quic.OnFin.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within)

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

def op14 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.regs.rdi}, rip := s.rip+3}

theorem single14 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+14) (live : s.ms = none) :
    Path base s [⟨base+14,3,[]⟩] (op14 s) := by
  have h : step ⟨.mov .q (.reg .r12) (.reg .rdi), 3⟩ s = op14 s := by
    evaluateScalar op14
    all_goals try rfl
  have p := one (off := 14) code (by decide +kernel) pc live dec14 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op17 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rsi}, rip := s.rip+3}

theorem single17 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+17) (live : s.ms = none) :
    Path base s [⟨base+17,3,[]⟩] (op17 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩ s = op17 s := by
    evaluateScalar op17
    all_goals try rfl
  have p := one (off := 17) code (by decide +kernel) pc live dec17 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op20 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax-s.regs.rdi}, flags := Flags.sub .q s.regs.rax s.regs.rdi s.flags, rip := s.rip+3}

theorem single20 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+20) (live : s.ms = none) :
    Path base s [⟨base+20,3,[]⟩] (op20 s) := by
  have h : step ⟨.bin .sub .q (.reg .rax) (.reg .rdi), 3⟩ s = op20 s := by
    evaluateScalar op20
    all_goals try rfl
  have p := one (off := 20) code (by decide +kernel) pc live dec20 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op23 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 32 s.flags, rip := s.rip+4}

theorem single23 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+23) (live : s.ms = none) :
    Path base s [⟨base+23,4,[]⟩] (op23 s) := by
  have h : step ⟨.bin .cmp .q (.reg .rax) (.imm 32), 4⟩ s = op23 s := by
    evaluateScalar op23
    all_goals try rfl
  have p := one (off := 23) code (by decide +kernel) pc live dec23 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op27 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6#64+164) else {s with rip := s.rip+6#64}

theorem single27 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+27) (live : s.ms = none) :
    Path base s [⟨base+27,6,[]⟩] (op27 s) := by
  have h : step ⟨.jcc .ne 164, 6⟩ s = op27 s := by
    evaluateScalar op27
    all_goals try rfl
  have p := one (off := 27) code (by decide +kernel) pc live dec27 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op33 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rbx := s.mem.readSize .q (s.regs.rbp+616)}, rip := s.rip+7}

theorem single33 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+33) (live : s.ms = none) :
    Path base s [⟨base+33,7,[(.read,s.regs.rbp+616,8)]⟩] (op33 s) := by
  have h : step ⟨.mov .q (.reg .rbx) (.mem {base := some .rbp, disp := 616}), 7⟩ s = op33 s := by
    evaluateScalar op33
    all_goals try rfl
  have p := one (off := 33) code (by decide +kernel) pc live dec33 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op40 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rbp+624)}, rip := s.rip+7}

theorem single40 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+40) (live : s.ms = none) :
    Path base s [⟨base+40,7,[(.read,s.regs.rbp+624,8)]⟩] (op40 s) := by
  have h : step ⟨.mov .q (.reg .r13) (.mem {base := some .rbp, disp := 624}), 7⟩ s = op40 s := by
    evaluateScalar op40
    all_goals try rfl
  have p := one (off := 40) code (by decide +kernel) pc live dec40 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op47 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r14 := s.mem.readSize .q (s.regs.rbp+632)}, rip := s.rip+7}

theorem single47 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+47) (live : s.ms = none) :
    Path base s [⟨base+47,7,[(.read,s.regs.rbp+632,8)]⟩] (op47 s) := by
  have h : step ⟨.mov .q (.reg .r14) (.mem {base := some .rbp, disp := 632}), 7⟩ s = op47 s := by
    evaluateScalar op47
    all_goals try rfl
  have p := one (off := 47) code (by decide +kernel) pc live dec47 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op54 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r15 := s.mem.readSize .q (s.regs.rbp+640)}, rip := s.rip+7}

theorem single54 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+54) (live : s.ms = none) :
    Path base s [⟨base+54,7,[(.read,s.regs.rbp+640,8)]⟩] (op54 s) := by
  have h : step ⟨.mov .q (.reg .r15) (.mem {base := some .rbp, disp := 640}), 7⟩ s = op54 s := by
    evaluateScalar op54
    all_goals try rfl
  have p := one (off := 54) code (by decide +kernel) pc live dec54 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op61 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdx}, rip := s.rip+3}

theorem single61 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+61) (live : s.ms = none) :
    Path base s [⟨base+61,3,[]⟩] (op61 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .rdx), 3⟩ s = op61 s := by
    evaluateScalar op61
    all_goals try rfl
  have p := one (off := 61) code (by decide +kernel) pc live dec61 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op64 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32}, rip := s.rip+5}

theorem single64 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+64) (live : s.ms = none) :
    Path base s [⟨base+64,5,[]⟩] (op64 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = op64 s := by
    evaluateScalar op64
    all_goals try rfl
  have p := one (off := 64) code (by decide +kernel) pc live dec64 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op74 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+616) s.regs.rbx, rip := s.rip+7}

theorem single74 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+74) (live : s.ms = none) :
    Path base s [⟨base+74,7,[(.write,s.regs.rbp+616,8)]⟩] (op74 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rbp, disp := 616}) (.reg .rbx), 7⟩ s = op74 s := by
    evaluateScalar op74
    all_goals try rfl
  have p := one (off := 74) code (by decide +kernel) pc live dec74 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op81 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+624) s.regs.r13, rip := s.rip+7}

theorem single81 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+81) (live : s.ms = none) :
    Path base s [⟨base+81,7,[(.write,s.regs.rbp+624,8)]⟩] (op81 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rbp, disp := 624}) (.reg .r13), 7⟩ s = op81 s := by
    evaluateScalar op81
    all_goals try rfl
  have p := one (off := 81) code (by decide +kernel) pc live dec81 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op88 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+632) s.regs.r14, rip := s.rip+7}

theorem single88 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+88) (live : s.ms = none) :
    Path base s [⟨base+88,7,[(.write,s.regs.rbp+632,8)]⟩] (op88 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rbp, disp := 632}) (.reg .r14), 7⟩ s = op88 s := by
    evaluateScalar op88
    all_goals try rfl
  have p := one (off := 88) code (by decide +kernel) pc live dec88 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op95 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbp+640) s.regs.r15, rip := s.rip+7}

theorem single95 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+95) (live : s.ms = none) :
    Path base s [⟨base+95,7,[(.write,s.regs.rbp+640,8)]⟩] (op95 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rbp, disp := 640}) (.reg .r15), 7⟩ s = op95 s := by
    evaluateScalar op95
    all_goals try rfl
  have p := one (off := 95) code (by decide +kernel) pc live dec95 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op102 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12}, rip := s.rip+3}

theorem single102 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+102) (live : s.ms = none) :
    Path base s [⟨base+102,3,[]⟩] (op102 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩ s = op102 s := by
    evaluateScalar op102
    all_goals try rfl
  have p := one (off := 102) code (by decide +kernel) pc live dec102 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op105 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32}, rip := s.rip+5}

theorem single105 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+105) (live : s.ms = none) :
    Path base s [⟨base+105,5,[]⟩] (op105 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = op105 s := by
    evaluateScalar op105
    all_goals try rfl
  have p := one (off := 105) code (by decide +kernel) pc live dec105 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op110 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with rcx := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+2}

theorem single110 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+110) (live : s.ms = none) :
    Path base s [⟨base+110,2,[]⟩] (op110 s) := by
  have h : step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op110 s := by
    evaluateScalar op110
    all_goals try rfl
  have p := one (off := 110) code (by decide +kernel) pc live dec110 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op112 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := Value.trunc .b (s.mem.readSize .b (s.regs.rdi+s.regs.rcx))}, rip := s.rip+5}

theorem single112 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+112) (live : s.ms = none) :
    Path base s [⟨base+112,5,[(.read,s.regs.rdi+s.regs.rcx,1)]⟩] (op112 s) := by
  have h : step ⟨.movx .zero .d .b .r10 (.mem {base := some .rdi, index := some .rcx}), 5⟩ s = op112 s := by
    evaluateScalar op112
    all_goals try rfl
  have p := one (off := 112) code (by decide +kernel) pc live dec112 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op117 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .b (s.regs.rsp+s.regs.rcx+64) (Value.trunc .b s.regs.r10), rip := s.rip+5}

theorem single117 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+117) (live : s.ms = none) :
    Path base s [⟨base+117,5,[(.write,s.regs.rsp+s.regs.rcx+64,1)]⟩] (op117 s) := by
  have h : step ⟨.mov .b (.mem {base := some .rsp, index := some .rcx, disp := 64}) (.reg .r10), 5⟩ s = op117 s := by
    evaluateScalar op117
    all_goals try rfl
  have p := one (off := 117) code (by decide +kernel) pc live dec117 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op122 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx+1}, flags := Flags.inc .q s.regs.rcx s.flags, rip := s.rip+3}

theorem single122 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+122) (live : s.ms = none) :
    Path base s [⟨base+122,3,[]⟩] (op122 s) := by
  have h : step ⟨.un .inc .q (.reg .rcx), 3⟩ s = op122 s := by
    evaluateScalar op122
    all_goals try rfl
  have p := one (off := 122) code (by decide +kernel) pc live dec122 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op125 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx 32 s.flags, rip := s.rip+4}

theorem single125 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+125) (live : s.ms = none) :
    Path base s [⟨base+125,4,[]⟩] (op125 s) := by
  have h : step ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩ s = op125 s := by
    evaluateScalar op125
    all_goals try rfl
  have p := one (off := 125) code (by decide +kernel) pc live dec125 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op129 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+2#64+(-19)) else {s with rip := s.rip+2#64}

theorem single129 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+129) (live : s.ms = none) :
    Path base s [⟨base+129,2,[]⟩] (op129 s) := by
  have h : step ⟨.jcc .b (-19), 2⟩ s = op129 s := by
    evaluateScalar op129
    all_goals try rfl
  have p := one (off := 129) code (by decide +kernel) pc live dec129 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op131 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with r10 := 0}, flags := Flags.logic .d 0 s.oracle.draw.1 s.flags, rip := s.rip+3}

theorem single131 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+131) (live : s.ms = none) :
    Path base s [⟨base+131,3,[]⟩] (op131 s) := by
  have h : step ⟨.bin .xor .d (.reg .r10) (.reg .r10), 3⟩ s = op131 s := by
    evaluateScalar op131
    all_goals try rfl
  have p := one (off := 131) code (by decide +kernel) pc live dec131 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op134 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rsp+64}, rip := s.rip+5}

theorem single134 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+134) (live : s.ms = none) :
    Path base s [⟨base+134,5,[]⟩] (op134 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rsp, disp := 64}, 5⟩ s = op134 s := by
    evaluateScalar op134
    all_goals try rfl
  have p := one (off := 134) code (by decide +kernel) pc live dec134 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op139 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+96) 32, rip := s.rip+9}

theorem single139 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+139) (live : s.ms = none) :
    Path base s [⟨base+139,9,[(.write,s.regs.rsp+96,8)]⟩] (op139 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 96}) (.imm 32), 9⟩ s = op139 s := by
    evaluateScalar op139
    all_goals try rfl
  have p := one (off := 139) code (by decide +kernel) pc live dec139 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op148 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+96}, rip := s.rip+5}

theorem single148 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+148) (live : s.ms = none) :
    Path base s [⟨base+148,5,[]⟩] (op148 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 96}, 5⟩ s = op148 s := by
    evaluateScalar op148
    all_goals try rfl
  have p := one (off := 148) code (by decide +kernel) pc live dec148 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op153 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rsp+104}, rip := s.rip+5}

theorem single153 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+153) (live : s.ms = none) :
    Path base s [⟨base+153,5,[]⟩] (op153 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rsp, disp := 104}, 5⟩ s = op153 s := by
    evaluateScalar op153
    all_goals try rfl
  have p := one (off := 153) code (by decide +kernel) pc live dec153 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op163 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+104)}, rip := s.rip+5}

theorem single163 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+163) (live : s.ms = none) :
    Path base s [⟨base+163,5,[(.read,s.regs.rsp+104,8)]⟩] (op163 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 104}), 5⟩ s = op163 s := by
    evaluateScalar op163
    all_goals try rfl
  have p := one (off := 163) code (by decide +kernel) pc live dec163 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op168 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := Value.trunc .d (Value.trunc .d s.regs.rax-1)}, flags := Flags.sub .d (Value.trunc .d s.regs.rax) 1 s.flags, rip := s.rip+3}

theorem single168 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+168) (live : s.ms = none) :
    Path base s [⟨base+168,3,[]⟩] (op168 s) := by
  have h : step ⟨.bin .sub .d (.reg .rax) (.imm 1), 3⟩ s = op168 s := by
    evaluateScalar op168
    all_goals try rfl
  have p := one (off := 168) code (by decide +kernel) pc live dec168 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op171 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := 8}, rip := s.rip+5}

theorem single171 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+171) (live : s.ms = none) :
    Path base s [⟨base+171,5,[]⟩] (op171 s) := by
  have h : step ⟨.mov .d (.reg .rcx) (.imm 8), 5⟩ s = op171 s := by
    evaluateScalar op171
    all_goals try rfl
  have p := one (off := 171) code (by decide +kernel) pc live dec171 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op176 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+s.regs.rcx*8+24) 0, rip := s.rip+9}

theorem single176 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+176) (live : s.ms = none) :
    Path base s [⟨base+176,9,[(.write,s.regs.rsp+s.regs.rcx*8+24,8)]⟩] (op176 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, index := some .rcx, scale := .s8, disp := 24}) (.imm 0), 9⟩ s = op176 s := by
    evaluateScalar op176
    all_goals try rfl
  have p := one (off := 176) code (by decide +kernel) pc live dec176 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op185 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rcx-1}, flags := Flags.dec .q s.regs.rcx s.flags, rip := s.rip+3}

theorem single185 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+185) (live : s.ms = none) :
    Path base s [⟨base+185,3,[]⟩] (op185 s) := by
  have h : step ⟨.un .dec .q (.reg .rcx), 3⟩ s = op185 s := by
    evaluateScalar op185
    all_goals try rfl
  have p := one (off := 185) code (by decide +kernel) pc live dec185 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op188 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+(-14)) else {s with rip := s.rip+2#64}

theorem single188 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+188) (live : s.ms = none) :
    Path base s [⟨base+188,2,[]⟩] (op188 s) := by
  have h : step ⟨.jcc .ne (-14), 2⟩ s = op188 s := by
    evaluateScalar op188
    all_goals try rfl
  have p := one (off := 188) code (by decide +kernel) pc live dec188 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op190 (s : Cpu) : Cpu :=
  {s with oracle := s.oracle.draw.2, regs := {s.regs with rax := Value.trunc .d (Value.trunc .d s.regs.rax &&& 307#64)}, flags := Flags.logic .d (Value.trunc .d (Value.trunc .d s.regs.rax &&& 307#64)) s.oracle.draw.1 s.flags, rip := s.rip+5}

theorem single190 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+190) (live : s.ms = none) :
    Path base s [⟨base+190,5,[]⟩] (op190 s) := by
  have h : step ⟨.bin .and .d (.reg .rax) (.imm 307), 5⟩ s = op190 s := by
    evaluateScalar op190
    all_goals try rfl
  have p := one (off := 190) code (by decide +kernel) pc live dec190 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op195 (s : Cpu) : Cpu :=
  s.setRipChecked (s.rip+2#64+5)

theorem single195 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+195) (live : s.ms = none) :
    Path base s [⟨base+195,2,[]⟩] (op195 s) := by
  have h : step ⟨.jmp (.rel 5), 2⟩ s = op195 s := by
    evaluateScalar op195
    all_goals try rfl
  have p := one (off := 195) code (by decide +kernel) pc live dec195 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

def op197 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := 306}, rip := s.rip+5}

theorem single197 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+197) (live : s.ms = none) :
    Path base s [⟨base+197,5,[]⟩] (op197 s) := by
  have h : step ⟨.mov .d (.reg .rax) (.imm 306), 5⟩ s = op197 s := by
    evaluateScalar op197
    all_goals try rfl
  have p := one (off := 197) code (by decide +kernel) pc live dec197 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal,Size.bytes] using p

end Quic.OnFin.X86_64
