import Proofs.QuicKeyUpdateX86Scalar

namespace Quic.KeyUpdate.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {base : Val} {s t u : Cpu} {a : Val}




set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

theorem dec171 : decode ((x86Image.drop 171).take (width 171)) = some ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ := by
  rw [show ((x86Image.drop 171).take (width 171)) = [0x45,0x31,0xed] by decide +kernel]
  rfl

def op171 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r13 := 0}, flags := Flags.logic .d (0) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single171 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+171) (live : s.ms = none) :
    Path base s [⟨base+171,3,[]⟩] (op171 s) := by
  have h : step ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩ s = op171 s := by
    evaluateScalar op171
    all_goals try rfl
  have p := one (off := 171) code (by decide +kernel) pc live dec171 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec174 : decode ((x86Image.drop 174).take (width 174)) = some ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ := by
  rw [show ((x86Image.drop 174).take (width 174)) = [0x4c,0x89,0xe8] by decide +kernel]
  rfl

def op174 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.r13}, rip := s.rip+3#64}

theorem single174 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+174) (live : s.ms = none) :
    Path base s [⟨base+174,3,[]⟩] (op174 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩ s = op174 s := by
    evaluateScalar op174
    all_goals try rfl
  have p := one (off := 174) code (by decide +kernel) pc live dec174 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec177 : decode ((x86Image.drop 177).take (width 177)) = some ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩ := by
  rw [show ((x86Image.drop 177).take (width 177)) = [0x48,0xc1,0xe0,0x05] by decide +kernel]
  rfl

def op177 (s : Cpu) : Cpu :=
  {s.undefBit.2.undefBit.2.undefBit.2 with regs := {s.regs with rax := s.regs.rax <<< 5}, flags := Flags.shiftFlags .shl .q s.regs.rax (s.regs.rax <<< 5) 5 s.undefBit.1 s.undefBit.2.undefBit.1 s.undefBit.2.undefBit.2.undefBit.1 s.flags, rip := s.rip+4#64}

theorem single177 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+177) (live : s.ms = none) :
    Path base s [⟨base+177,4,[]⟩] (op177 s) := by
  have h : step ⟨.shift .shl .q (.reg .rax) (.imm8 5), 4⟩ s = op177 s := by
    evaluateScalar op177
    all_goals try rfl
  have p := one (off := 177) code (by decide +kernel) pc live dec177 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec181 : decode ((x86Image.drop 181).take (width 181)) = some ⟨.lea .q .rax {base := some .rbx, index := some .rax, disp := 1832}, 8⟩ := by
  rw [show ((x86Image.drop 181).take (width 181)) = [0x48,0x8d,0x84,0x03,0x28,0x07,0x00,0x00] by decide +kernel]
  rfl

def op181 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rbx+s.regs.rax+1832}, rip := s.rip+8#64}

theorem single181 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+181) (live : s.ms = none) :
    Path base s [⟨base+181,8,[]⟩] (op181 s) := by
  have h : step ⟨.lea .q .rax {base := some .rbx, index := some .rax, disp := 1832}, 8⟩ s = op181 s := by
    evaluateScalar op181
    all_goals try rfl
  have p := one (off := 181) code (by decide +kernel) pc live dec181 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec189 : decode ((x86Image.drop 189).take (width 189)) = some ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ := by
  rw [show ((x86Image.drop 189).take (width 189)) = [0x48,0x89,0x04,0x24] by decide +kernel]
  rfl

def op189 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp) (s.regs.rax), rip := s.rip+4#64}

theorem single189 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+189) (live : s.ms = none) :
    Path base s [⟨base+189,4,[(.write,s.regs.rsp,8)]⟩] (op189 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp}) (.reg .rax), 4⟩ s = op189 s := by
    evaluateScalar op189
    all_goals try rfl
  have p := one (off := 189) code (by decide +kernel) pc live dec189 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec193 : decode ((x86Image.drop 193).take (width 193)) = some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ := by
  rw [show ((x86Image.drop 193).take (width 193)) = [0x48,0x89,0xc7] by decide +kernel]
  rfl

def op193 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rax}, rip := s.rip+3#64}

theorem single193 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+193) (live : s.ms = none) :
    Path base s [⟨base+193,3,[]⟩] (op193 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩ s = op193 s := by
    evaluateScalar op193
    all_goals try rfl
  have p := one (off := 193) code (by decide +kernel) pc live dec193 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec196 : decode ((x86Image.drop 196).take (width 196)) = some ⟨.lea .q .rsi {ripRel := true, disp := 17780}, 7⟩ := by
  rw [show ((x86Image.drop 196).take (width 196)) = [0x48,0x8d,0x35,0x74,0x45,0x00,0x00] by decide +kernel]
  rfl

def op196 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.rip+7+17780}, rip := s.rip+7#64}

theorem single196 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+196) (live : s.ms = none) :
    Path base s [⟨base+196,7,[]⟩] (op196 s) := by
  have h : step ⟨.lea .q .rsi {ripRel := true, disp := 17780}, 7⟩ s = op196 s := by
    evaluateScalar op196
    all_goals try rfl
  have p := one (off := 196) code (by decide +kernel) pc live dec196 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec203 : decode ((x86Image.drop 203).take (width 203)) = some ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ := by
  rw [show ((x86Image.drop 203).take (width 203)) = [0xba,0x07,0x00,0x00,0x00] by decide +kernel]
  rfl

def op203 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 7}, rip := s.rip+5#64}

theorem single203 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+203) (live : s.ms = none) :
    Path base s [⟨base+203,5,[]⟩] (op203 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 7), 5⟩ s = op203 s := by
    evaluateScalar op203
    all_goals try rfl
  have p := one (off := 203) code (by decide +kernel) pc live dec203 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec208 : decode ((x86Image.drop 208).take (width 208)) = some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ := by
  rw [show ((x86Image.drop 208).take (width 208)) = [0x31,0xc9] by decide +kernel]
  rfl

def op208 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := 0}, flags := Flags.logic .d (0) s.undefBit.1 s.flags, rip := s.rip+2#64}

theorem single208 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+208) (live : s.ms = none) :
    Path base s [⟨base+208,2,[]⟩] (op208 s) := by
  have h : step ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩ s = op208 s := by
    evaluateScalar op208
    all_goals try rfl
  have p := one (off := 208) code (by decide +kernel) pc live dec208 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec210 : decode ((x86Image.drop 210).take (width 210)) = some ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ := by
  rw [show ((x86Image.drop 210).take (width 210)) = [0x45,0x31,0xc0] by decide +kernel]
  rfl

def op210 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with r8 := 0}, flags := Flags.logic .d (0) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single210 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+210) (live : s.ms = none) :
    Path base s [⟨base+210,3,[]⟩] (op210 s) := by
  have h : step ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩ s = op210 s := by
    evaluateScalar op210
    all_goals try rfl
  have p := one (off := 210) code (by decide +kernel) pc live dec210 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec213 : decode ((x86Image.drop 213).take (width 213)) = some ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ := by
  rw [show ((x86Image.drop 213).take (width 213)) = [0x41,0xb9,0x20,0x00,0x00,0x00] by decide +kernel]
  rfl

def op213 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r9 := 32}, rip := s.rip+6#64}

theorem single213 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+213) (live : s.ms = none) :
    Path base s [⟨base+213,6,[]⟩] (op213 s) := by
  have h : step ⟨.mov .d (.reg .r9) (.imm 32), 6⟩ s = op213 s := by
    evaluateScalar op213
    all_goals try rfl
  have p := one (off := 213) code (by decide +kernel) pc live dec213 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec219 : decode ((x86Image.drop 219).take (width 219)) = some ⟨.lea .q .r10 {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show ((x86Image.drop 219).take (width 219)) = [0x4c,0x8d,0x54,0x24,0x20] by decide +kernel]
  rfl

def op219 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r10 := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single219 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+219) (live : s.ms = none) :
    Path base s [⟨base+219,5,[]⟩] (op219 s) := by
  have h : step ⟨.lea .q .r10 {base := some .rsp, disp := 32}, 5⟩ s = op219 s := by
    evaluateScalar op219
    all_goals try rfl
  have p := one (off := 219) code (by decide +kernel) pc live dec219 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec224 : decode ((x86Image.drop 224).take (width 224)) = some ⟨.call (.rel (-18997)), 5⟩ := by
  rw [show ((x86Image.drop 224).take (width 224)) = [0xe8,0xcb,0xb5,0xff,0xff] by decide +kernel]
  rfl

theorem dec229 : decode ((x86Image.drop 229).take (width 229)) = some ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ := by
  rw [show ((x86Image.drop 229).take (width 229)) = [0x48,0x8b,0x3c,0x24] by decide +kernel]
  rfl

def op229 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp)}, rip := s.rip+4#64}

theorem single229 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+229) (live : s.ms = none) :
    Path base s [⟨base+229,4,[(.read,s.regs.rsp,8)]⟩] (op229 s) := by
  have h : step ⟨.mov .q (.reg .rdi) (.mem {base := some .rsp}), 4⟩ s = op229 s := by
    evaluateScalar op229
    all_goals try rfl
  have p := one (off := 229) code (by decide +kernel) pc live dec229 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec233 : decode ((x86Image.drop 233).take (width 233)) = some ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ := by
  rw [show ((x86Image.drop 233).take (width 233)) = [0x48,0x8d,0x74,0x24,0x20] by decide +kernel]
  rfl

def op233 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.rsp+32}, rip := s.rip+5#64}

theorem single233 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+233) (live : s.ms = none) :
    Path base s [⟨base+233,5,[]⟩] (op233 s) := by
  have h : step ⟨.lea .q .rsi {base := some .rsp, disp := 32}, 5⟩ s = op233 s := by
    evaluateScalar op233
    all_goals try rfl
  have p := one (off := 233) code (by decide +kernel) pc live dec233 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec238 : decode ((x86Image.drop 238).take (width 238)) = some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ := by
  rw [show ((x86Image.drop 238).take (width 238)) = [0xba,0x20,0x00,0x00,0x00] by decide +kernel]
  rfl

def op238 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := 32}, rip := s.rip+5#64}

theorem single238 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+238) (live : s.ms = none) :
    Path base s [⟨base+238,5,[]⟩] (op238 s) := by
  have h : step ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩ s = op238 s := by
    evaluateScalar op238
    all_goals try rfl
  have p := one (off := 238) code (by decide +kernel) pc live dec238 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec243 : decode ((x86Image.drop 243).take (width 243)) = some ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ := by
  rw [show ((x86Image.drop 243).take (width 243)) = [0x48,0x89,0xf9] by decide +kernel]
  rfl

def op243 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi}, rip := s.rip+3#64}

theorem single243 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+243) (live : s.ms = none) :
    Path base s [⟨base+243,3,[]⟩] (op243 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.reg .rdi), 3⟩ s = op243 s := by
    evaluateScalar op243
    all_goals try rfl
  have p := one (off := 243) code (by decide +kernel) pc live dec243 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec246 : decode ((x86Image.drop 246).take (width 246)) = some ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ := by
  rw [show ((x86Image.drop 246).take (width 246)) = [0x48,0x09,0xf1] by decide +kernel]
  rfl

def op246 (s : Cpu) : Cpu :=
  {s.undefBit.2 with regs := {s.regs with rcx := s.regs.rcx ||| s.regs.rsi}, flags := Flags.logic .q (s.regs.rcx ||| s.regs.rsi) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single246 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+246) (live : s.ms = none) :
    Path base s [⟨base+246,3,[]⟩] (op246 s) := by
  have h : step ⟨.bin .or .q (.reg .rcx) (.reg .rsi), 3⟩ s = op246 s := by
    evaluateScalar op246
    all_goals try rfl
  have p := one (off := 246) code (by decide +kernel) pc live dec246 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec249 : decode ((x86Image.drop 249).take (width 249)) = some ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ := by
  rw [show ((x86Image.drop 249).take (width 249)) = [0xf6,0xc1,0x07] by decide +kernel]
  rfl

def op249 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .b (s.regs.rcx &&& 7) s.undefBit.1 s.flags, rip := s.rip+3#64}

theorem single249 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+249) (live : s.ms = none) :
    Path base s [⟨base+249,3,[]⟩] (op249 s) := by
  have h : step ⟨.bin .test .b (.reg .rcx) (.imm 7), 3⟩ s = op249 s := by
    evaluateScalar op249
    all_goals try rfl
  have p := one (off := 249) code (by decide +kernel) pc live dec249 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec252 : decode ((x86Image.drop 252).take (width 252)) = some ⟨.jcc .ne 36, 2⟩ := by
  rw [show ((x86Image.drop 252).take (width 252)) = [0x75,0x24] by decide +kernel]
  rfl

def op252 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+2#64+36) else {s with rip := s.rip+2#64}

theorem single252 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+252) (live : s.ms = none) :
    Path base s [⟨base+252,2,[]⟩] (op252 s) := by
  have h : step ⟨.jcc .ne 36, 2⟩ s = op252 s := by
    evaluateScalar op252
    all_goals try rfl
  have p := one (off := 252) code (by decide +kernel) pc live dec252 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec254 : decode ((x86Image.drop 254).take (width 254)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩ := by
  rw [show ((x86Image.drop 254).take (width 254)) = [0x48,0x89,0x54,0x24,0x40] by decide +kernel]
  rfl

def op254 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+64) (s.regs.rdx), rip := s.rip+5#64}

theorem single254 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+254) (live : s.ms = none) :
    Path base s [⟨base+254,5,[(.write,s.regs.rsp+64,8)]⟩] (op254 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.reg .rdx), 5⟩ s = op254 s := by
    evaluateScalar op254
    all_goals try rfl
  have p := one (off := 254) code (by decide +kernel) pc live dec254 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec259 : decode ((x86Image.drop 259).take (width 259)) = some ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ := by
  rw [show ((x86Image.drop 259).take (width 259)) = [0x48,0x8d,0x0c,0x17] by decide +kernel]
  rfl

def op259 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rdi+s.regs.rdx}, rip := s.rip+4#64}

theorem single259 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+259) (live : s.ms = none) :
    Path base s [⟨base+259,4,[]⟩] (op259 s) := by
  have h : step ⟨.lea .q .rcx {base := some .rdi, index := some .rdx}, 4⟩ s = op259 s := by
    evaluateScalar op259
    all_goals try rfl
  have p := one (off := 259) code (by decide +kernel) pc live dec259 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec263 : decode ((x86Image.drop 263).take (width 263)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩ := by
  rw [show ((x86Image.drop 263).take (width 263)) = [0x48,0x89,0x4c,0x24,0x48] by decide +kernel]
  rfl

def op263 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+72) (s.regs.rcx), rip := s.rip+5#64}

theorem single263 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+263) (live : s.ms = none) :
    Path base s [⟨base+263,5,[(.write,s.regs.rsp+72,8)]⟩] (op263 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 72}) (.reg .rcx), 5⟩ s = op263 s := by
    evaluateScalar op263
    all_goals try rfl
  have p := one (off := 263) code (by decide +kernel) pc live dec263 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec268 : decode ((x86Image.drop 268).take (width 268)) = some ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩ := by
  rw [show ((x86Image.drop 268).take (width 268)) = [0x48,0x8d,0x54,0x24,0x40] by decide +kernel]
  rfl

def op268 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.regs.rsp+64}, rip := s.rip+5#64}

theorem single268 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+268) (live : s.ms = none) :
    Path base s [⟨base+268,5,[]⟩] (op268 s) := by
  have h : step ⟨.lea .q .rdx {base := some .rsp, disp := 64}, 5⟩ s = op268 s := by
    evaluateScalar op268
    all_goals try rfl
  have p := one (off := 268) code (by decide +kernel) pc live dec268 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec273 : decode ((x86Image.drop 273).take (width 273)) = some ⟨.call (.rel (-21270)), 5⟩ := by
  rw [show ((x86Image.drop 273).take (width 273)) = [0xe8,0xea,0xac,0xff,0xff] by decide +kernel]
  rfl

theorem dec278 : decode ((x86Image.drop 278).take (width 278)) = some ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ := by
  rw [show ((x86Image.drop 278).take (width 278)) = [0x48,0x8b,0x54,0x24,0x40] by decide +kernel]
  rfl

def op278 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+64)}, rip := s.rip+5#64}

theorem single278 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+278) (live : s.ms = none) :
    Path base s [⟨base+278,5,[(.read,s.regs.rsp+64,8)]⟩] (op278 s) := by
  have h : step ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 64}), 5⟩ s = op278 s := by
    evaluateScalar op278
    all_goals try rfl
  have p := one (off := 278) code (by decide +kernel) pc live dec278 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec283 : decode ((x86Image.drop 283).take (width 283)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩ := by
  rw [show ((x86Image.drop 283).take (width 283)) = [0x48,0x8b,0x44,0x24,0x48] by decide +kernel]
  rfl

def op283 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+72)}, rip := s.rip+5#64}

theorem single283 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+283) (live : s.ms = none) :
    Path base s [⟨base+283,5,[(.read,s.regs.rsp+72,8)]⟩] (op283 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 72}), 5⟩ s = op283 s := by
    evaluateScalar op283
    all_goals try rfl
  have p := one (off := 283) code (by decide +kernel) pc live dec283 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec288 : decode ((x86Image.drop 288).take (width 288)) = some ⟨.jmp (.rel 8), 2⟩ := by
  rw [show ((x86Image.drop 288).take (width 288)) = [0xeb,0x08] by decide +kernel]
  rfl

def op288 (s : Cpu) : Cpu :=
  {s with rip := s.rip+2#64+8#64}

theorem single288 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+288) (live : s.ms = none) (valid : canonical (s.rip+2#64+8#64) = true) :
    Path base s [⟨base+288,2,[]⟩] (op288 s) := by
  have h : step ⟨.jmp (.rel 8), 2⟩ s = op288 s := by
    clear pc
    evaluateScalar op288
    all_goals try rfl
  have p := one (off := 288) code (by decide +kernel) pc live dec288 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec298 : decode ((x86Image.drop 298).take (width 298)) = some ⟨.un .inc .q (.reg .r13), 3⟩ := by
  rw [show ((x86Image.drop 298).take (width 298)) = [0x49,0xff,0xc5] by decide +kernel]
  rfl

def op298 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.r13+1}, flags := Flags.inc .q s.regs.r13 s.flags, rip := s.rip+3#64}

theorem single298 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+298) (live : s.ms = none) :
    Path base s [⟨base+298,3,[]⟩] (op298 s) := by
  have h : step ⟨.un .inc .q (.reg .r13), 3⟩ s = op298 s := by
    evaluateScalar op298
    all_goals try rfl
  have p := one (off := 298) code (by decide +kernel) pc live dec298 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec301 : decode ((x86Image.drop 301).take (width 301)) = some ⟨.bin .cmp .q (.reg .r13) (.imm 2), 4⟩ := by
  rw [show ((x86Image.drop 301).take (width 301)) = [0x49,0x83,0xfd,0x02] by decide +kernel]
  rfl

def op301 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.regs.r13) 2 s.flags, rip := s.rip+4#64}

theorem single301 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+301) (live : s.ms = none) :
    Path base s [⟨base+301,4,[]⟩] (op301 s) := by
  have h : step ⟨.bin .cmp .q (.reg .r13) (.imm 2), 4⟩ s = op301 s := by
    evaluateScalar op301
    all_goals try rfl
  have p := one (off := 301) code (by decide +kernel) pc live dec301 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec305 : decode ((x86Image.drop 305).take (width 305)) = some ⟨.jcc .b (-137), 6⟩ := by
  rw [show ((x86Image.drop 305).take (width 305)) = [0x0f,0x82,0x77,0xff,0xff,0xff] by decide +kernel]
  rfl

def op305 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6#64+(-137)) else {s with rip := s.rip+6#64}

theorem single305 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+305) (live : s.ms = none) :
    Path base s [⟨base+305,6,[]⟩] (op305 s) := by
  have h : step ⟨.jcc .b (-137), 6⟩ s = op305 s := by
    evaluateScalar op305
    all_goals try rfl
  have p := one (off := 305) code (by decide +kernel) pc live dec305 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.KeyUpdate.X86_64
