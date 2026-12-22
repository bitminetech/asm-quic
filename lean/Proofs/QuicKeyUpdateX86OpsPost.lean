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

theorem dec311 : decode ((x86Image.drop 311).take (width 311)) = some ⟨.lea .q .rdi {base := some .rbx, disp := 1832}, 7⟩ := by
  rw [show ((x86Image.drop 311).take (width 311)) = [0x48,0x8d,0xbb,0x28,0x07,0x00,0x00] by decide +kernel]
  rfl

def op311 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rbx+1832}, rip := s.rip+7#64}

theorem single311 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+311) (live : s.ms = none) :
    Path base s [⟨base+311,7,[]⟩] (op311 s) := by
  have h : step ⟨.lea .q .rdi {base := some .rbx, disp := 1832}, 7⟩ s = op311 s := by
    evaluateScalar op311
    all_goals try rfl
  have p := one (off := 311) code (by decide +kernel) pc live dec311 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec318 : decode ((x86Image.drop 318).take (width 318)) = some ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ := by
  rw [show ((x86Image.drop 318).take (width 318)) = [0x48,0x83,0x7b,0x10,0x00] by decide +kernel]
  rfl

def op318 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (s.mem.readSize .q (s.regs.rbx+16)) 0 s.flags, rip := s.rip+5#64}

theorem single318 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+318) (live : s.ms = none) :
    Path base s [⟨base+318,5,[(.read,s.regs.rbx+16,8)]⟩] (op318 s) := by
  have h : step ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 16}) (.imm 0), 5⟩ s = op318 s := by
    evaluateScalar op318
    all_goals try rfl
  have p := one (off := 318) code (by decide +kernel) pc live dec318 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec323 : decode ((x86Image.drop 323).take (width 323)) = some ⟨.jcc .e 4, 2⟩ := by
  rw [show ((x86Image.drop 323).take (width 323)) = [0x74,0x04] by decide +kernel]
  rfl

def op323 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+2#64+4) else {s with rip := s.rip+2#64}

theorem single323 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+323) (live : s.ms = none) :
    Path base s [⟨base+323,2,[]⟩] (op323 s) := by
  have h : step ⟨.jcc .e 4, 2⟩ s = op323 s := by
    evaluateScalar op323
    all_goals try rfl
  have p := one (off := 323) code (by decide +kernel) pc live dec323 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec325 : decode ((x86Image.drop 325).take (width 325)) = some ⟨.bin .add .q (.reg .rdi) (.imm 32), 4⟩ := by
  rw [show ((x86Image.drop 325).take (width 325)) = [0x48,0x83,0xc7,0x20] by decide +kernel]
  rfl

def op325 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.rdi+32}, flags := Flags.add .q s.regs.rdi 32 s.flags, rip := s.rip+4#64}

theorem single325 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+325) (live : s.ms = none) :
    Path base s [⟨base+325,4,[]⟩] (op325 s) := by
  have h : step ⟨.bin .add .q (.reg .rdi) (.imm 32), 4⟩ s = op325 s := by
    evaluateScalar op325
    all_goals try rfl
  have p := one (off := 325) code (by decide +kernel) pc live dec325 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec329 : decode ((x86Image.drop 329).take (width 329)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 352}), 8⟩ := by
  rw [show ((x86Image.drop 329).take (width 329)) = [0x49,0x8b,0x84,0x24,0x60,0x01,0x00,0x00] by decide +kernel]
  rfl

def op329 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r12+352)}, rip := s.rip+8#64}

theorem single329 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+329) (live : s.ms = none) :
    Path base s [⟨base+329,8,[(.read,s.regs.r12+352,8)]⟩] (op329 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .r12, disp := 352}), 8⟩ s = op329 s := by
    evaluateScalar op329
    all_goals try rfl
  have p := one (off := 329) code (by decide +kernel) pc live dec329 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec337 : decode ((x86Image.drop 337).take (width 337)) = some ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 360}), 8⟩ := by
  rw [show ((x86Image.drop 337).take (width 337)) = [0x49,0x8b,0x8c,0x24,0x68,0x01,0x00,0x00] by decide +kernel]
  rfl

def op337 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.r12+360)}, rip := s.rip+8#64}

theorem single337 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+337) (live : s.ms = none) :
    Path base s [⟨base+337,8,[(.read,s.regs.r12+360,8)]⟩] (op337 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .r12, disp := 360}), 8⟩ s = op337 s := by
    evaluateScalar op337
    all_goals try rfl
  have p := one (off := 337) code (by decide +kernel) pc live dec337 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec345 : decode ((x86Image.drop 345).take (width 345)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ := by
  rw [show ((x86Image.drop 345).take (width 345)) = [0x48,0x89,0x44,0x24,0x20] by decide +kernel]
  rfl

def op345 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+32) (s.regs.rax), rip := s.rip+5#64}

theorem single345 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+345) (live : s.ms = none) :
    Path base s [⟨base+345,5,[(.write,s.regs.rsp+32,8)]⟩] (op345 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.reg .rax), 5⟩ s = op345 s := by
    evaluateScalar op345
    all_goals try rfl
  have p := one (off := 345) code (by decide +kernel) pc live dec345 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec350 : decode ((x86Image.drop 350).take (width 350)) = some ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩ := by
  rw [show ((x86Image.drop 350).take (width 350)) = [0x48,0x89,0x4c,0x24,0x28] by decide +kernel]
  rfl

def op350 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rsp+40) (s.regs.rcx), rip := s.rip+5#64}

theorem single350 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+350) (live : s.ms = none) :
    Path base s [⟨base+350,5,[(.write,s.regs.rsp+40,8)]⟩] (op350 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.reg .rcx), 5⟩ s = op350 s := by
    evaluateScalar op350
    all_goals try rfl
  have p := one (off := 350) code (by decide +kernel) pc live dec350 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec355 : decode ((x86Image.drop 355).take (width 355)) = some ⟨.lea .q .rsi {base := some .r12, disp := 320}, 8⟩ := by
  rw [show ((x86Image.drop 355).take (width 355)) = [0x49,0x8d,0xb4,0x24,0x40,0x01,0x00,0x00] by decide +kernel]
  rfl

def op355 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r12+320}, rip := s.rip+8#64}

theorem single355 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+355) (live : s.ms = none) :
    Path base s [⟨base+355,8,[]⟩] (op355 s) := by
  have h : step ⟨.lea .q .rsi {base := some .r12, disp := 320}, 8⟩ s = op355 s := by
    evaluateScalar op355
    all_goals try rfl
  have p := one (off := 355) code (by decide +kernel) pc live dec355 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec363 : decode ((x86Image.drop 363).take (width 363)) = some ⟨.call (.rel (-18592)), 5⟩ := by
  rw [show ((x86Image.drop 363).take (width 363)) = [0xe8,0x60,0xb7,0xff,0xff] by decide +kernel]
  rfl

theorem dec368 : decode ((x86Image.drop 368).take (width 368)) = some ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ := by
  rw [show ((x86Image.drop 368).take (width 368)) = [0x48,0x8b,0x44,0x24,0x20] by decide +kernel]
  rfl

def op368 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+32)}, rip := s.rip+5#64}

theorem single368 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+368) (live : s.ms = none) :
    Path base s [⟨base+368,5,[(.read,s.regs.rsp+32,8)]⟩] (op368 s) := by
  have h : step ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ s = op368 s := by
    evaluateScalar op368
    all_goals try rfl
  have p := one (off := 368) code (by decide +kernel) pc live dec368 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec373 : decode ((x86Image.drop 373).take (width 373)) = some ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 40}), 5⟩ := by
  rw [show ((x86Image.drop 373).take (width 373)) = [0x48,0x8b,0x4c,0x24,0x28] by decide +kernel]
  rfl

def op373 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rsp+40)}, rip := s.rip+5#64}

theorem single373 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+373) (live : s.ms = none) :
    Path base s [⟨base+373,5,[(.read,s.regs.rsp+40,8)]⟩] (op373 s) := by
  have h : step ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 40}), 5⟩ s = op373 s := by
    evaluateScalar op373
    all_goals try rfl
  have p := one (off := 373) code (by decide +kernel) pc live dec373 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec378 : decode ((x86Image.drop 378).take (width 378)) = some ⟨.mov .q (.mem {base := some .r12, disp := 352}) (.reg .rax), 8⟩ := by
  rw [show ((x86Image.drop 378).take (width 378)) = [0x49,0x89,0x84,0x24,0x60,0x01,0x00,0x00] by decide +kernel]
  rfl

def op378 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+352) (s.regs.rax), rip := s.rip+8#64}

theorem single378 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+378) (live : s.ms = none) :
    Path base s [⟨base+378,8,[(.write,s.regs.r12+352,8)]⟩] (op378 s) := by
  have h : step ⟨.mov .q (.mem {base := some .r12, disp := 352}) (.reg .rax), 8⟩ s = op378 s := by
    evaluateScalar op378
    all_goals try rfl
  have p := one (off := 378) code (by decide +kernel) pc live dec378 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec386 : decode ((x86Image.drop 386).take (width 386)) = some ⟨.mov .q (.mem {base := some .r12, disp := 360}) (.reg .rcx), 8⟩ := by
  rw [show ((x86Image.drop 386).take (width 386)) = [0x49,0x89,0x8c,0x24,0x68,0x01,0x00,0x00] by decide +kernel]
  rfl

def op386 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.r12+360) (s.regs.rcx), rip := s.rip+8#64}

theorem single386 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+386) (live : s.ms = none) :
    Path base s [⟨base+386,8,[(.write,s.regs.r12+360,8)]⟩] (op386 s) := by
  have h : step ⟨.mov .q (.mem {base := some .r12, disp := 360}) (.reg .rcx), 8⟩ s = op386 s := by
    evaluateScalar op386
    all_goals try rfl
  have p := one (off := 386) code (by decide +kernel) pc live dec386 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec394 : decode ((x86Image.drop 394).take (width 394)) = some ⟨.call (.rel (-527)), 5⟩ := by
  rw [show ((x86Image.drop 394).take (width 394)) = [0xe8,0xf1,0xfd,0xff,0xff] by decide +kernel]
  rfl

theorem dec399 : decode ((x86Image.drop 399).take (width 399)) = some ⟨.bin .xor .q (.mem {base := some .rbx, disp := 1992}) (.imm 1), 8⟩ := by
  rw [show ((x86Image.drop 399).take (width 399)) = [0x48,0x83,0xb3,0xc8,0x07,0x00,0x00,0x01] by decide +kernel]
  rfl

def op399 (s : Cpu) : Cpu :=
  {s.undefBit.2 with mem := s.mem.writeSize .q (s.regs.rbx+1992) (s.mem.readSize .q (s.regs.rbx+1992) ^^^ 1), flags := Flags.logic .q (s.mem.readSize .q (s.regs.rbx+1992) ^^^ 1) s.undefBit.1 s.flags, rip := s.rip+8#64}

theorem single399 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+399) (live : s.ms = none) :
    Path base s [⟨base+399,8,[(.read,s.regs.rbx+1992,8),(.write,s.regs.rbx+1992,8)]⟩] (op399 s) := by
  have h : step ⟨.bin .xor .q (.mem {base := some .rbx, disp := 1992}) (.imm 1), 8⟩ s = op399 s := by
    evaluateScalar op399
    all_goals try rfl
  have p := one (off := 399) code (by decide +kernel) pc live dec399 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec407 : decode ((x86Image.drop 407).take (width 407)) = some ⟨.mov .q (.mem {base := some .rbx, disp := 2016}) (.imm 0), 11⟩ := by
  rw [show ((x86Image.drop 407).take (width 407)) = [0x48,0xc7,0x83,0xe0,0x07,0x00,0x00,0x00,0x00,0x00,0x00] by decide +kernel]
  rfl

def op407 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2016) (0), rip := s.rip+11#64}

theorem single407 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+407) (live : s.ms = none) :
    Path base s [⟨base+407,11,[(.write,s.regs.rbx+2016,8)]⟩] (op407 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rbx, disp := 2016}) (.imm 0), 11⟩ s = op407 s := by
    evaluateScalar op407
    all_goals try rfl
  have p := one (off := 407) code (by decide +kernel) pc live dec407 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

theorem dec418 : decode ((x86Image.drop 418).take (width 418)) = some ⟨.mov .q (.mem {base := some .rbx, disp := 2000}) (.imm (-1)), 11⟩ := by
  rw [show ((x86Image.drop 418).take (width 418)) = [0x48,0xc7,0x83,0xd0,0x07,0x00,0x00,0xff,0xff,0xff,0xff] by decide +kernel]
  rfl

def op418 (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q (s.regs.rbx+2000) ((-1)), rip := s.rip+11#64}

theorem single418 (code : readsImage s.mem.read base x86Image)
    (pc : s.rip = base+418) (live : s.ms = none) :
    Path base s [⟨base+418,11,[(.write,s.regs.rbx+2000,8)]⟩] (op418 s) := by
  have h : step ⟨.mov .q (.mem {base := some .rbx, disp := 2000}) (.imm (-1)), 11⟩ s = op418 s := by
    evaluateScalar op418
    all_goals try rfl
  have p := one (off := 418) code (by decide +kernel) pc live dec418 h
  simpa [observe,Ea.addr,Ea.offset,Regs.get,pc,Scale.toVal] using p

end Quic.KeyUpdate.X86_64
