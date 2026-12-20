import Proofs.QuicOnClientHelloX86OctetDecodeWord

namespace Quic.OnClientHello.X86_64.Octet

open X86
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 30000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}

def reload40 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q s.regs.rax s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_reload40 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 40)) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] s (reload40 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 40) ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar reload40
  all_goals try rfl

def checkDisplacement : ByteField → Int
  | .session => 2235
  | .methods => 1878
  | .method => 1790
  | .versions => 1259

def reload43 (s : Cpu) : Cpu :=
  {s with rip := s.rip+6}

theorem at_reload43 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 43)) (skip : Cc.ne.eval s.flags = false) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne (checkDisplacement k), 6⟩] s (reload43 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 43) ⟨.jcc .ne (checkDisplacement k), 6⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar reload43
  all_goals try rfl

def reload49 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+56)},rip := s.rip+5}

theorem at_reload49 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 49)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩] s (reload49 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 49) ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 56}), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar reload49
  all_goals try rfl

def reload54 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.regs.rax+1},flags := Flags.add .q s.regs.rax 1 s.flags,rip := s.rip+4}

theorem at_reload54 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 54)) :
    Path engine os.profile a.b [observe s ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩] s (reload54 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 54) ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar reload54
  all_goals try rfl

def reload58 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdx := s.mem.readSize .q (s.regs.rsp+48)},rip := s.rip+5}

theorem at_reload58 (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + BitVec.ofNat 64 (wordOffset k + 58)) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩] s (reload58 s) := by
  apply wrapperAt e.geometry (size os _) (wordOffset k + 58) ⟨.mov .q (.reg .rdx) (.mem {base := some .rsp, disp := 48}), 5⟩
    (by cases k <;> decide) (Framed.text e f).wrapper pc live (by cases k <;> decide +kernel) _ (.nil _)
  evaluateScalar reload58
  all_goals try rfl

end Quic.OnClientHello.X86_64.Octet
