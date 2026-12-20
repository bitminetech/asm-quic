import Proofs.QuicOnClientHelloX86KeyHeader

namespace Quic.OnClientHello.X86_64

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

def inst2021 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rcx := s.regs.rax+s.regs.rdx},rip := s.rip+4}

theorem at_inst2021 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2021) :
    Path engine os.profile a.b [observe s ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩] s (inst2021 s) := by
  apply wrapperAt e.geometry (size os _) 2021 ⟨.lea .q .rcx {base := some .rax, index := some .rdx}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2021
  all_goals try rfl

def inst2025 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rcx (s.mem.readSize .q (s.regs.rsp+16)) s.flags,rip := s.rip+5}

theorem at_inst2025 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2025) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩] s (inst2025 s) := by
  apply wrapperAt e.geometry (size os _) 2025 ⟨.bin .cmp .q (.reg .rcx) (.mem {base := some .rsp, disp := 16}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2025
  all_goals try rfl

def inst2030 (s : Cpu) : Cpu :=
  if Cc.a.eval s.flags then s.setRipChecked (s.rip+6+428) else {s with rip := s.rip+6}

theorem at_inst2030 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 2030) :
    Path engine os.profile a.b [observe s ⟨.jcc .a 428, 6⟩] s (inst2030 s) := by
  apply wrapperAt e.geometry (size os _) 2030 ⟨.jcc .a 428, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst2030
  all_goals try rfl

end Quic.OnClientHello.X86_64
