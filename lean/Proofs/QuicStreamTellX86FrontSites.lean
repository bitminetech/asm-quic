import Proofs.QuicStreamTellX86ReceiveEntry

namespace Quic.StreamTell.X86_64

open X86
open Quic.Baseline Quic.StreamTell.Registered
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

def inst220 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rbp+304)},rip := s.rip+7}

theorem at_inst220 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 220) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .r12) (.mem {base := some .rbp, disp := 304}), 7⟩] s (inst220 s) := by
  apply wrapperAt e.geometry (size os _) 220 ⟨.mov .q (.reg .r12) (.mem {base := some .rbp, disp := 304}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst220
  all_goals try rfl

def inst227 (s : Cpu) : Cpu :=
  {s.undefBit.2 with flags := Flags.logic .q (s.regs.r12 &&& s.regs.r12) s.undefBit.1 s.flags,rip := s.rip+3}

theorem at_inst227 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 227) :
    Path engine os.profile a.b [observe s ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩] s (inst227 s) := by
  apply wrapperAt e.geometry (size os _) 227 ⟨.bin .test .q (.reg .r12) (.reg .r12), 3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst227
  all_goals try rfl

def inst230 (s : Cpu) : Cpu :=
  if Cc.e.eval s.flags then s.setRipChecked (s.rip+6+289) else {s with rip := s.rip+6}

theorem at_inst230 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 230) :
    Path engine os.profile a.b [observe s ⟨.jcc .e 289, 6⟩] s (inst230 s) := by
  apply wrapperAt e.geometry (size os _) 230 ⟨.jcc .e 289, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst230
  all_goals try rfl

def inst236 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with r13 := s.regs.r15+s.regs.r12},rip := s.rip+4}

theorem at_inst236 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 236) :
    Path engine os.profile a.b [observe s ⟨.lea .q .r13 {base := some .r15, index := some .r12}, 4⟩] s (inst236 s) := by
  apply wrapperAt e.geometry (size os _) 236 ⟨.lea .q .r13 {base := some .r15, index := some .r12}, 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst236
  all_goals try rfl

def inst240 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.r13+8)},rip := s.rip+4}

theorem at_inst240 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 240) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 8}), 4⟩] s (inst240 s) := by
  apply wrapperAt e.geometry (size os _) 240 ⟨.mov .q (.reg .rax) (.mem {base := some .r13, disp := 8}), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst240
  all_goals try rfl

def inst244 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax (s.mem.readSize .q (s.regs.rbp+312)) s.flags,rip := s.rip+7}

theorem at_inst244 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 244) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp, disp := 312}), 7⟩] s (inst244 s) := by
  apply wrapperAt e.geometry (size os _) 244 ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp, disp := 312}), 7⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst244
  all_goals try rfl

def inst251 (s : Cpu) : Cpu :=
  if Cc.ne.eval s.flags then s.setRipChecked (s.rip+6+268) else {s with rip := s.rip+6}

theorem at_inst251 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 251) :
    Path engine os.profile a.b [observe s ⟨.jcc .ne 268, 6⟩] s (inst251 s) := by
  apply wrapperAt e.geometry (size os _) 251 ⟨.jcc .ne 268, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst251
  all_goals try rfl

end Quic.StreamTell.X86_64
