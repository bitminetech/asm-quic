import Proofs.QuicStreamTellX86QueryRoom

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

def inst91 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst91 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 91) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩] s (inst91 s) := by
  apply wrapperAt e.geometry (size os _) 91 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst91
  all_goals try rfl

def inst96 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 40 s.flags,rip := s.rip+4}

theorem at_inst96 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 96) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 40), 4⟩] s (inst96 s) := by
  apply wrapperAt e.geometry (size os _) 96 ⟨.bin .cmp .q (.reg .rax) (.imm 40), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst96
  all_goals try rfl

def inst100 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+1019) else {s with rip := s.rip+6}

theorem at_inst100 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 100) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 1019, 6⟩] s (inst100 s) := by
  apply wrapperAt e.geometry (size os _) 100 ⟨.jcc .b 1019, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst100
  all_goals try rfl

def inst275 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst275 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 275) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩] s (inst275 s) := by
  apply wrapperAt e.geometry (size os _) 275 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst275
  all_goals try rfl

def inst280 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 40 s.flags,rip := s.rip+4}

theorem at_inst280 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 280) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 40), 4⟩] s (inst280 s) := by
  apply wrapperAt e.geometry (size os _) 280 ⟨.bin .cmp .q (.reg .rax) (.imm 40), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst280
  all_goals try rfl

def inst284 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+835) else {s with rip := s.rip+6}

theorem at_inst284 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 284) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 835, 6⟩] s (inst284 s) := by
  apply wrapperAt e.geometry (size os _) 284 ⟨.jcc .b 835, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst284
  all_goals try rfl

def inst575 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst575 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 575) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩] s (inst575 s) := by
  apply wrapperAt e.geometry (size os _) 575 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst575
  all_goals try rfl

def inst580 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 24 s.flags,rip := s.rip+4}

theorem at_inst580 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 580) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 24), 4⟩] s (inst580 s) := by
  apply wrapperAt e.geometry (size os _) 580 ⟨.bin .cmp .q (.reg .rax) (.imm 24), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst580
  all_goals try rfl

def inst584 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+535) else {s with rip := s.rip+6}

theorem at_inst584 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 584) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 535, 6⟩] s (inst584 s) := by
  apply wrapperAt e.geometry (size os _) 584 ⟨.jcc .b 535, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst584
  all_goals try rfl

def inst700 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst700 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 700) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩] s (inst700 s) := by
  apply wrapperAt e.geometry (size os _) 700 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst700
  all_goals try rfl

def inst705 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 32 s.flags,rip := s.rip+4}

theorem at_inst705 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 705) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 32), 4⟩] s (inst705 s) := by
  apply wrapperAt e.geometry (size os _) 705 ⟨.bin .cmp .q (.reg .rax) (.imm 32), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst705
  all_goals try rfl

def inst709 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+410) else {s with rip := s.rip+6}

theorem at_inst709 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 709) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 410, 6⟩] s (inst709 s) := by
  apply wrapperAt e.geometry (size os _) 709 ⟨.jcc .b 410, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst709
  all_goals try rfl

def inst851 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+32)},rip := s.rip+5}

theorem at_inst851 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 851) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩] s (inst851 s) := by
  apply wrapperAt e.geometry (size os _) 851 ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst851
  all_goals try rfl

def inst856 (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q s.regs.rax 32 s.flags,rip := s.rip+4}

theorem at_inst856 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 856) :
    Path engine os.profile a.b [observe s ⟨.bin .cmp .q (.reg .rax) (.imm 32), 4⟩] s (inst856 s) := by
  apply wrapperAt e.geometry (size os _) 856 ⟨.bin .cmp .q (.reg .rax) (.imm 32), 4⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst856
  all_goals try rfl

def inst860 (s : Cpu) : Cpu :=
  if Cc.b.eval s.flags then s.setRipChecked (s.rip+6+259) else {s with rip := s.rip+6}

theorem at_inst860 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 860) :
    Path engine os.profile a.b [observe s ⟨.jcc .b 259, 6⟩] s (inst860 s) := by
  apply wrapperAt e.geometry (size os _) 860 ⟨.jcc .b 259, 6⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar inst860
  all_goals try rfl

theorem unsignedBelow (x y : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  change (Flags.sub .q x y f).cf = _
  simp [Flags.sub,Flags.subCF,Flags.fromResult,Value.uval]


end Quic.StreamTell.X86_64
