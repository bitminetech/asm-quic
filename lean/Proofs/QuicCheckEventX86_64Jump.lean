import Proofs.QuicCheckEventX86_64Store

namespace Quic.CheckEvent.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)


set_option linter.unusedSimpArgs false

theorem go98 (h : Kept c s) (running : s.ms = none) (pc : s.rip = atByte c.d.a.entry 98) :
    Route c s [ev c.d.a 98] ({s with rip := atByte c.d.a.entry 234}) := by
  refine quiet (i := 26) (op := ⟨.jmp (.rel 131),5⟩)
    (by decide) pc running h rfl rfl ?_
  have dest : s.rip+5#64+131#64 = atByte c.d.a.entry 234 := by
    rw [pc];simp [atByte,BitVec.add_assoc]
  have canon := canonicalCode c (i := 234) (by decide)
  simp [X86.step,Cpu.stopped,running,Op.lockIllegal,Cpu.setRipChecked,Cpu.setRip,dest,canon]

theorem go232 (h : Kept c s) (running : s.ms = none) (pc : s.rip = atByte c.d.a.entry 232) :
    Route c s [ev c.d.a 232] ({s with rip := atByte c.d.a.entry 236}) := by
  refine quiet (i := 67) (op := ⟨.jmp (.rel 2),2⟩)
    (by decide) pc running h rfl rfl ?_
  have dest : s.rip+2#64+2#64 = atByte c.d.a.entry 236 := by
    rw [pc];simp [atByte,BitVec.add_assoc]
  have canon := canonicalCode c (i := 236) (by decide)
  simp [X86.step,Cpu.stopped,running,Op.lockIllegal,Cpu.setRipChecked,Cpu.setRip,dest,canon]

theorem go180 (h : Kept c s) (running : s.ms = none) (pc : s.rip = atByte c.d.a.entry 180) :
    Route c s [ev c.d.a 180] ({s with rip := atByte c.d.a.entry 227}) := by
  refine quiet (i := 50) (op := ⟨.jmp (.rel 45),2⟩)
    (by decide) pc running h rfl rfl ?_
  have dest : s.rip+2#64+45#64 = atByte c.d.a.entry 227 := by
    rw [pc];simp [atByte,BitVec.add_assoc]
  have canon := canonicalCode c (i := 227) (by decide)
  simp [X86.step,Cpu.stopped,running,Op.lockIllegal,Cpu.setRipChecked,Cpu.setRip,dest,canon]

theorem go201 (h : Kept c s) (running : s.ms = none) (pc : s.rip = atByte c.d.a.entry 201) :
    Route c s [ev c.d.a 201] ({s with rip := atByte c.d.a.entry 227}) := by
  refine quiet (i := 57) (op := ⟨.jmp (.rel 24),2⟩)
    (by decide) pc running h rfl rfl ?_
  have dest : s.rip+2#64+24#64 = atByte c.d.a.entry 227 := by
    rw [pc];simp [atByte,BitVec.add_assoc]
  have canon := canonicalCode c (i := 227) (by decide)
  simp [X86.step,Cpu.stopped,running,Op.lockIllegal,Cpu.setRipChecked,Cpu.setRip,dest,canon]

theorem go209 (h : Kept c s) (running : s.ms = none) (pc : s.rip = atByte c.d.a.entry 209) :
    Route c s [ev c.d.a 209] ({s with rip := atByte c.d.a.entry 227}) := by
  refine quiet (i := 60) (op := ⟨.jmp (.rel 16),2⟩)
    (by decide) pc running h rfl rfl ?_
  have dest : s.rip+2#64+16#64 = atByte c.d.a.entry 227 := by
    rw [pc];simp [atByte,BitVec.add_assoc]
  have canon := canonicalCode c (i := 227) (by decide)
  simp [X86.step,Cpu.stopped,running,Op.lockIllegal,Cpu.setRipChecked,Cpu.setRip,dest,canon]

theorem go142 (h : Kept c s) (running : s.ms = none) (pc : s.rip = atByte c.d.a.entry 142) :
    Route c s [ev c.d.a 142] ({s with rip := atByte c.d.a.entry 241}) := by
  refine quiet (i := 38) (op := ⟨.jmp (.rel 97),2⟩)
    (by decide) pc running h rfl rfl ?_
  have dest : s.rip+2#64+97#64 = atByte c.d.a.entry 241 := by
    rw [pc];simp [atByte,BitVec.add_assoc]
  have canon := canonicalCode c (i := 241) (by decide)
  simp [X86.step,Cpu.stopped,running,Op.lockIllegal,Cpu.setRipChecked,Cpu.setRip,dest,canon]

theorem go172 (h : Kept c s) (running : s.ms = none) (pc : s.rip = atByte c.d.a.entry 172) :
    Route c s [ev c.d.a 172] ({s with rip := atByte c.d.a.entry 241}) := by
  refine quiet (i := 47) (op := ⟨.jmp (.rel 67),2⟩)
    (by decide) pc running h rfl rfl ?_
  have dest : s.rip+2#64+67#64 = atByte c.d.a.entry 241 := by
    rw [pc];simp [atByte,BitVec.add_assoc]
  have canon := canonicalCode c (i := 241) (by decide)
  simp [X86.step,Cpu.stopped,running,Op.lockIllegal,Cpu.setRipChecked,Cpu.setRip,dest,canon]

end Quic.CheckEvent.X86_64
