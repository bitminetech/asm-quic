import Proofs.QuicCheckEventX86_64Dispatch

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
theorem read4 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 4) :
    Route c s [load c.d.a 4 c.d.a.room 8] (set s .rcx (num c.d.a.count) (atByte c.d.a.entry 7)) := by
  have scope : CanRead os.profile c.d.a c.d.a.room 8 :=
    .inl ⟨rfl,.inl rfl⟩
  have value : s.mem.readSize .q c.d.a.room = (num c.d.a.count) := roomValue h
  refine tick (i := 1) (op := ⟨.mov .q (.reg .rcx) (.mem {base := some .rsi}),3⟩)
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · simp [observe,load,Ea.addr,Ea.offset,Regs.get,h.room,pc,atByte]
  · simp [X86.step,Cpu.stopped,Op.lockIllegal,h.running,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
      Ea.addr,Ea.offset,Value.writeView,h.room,pc,set,atByte,BitVec.add_assoc,value]
  · intro v n eq
    change some (c.d.a.room,8) = some (v,n) at eq
    cases eq
    exact scope

theorem read17 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 17)
    (fits : 0 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 17 c.d.a.event 8] (set s .r8 (field c 0) (atByte c.d.a.entry 20)) := by
  have scope : CanRead os.profile c.d.a c.d.a.event 8 :=
    by simpa [atByte] using fieldRead c.d fits (by decide)
  have value : s.mem.readSize .q c.d.a.event = (field c 0) := by simpa [atByte] using fieldValue h fits
  refine tick (i := 4) (op := ⟨.mov .q (.reg .r8) (.mem {base := some .rdi}),3⟩)
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · simp [observe,load,Ea.addr,Ea.offset,Regs.get,h.event,pc,atByte]
  · simp [X86.step,Cpu.stopped,Op.lockIllegal,h.running,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
      Ea.addr,Ea.offset,Value.writeView,h.event,pc,set,atByte,BitVec.add_assoc,value]
  · intro v n eq
    change some (c.d.a.event,8) = some (v,n) at eq
    cases eq
    exact scope

theorem read52 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 52)
    (fits : 8 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 52 (c.d.a.event+8) 8] (set s .rax (field c 8) (atByte c.d.a.entry 56)) := by
  have scope : CanRead os.profile c.d.a (c.d.a.event+8) 8 :=
    fieldRead c.d fits (by decide)
  have value : s.mem.readSize .q (c.d.a.event+8#64) = (field c 8) := fieldValue h fits
  refine tick (i := 11) (op := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 8}),4⟩)
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · simp [observe,load,Ea.addr,Ea.offset,Regs.get,h.event,pc,atByte]
  · simp [X86.step,Cpu.stopped,Op.lockIllegal,h.running,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
      Ea.addr,Ea.offset,Value.writeView,h.event,pc,set,atByte,BitVec.add_assoc,value]
  · intro v n eq
    change some ((c.d.a.event+8),8) = some (v,n) at eq
    cases eq
    exact scope

theorem read109 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 109)
    (fits : 56 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 109 (c.d.a.event+56) 8] (set s .rax (field c 56) (atByte c.d.a.entry 113)) := by
  have scope : CanRead os.profile c.d.a (c.d.a.event+56) 8 :=
    fieldRead c.d fits (by decide)
  have value : s.mem.readSize .q (c.d.a.event+56#64) = (field c 56) := fieldValue h fits
  refine tick (i := 29) (op := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 56}),4⟩)
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · simp [observe,load,Ea.addr,Ea.offset,Regs.get,h.event,pc,atByte]
  · simp [X86.step,Cpu.stopped,Op.lockIllegal,h.running,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
      Ea.addr,Ea.offset,Value.writeView,h.event,pc,set,atByte,BitVec.add_assoc,value]
  · intro v n eq
    change some ((c.d.a.event+56),8) = some (v,n) at eq
    cases eq
    exact scope

theorem read150 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 150)
    (fits : 64 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 150 (c.d.a.event+64) 8] (set s .rax (field c 64) (atByte c.d.a.entry 154)) := by
  have scope : CanRead os.profile c.d.a (c.d.a.event+64) 8 :=
    fieldRead c.d fits (by decide)
  have value : s.mem.readSize .q (c.d.a.event+64#64) = (field c 64) := fieldValue h fits
  refine tick (i := 41) (op := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 64}),4⟩)
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · simp [observe,load,Ea.addr,Ea.offset,Regs.get,h.event,pc,atByte]
  · simp [X86.step,Cpu.stopped,Op.lockIllegal,h.running,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
      Ea.addr,Ea.offset,Value.writeView,h.event,pc,set,atByte,BitVec.add_assoc,value]
  · intro v n eq
    change some ((c.d.a.event+64),8) = some (v,n) at eq
    cases eq
    exact scope

theorem read188 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 188)
    (fits : 24 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 188 (c.d.a.event+24) 8] (set s .rax (field c 24) (atByte c.d.a.entry 192)) := by
  have scope : CanRead os.profile c.d.a (c.d.a.event+24) 8 :=
    fieldRead c.d fits (by decide)
  have value : s.mem.readSize .q (c.d.a.event+24#64) = (field c 24) := fieldValue h fits
  refine tick (i := 53) (op := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}),4⟩)
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · simp [observe,load,Ea.addr,Ea.offset,Regs.get,h.event,pc,atByte]
  · simp [X86.step,Cpu.stopped,Op.lockIllegal,h.running,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
      Ea.addr,Ea.offset,Value.writeView,h.event,pc,set,atByte,BitVec.add_assoc,value]
  · intro v n eq
    change some ((c.d.a.event+24),8) = some (v,n) at eq
    cases eq
    exact scope

theorem read217 (h : Live c s) (pc : s.rip = atByte c.d.a.entry 217)
    (fits : 24 + 8 ≤ c.d.a.count) :
    Route c s [load c.d.a 217 (c.d.a.event+24) 8] (set s .rax (field c 24) (atByte c.d.a.entry 221)) := by
  have scope : CanRead os.profile c.d.a (c.d.a.event+24) 8 :=
    fieldRead c.d fits (by decide)
  have value : s.mem.readSize .q (c.d.a.event+24#64) = (field c 24) := fieldValue h fits
  refine tick (i := 63) (op := ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 24}),4⟩)
    (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
  · simp [observe,load,Ea.addr,Ea.offset,Regs.get,h.event,pc,atByte]
  · simp [X86.step,Cpu.stopped,Op.lockIllegal,h.running,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
      Ea.addr,Ea.offset,Value.writeView,h.event,pc,set,atByte,BitVec.add_assoc,value]
  · intro v n eq
    change some ((c.d.a.event+24),8) = some (v,n) at eq
    cases eq
    exact scope

end Quic.CheckEvent.X86_64
