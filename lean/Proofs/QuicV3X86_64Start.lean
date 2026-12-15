import Proofs.QuicV3X86_64State

namespace Quic.V3.X86_64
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
variable {vs : List Address} {i k j : Nat}

theorem start (c : Call os) :
    ∃ t, Route c c.s (blocks c.d.a).enter t ∧ Ready c t [] 3 c.d.a.first := by
  let a := c.d.a
  let q := {c.s with regs := {c.s.regs with r10 := num a.first},rip := a.entry+3}
  let u := {q with regs := {q.regs with rsi := num a.stop},rip := a.entry+7}
  let v := {u with regs := {u.regs with r11 := 3},rip := a.entry+13}
  have h := initial c
  have pc : c.s.rip = addr a.entry (off ⟨0,by decide⟩) := by
    change c.s.rip = a.entry+0
    simp [c.pc,a]
  have one : Route c c.s [load a 0 a.bounds 8] q := by
    refine tick (i := 0) (op := ⟨.mov .q (.reg .r10) (.mem {base := some .rsi}),3⟩)
      (by decide) pc h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · simp [observe,load,Ea.addr,Ea.offset,Regs.get,c.bounds,c.pc,atByte,a]
    · simp [X86.step,Cpu.stopped,Op.lockIllegal,c.live,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
        Ea.addr,Ea.offset,Value.writeView,c.bounds,c.pc,c.loaded.first,a,q,num]
    · intro x n eq
      change some (a.bounds,8) = some (x,n) at eq
      cases eq
      exact .inl ⟨rfl,.inl rfl⟩
  have two : Route c q [load a 3 (a.bounds+8) 8] u := by
    refine tick (i := 1) (op := ⟨.mov .q (.reg .rsi) (.mem {base := some .rsi,disp := 8}),4⟩)
      (by decide) rfl h.running h.kept rfl ?_ ?_ ?_ (fun _ _ bad => by cases bad)
    · simp [observe,load,Ea.addr,Ea.offset,Regs.get,c.bounds,atByte,q,a]
    · simp [X86.step,Cpu.stopped,Op.lockIllegal,c.live,wellFormed2,Operand.isMem,
        Cpu.readOperand,Cpu.readMem,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,
        Ea.addr,Ea.offset,Value.writeView,c.bounds,c.loaded.stop,a,q,u,num,BitVec.add_assoc]
      exact c.loaded.stop
    · intro x n eq
      change some (a.bounds+8,8) = some (x,n) at eq
      cases eq
      exact .inl ⟨rfl,.inr (.inl rfl)⟩
  have three : Route c u [ev a 7] v := by
    refine quiet (i := 2) (op := ⟨.mov .d (.reg .r11) (.imm 3),6⟩)
      (by decide) rfl h.running h.kept rfl rfl ?_
    simp [X86.step,Cpu.stopped,Op.lockIllegal,c.live,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,Value.writeView,
      Value.trunc,Size.mask,q,u,v,BitVec.add_assoc]
  have hv : Live c v [] := by
    refine ⟨h.kept,h.written,h.running,rfl,rfl,?_⟩
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  refine ⟨v,(one.append two).append three,⟨⟨hv,rfl,Nat.le_refl _,c.d.ordered,c.packet,rfl,?_,rfl,rfl⟩,rfl⟩⟩
  simpa [Args.slot,atByte] using c.output

end Quic.V3.X86_64
