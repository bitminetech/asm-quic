import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Restore

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

def clearedA (s : Cpu) : Cpu :=
  let (af, s) := s.undefBit
  { s with regs := {s.regs with rax := 0}, flags := Flags.logic .d 0 af s.flags, rip := s.rip + 2 }

theorem clearRax (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩ s = clearedA s := by
  simp [clearedA,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,
    Regs.get,Regs.set,Value.trunc,Value.writeView,Size.mask]

theorem success {data : Bytes} (inv : Invariant c .success data s) :
    Reaches c s .success (.returned 0) data := by
  have h : At c data 444 s := ⟨inv.1,inv.2.1⟩
  let q := clearedA s
  have p : Route c s [cpu c.d.key 444 2 none none] q := by
    refine tick (i := 113) (op := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩)
      (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (s.rip,2,none,none) = (_ : Access)
      rw [h.2];rfl
    · simp [Safe]
    · exact clearRax s h.1.live
  have hq : At c data 446 q := by
    refine ⟨⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,?_⟩
    change s.rip+2 = _
    rw [h.2];exact offPlus _ 444 2
  obtain ⟨b,hb⟩ := jumpAt (yes := 453) 5 hq 114 (by decide) rfl rfl (by unfold Offset;bv_omega) (by decide)
  obtain ⟨t,done,last⟩ := exitBlock (status := 0) hb rfl
  exact finishBlock done (p.cons (b.cons last)) trivial

theorem failure (inv : Invariant c .failure c.d.a.readByte s) :
    Reaches c s .failure (.returned 1) c.d.a.readByte := by
  have h : At c c.d.a.readByte 448 s := ⟨inv.1,inv.2.1⟩
  let q := {s with regs := {s.regs with rax := 1}, rip := s.rip+5}
  have p : Route c s [cpu c.d.key 448 5 none none] q := by
    refine tick (i := 115) (op := one)
      (by decide) h.2 h.1.live h.1.code.caller rfl ?_ ?_ ?_
    · change (s.rip,5,none,none) = (_ : Access)
      rw [h.2];rfl
    · simp [Safe]
    · exact one_effect s h.1.live
  have hq : At c c.d.a.readByte 453 q := by
    refine ⟨⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,?_⟩
    change s.rip+5 = _
    rw [h.2];exact offPlus _ 448 5
  obtain ⟨t,done,last⟩ := exitBlock (status := 1) hq rfl
  exact finishBlock done (p.cons last) trivial


end Quic.HistoryReserve.X86_64
