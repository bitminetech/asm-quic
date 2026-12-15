import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Enter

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

theorem advanceCopy {data next : Bytes} {dest cap i : Nat} (it : Iteration c.d dest i data next)
    (h : At c next 377 s) (regs : Registers c s (.copying dest cap i)) :
    ∃ t, Invariant c (.copying dest cap (i+1)) next t ∧
      Route c s [cpu c.d.key 377 4 none none,cpu c.d.key 381 4 none none,
        cpu c.d.key 385 3 none none,cpu c.d.key 388 2 none none] t := by
  obtain ⟨ready,pc⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,dst,n⟩ := regs
  let a := {s with regs := {s.regs with rsi := s.regs.rsi+24}, flags := Flags.add .q s.regs.rsi 24 s.flags, rip := s.rip+4}
  let b := {a with regs := {a.regs with rdi := a.regs.rdi+24}, flags := Flags.add .q a.regs.rdi 24 a.flags, rip := a.rip+4}
  let q := {b with regs := {b.regs with rcx := b.regs.rcx-1}, flags := Flags.dec .q b.regs.rcx b.flags, rip := b.rip+3}
  let t := {q with rip := Offset c.d.b.entry 350}
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  have p0 : Route c s [cpu c.d.key 377 4 none none] a := by
    refine tick (i := 96) (op := ⟨.bin .add .q (.reg .rsi) (.imm 24),4⟩)
      (by decide) pc ready.live ready.code.caller rfl ?_ ?_ ?_
    · change (s.rip,4,none,none) = (_ : Access)
      rw [pc];rfl
    · simp [Safe]
    · have live : s.ms = none := ready.live
      simp [a,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
        Regs.get,Regs.set,Value.trunc,Size.mask,mask,Flags.addResult,Flags.subResult]
  have pa : a.rip = Offset c.d.b.entry 381 := by
    change s.rip + 4 = _
    rw [pc];unfold Offset;bv_omega
  have p1 : Route c a [cpu c.d.key 381 4 none none] b := by
    refine tick (i := 97) (op := ⟨.bin .add .q (.reg .rdi) (.imm 24),4⟩)
      (by decide) pa ready.live ready.code.caller rfl ?_ ?_ ?_
    · change (a.rip,4,none,none) = (_ : Access)
      rw [pa];rfl
    · simp [Safe]
    · have live : a.ms = none := ready.live
      simp [b,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
        Regs.get,Regs.set,Value.trunc,Size.mask,mask,Flags.addResult,Flags.subResult]
  have pb : b.rip = Offset c.d.b.entry 385 := by
    change a.rip + 4 = _
    rw [pa];unfold Offset;bv_omega
  have p2 : Route c b [cpu c.d.key 385 3 none none] q := by
    refine tick (i := 98) (op := ⟨.un .dec .q (.reg .rcx),3⟩)
      (by decide) pb ready.live ready.code.caller rfl ?_ ?_ ?_
    · change (b.rip,3,none,none) = (_ : Access)
      rw [pb];rfl
    · simp [Safe]
    · have live : b.ms = none := ready.live
      simp [q,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
        Regs.get,Regs.set,Value.trunc,Size.mask,mask,Flags.addResult,Flags.subResult]
  have pq : q.rip = Offset c.d.b.entry 388 := by
    change b.rip + 3 = _
    rw [pb];unfold Offset;bv_omega
  have p3 : Route c q [cpu c.d.key 388 2 none none] t := by
    refine tick (i := 99) (op := ⟨.jmp (.rel (-40)),2⟩)
      (by decide) pq ready.live ready.code.caller rfl ?_ ?_ ?_
    · change (q.rip,2,none,none) = (_ : Access)
      rw [pq];rfl
    · simp [Safe]
    · have live : q.ms = none := ready.live
      have dest : q.rip + 2#64 + 18446744073709551576#64 = Offset c.d.b.entry 350 := by
        rw [pq];unfold Offset;bv_omega
      have canon : canonical (Offset c.d.b.entry 350) = true := canonicalAt c 350 (by decide)
      simp [t,step,Cpu.stopped,live,Op.lockIllegal,Cpu.setRipChecked,dest,canon]
  refine ⟨t,⟨⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,
    rfl,r₁,r₂,r₃,r₄,r₅,r₆,?_,?_,?_⟩,p0.cons (p1.cons (p2.cons p3))⟩
  · change s.regs.rsi + 24 = _
    rw [src];simp only [Offset,Nat.mul_add,Nat.mul_one,Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change s.regs.rdi + 24 = _
    rw [dst];simp only [Offset,Nat.mul_add,Nat.mul_one,Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change s.regs.rcx - 1 = _
    rw [n];exact it.dec

theorem copyRecord {data : Bytes} {dest cap i : Nat}
    (plan : CopyPlan c.d.a data dest) (hi : i < (retained c.d.a).length)
    (h : Invariant c (.copying dest cap i) (progress c.d.a data dest (24 * i)) s) :
    Reaches c s (.move dest i) (.copying dest cap (i+1)) (progress c.d.a data dest (24 * (i+1))) := by
  have it := iteration (d := c.d) plan hi
  obtain ⟨t,ht,rt,front⟩ := enterCopy it h
  obtain ⟨u,hu,back⟩ := advanceCopy it ht rt
  have path : Route c s (events os c.d.key (.move dest i)) u := .append front back
  exact finishBlock hu path trivial


end Quic.HistoryReserve.X86_64
