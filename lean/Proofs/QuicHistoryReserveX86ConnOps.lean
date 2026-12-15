import Proofs.QuicHistoryReserveConn
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Next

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

open Quic.Rd8.X86_64 (allOnes)

def scaleSlot (s : Cpu) (r : GPR) : Cpu :=
  let w := s.regs.get r
  let x := w <<< (7 : Nat)
  let (cf,s) := s.undefBit
  let (ofl,s) := s.undefBit
  let (af,s) := s.undefBit
  {s with regs := s.regs.set r x, flags := Flags.shiftFlags .shl .q w x 7 cf ofl af s.flags, rip := s.rip+4}

theorem scaleAt {j : Nat} {data : Bytes} (r : GPR) (h : At c data j s)
    (idx : Nat) (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.shift .shl .q (.reg r) (.imm8 7),4⟩)
    (keep : (scaleSlot s r).regs.rsp = s.regs.rsp) :
    Route c s [cpu c.d.key j 4 none none] (scaleSlot s r) ∧ At c data (j+4) (scaleSlot s r) := by
  subst j
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,keep.trans h.1.sp,h.1.ambient⟩,?_⟩
  · change (s.rip,4,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · simp [scaleSlot,step,Cpu.stopped,h.1.live,Op.lockIllegal,Cpu.readOperand,Cpu.getReg,
      Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,Cpu.undefBit,Flags.shiftCount,
      Value.trunc,Size.mask,Value.writeView,allOnes]
  · change s.rip+4 = _;rw [h.2];exact offPlus _ _ 4

theorem plusAt {j : Nat} {data : Bytes} {x : Val} (r q : GPR) (h : At c data j s)
    (idx : Nat) (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.bin .add .q (.reg r) (.reg q),3⟩)
    (sum : s.regs.get r + s.regs.get q = x) (keep : (s.regs.set r x).rsp = s.regs.rsp) :
    let t := {s with regs := s.regs.set r x, flags := Flags.add .q (s.regs.get r) (s.regs.get q) s.flags, rip := s.rip + 3}
    Route c s [cpu c.d.key j 3 none none] t ∧ At c data (j+3) t := by
  subst j x
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,keep.trans h.1.sp,h.1.ambient⟩,?_⟩
  · change (s.rip,3,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.writeView,
      Value.trunc,Size.mask,allOnes,Flags.addResult]
  · change s.rip+3 = _;rw [h.2];exact offPlus _ _ 3

end Quic.HistoryReserve.X86_64
