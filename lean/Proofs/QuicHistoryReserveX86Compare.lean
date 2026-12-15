import Proofs.QuicHistoryReserveDestination
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86Cycle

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

open Quic.CrxTouches.X86_64 (jumpTaken jumpSkipped)

theorem cmpFlag (a b : Val) (f : Flags) : Cc.eval .e (Flags.sub .q a b f) = true ↔ a = b := by
  have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp [Cc.eval,Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask,mask]
  <;> bv_omega

theorem branchEq {data : Bytes} {j yes : Nat} (r q : GPR) (o : Address)
    (P : Prop) [Decidable P] (h : At c data j s) (idx : Nat)
    (hj : idx < encodings.length) (hj' : idx+1 < encodings.length)
    (pc : off ⟨idx,hj⟩ = j) (pc' : off ⟨idx+1,hj'⟩ = j+3)
    (dec : inst ⟨idx,hj⟩ = ⟨.bin .cmp .q (.reg r) (.reg q),3⟩)
    (branch : inst ⟨idx+1,hj'⟩ = ⟨.jcc .e o,2⟩)
    (taken : Offset c.d.b.entry (j+3) + 2#64 + o = Offset c.d.b.entry yes)
    (valid : yes < 468) (eq : s.regs.get r = s.regs.get q ↔ P) :
    let t := {s with flags := Flags.sub .q (s.regs.get r) (s.regs.get q) s.flags, rip := Offset c.d.b.entry (if P then yes else j+5)}
    Route c s [cpu c.d.key j 3 none none,cpu c.d.key (j+3) 2 none none] t ∧
      At c data (if P then yes else j+5) t := by
  let b := {s with flags := Flags.sub .q (s.regs.get r) (s.regs.get q) s.flags, rip := Offset c.d.b.entry (j+3)}
  have first : Route c s [cpu c.d.key j 3 none none] b := by
    refine tick hj (by rw [pc];exact h.2) h.1.live h.1.code.caller dec ?_ ?_ ?_
    · change (s.rip,3,none,none) = (_ : Access)
      rw [h.2];rfl
    · simp [Safe]
    · have mask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
      have inc : s.rip+3#64 = Offset c.d.b.entry (j+3) := by rw [h.2];exact offPlus _ _ 3
      simp [b,step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
        Cpu.getReg,Cpu.setFlags,Cpu.setRip,Value.trunc,Size.mask,mask,inc]
  have flag : Cc.eval .e b.flags = true ↔ P := (cmpFlag _ _ _).trans eq
  refine ⟨first.cons (tick hj' (by rw [pc'];rfl) h.1.live h.1.code.caller branch rfl ?_ ?_),
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,h.1.sp,h.1.ambient⟩,rfl⟩
  · simp [Safe]
  · by_cases ok : P
    · rw [if_pos ok]
      exact jumpTaken b h.1.live .e o _ (flag.mpr ok) taken (canonicalAt c _ valid)
    · rw [if_neg ok]
      exact jumpSkipped b h.1.live .e o _ (Bool.eq_false_iff.mpr (mt flag.mp ok)) (offPlus _ (j+3) 2)


end Quic.HistoryReserve.X86_64
