import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86ReleaseTail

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

variable {j : Nat} {data : Bytes} {x : Val}

theorem moveAt (r q : GPR) (h : At c data j s)
    (idx : Nat) (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.mov .q (.reg r) (.reg q),3⟩)
    (val : s.regs.get q = x) (keep : (s.regs.set r x).rsp = s.regs.rsp) :
    let t := {s with regs := s.regs.set r x, rip := Offset c.d.b.entry (j+3)}
    Route c s [cpu c.d.key j 3 none none] t ∧ At c data (j+3) t := by
  subst j
  have inc : s.rip + 3#64 = Offset c.d.b.entry (off ⟨idx,hi⟩+3) := by rw [h.2];exact offPlus _ _ 3
  have mask (z : Val) : z &&& 18446744073709551615#64 = z := BitVec.and_allOnes
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,keep.trans h.1.sp,h.1.ambient⟩,rfl⟩
  · change (s.rip,3,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,Value.trunc,Size.mask,
      val,mask,inc]
    try rfl

theorem addressAt (r : GPR) (i : Nat) (h : At c data j s)
    (idx : Nat) (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.lea .q r {base := some .rsp,disp := BitVec.ofNat 64 i},5⟩)
    (keep : (s.regs.set r (Offset (fp c.d.b) i)).rsp = s.regs.rsp) :
    let t := {s with regs := s.regs.set r (Offset (fp c.d.b) i), rip := Offset c.d.b.entry (j+5)}
    Route c s [cpu c.d.key j 5 none none] t ∧ At c data (j+5) t := by
  subst j
  have inc : s.rip + 5#64 = Offset c.d.b.entry (off ⟨idx,hi⟩+5) := by rw [h.2];exact offPlus _ _ 5
  have mask (z : Val) : z &&& 18446744073709551615#64 = z := BitVec.and_allOnes
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨h.1.view,h.1.code,h.1.frame,h.1.live,keep.trans h.1.sp,h.1.ambient⟩,rfl⟩
  · change (s.rip,5,none,none) = (_ : Access)
    rw [h.2];rfl
  · simp [Safe]
  · simp [step,Cpu.stopped,h.1.live,Op.lockIllegal,wellFormed2,Operand.isMem,Cpu.readOperand,
      Cpu.writeOperand,Cpu.setReg,Cpu.getReg,Cpu.setRip,Value.writeView,Value.trunc,Size.mask,
      Ea.addr,Ea.offset,Regs.get,h.1.sp,mask,inc]
    try rfl

theorem spillAt (r : GPR) (i : Nat) (h : At c data j s)
    (idx : Nat) (hi : idx < encodings.length) (pc : off ⟨idx,hi⟩ = j)
    (dec : inst ⟨idx,hi⟩ = ⟨.mov .q (.mem {base := some .rsp,disp := BitVec.ofNat 64 i}) (.reg r),5⟩)
    (f : ScratchSlot os.profile (8+i)) (val : s.regs.get r = x) :
    let t := {spill c s (8+i) x with rip := Offset c.d.b.entry (j+5)}
    Route c s [cpu c.d.key j 5 none (some (Offset (frame c.d.b).base (8+i),8))] t ∧ At c data (j+5) t := by
  subst j
  have inc : s.rip + 5#64 = Offset c.d.b.entry (off ⟨idx,hi⟩+5) := by rw [h.2];exact offPlus _ _ 5
  have mask (z : Val) : z &&& 18446744073709551615#64 = z := BitVec.and_allOnes
  have eq : slot c.d.b os.profile (8+i) = Offset (frame c.d.b).base (8+i) := by
    unfold slot;rw [stackFrame];rfl
  have adj : Offset (frame c.d.b).base (8+i) = Offset (fp c.d.b) i := by
    simp only [Offset,frame,fp,BitVec.ofNat_add];bv_omega
  have safe := spillSafe c f
  rw [eq] at safe
  have ready := h.1.spilled f x
  refine ⟨tick hi h.2 h.1.live h.1.code.caller dec ?_ ?_ ?_,
    ⟨ready.view,ready.code,ready.frame,ready.live,ready.sp,ready.ambient⟩,rfl⟩
  · rw [adj]
    simp [observe,Ea.addr,Ea.offset,Regs.get,h.1.sp,h.2,Offset]
    try rfl
  · exact ⟨(fun _ z => by cases z),(fun _ z => by cases z;exact Or.inr safe)⟩
  · have step := storeWord s r .rsp (BitVec.ofNat 64 i) 5 h.1.live
    rw [show s.regs.get .rsp = _ from h.1.sp,val,inc] at step
    unfold spill
    rw [eq,adj]
    exact step


end Quic.HistoryReserve.X86_64
