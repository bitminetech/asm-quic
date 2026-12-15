import Proofs.QuicDerSigGetARM64Memory
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64ReleaseTail

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

variable {j i : Nat} {data : Bytes} {x : Address}

theorem nextAddress (b : Address) (j : Nat) :
    address b j + 4 = address b (j+1) := by
  simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl

theorem moveAt (r q : BitVec 5) (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .logicalShift .W64 .ORR (.gpr r) .xzr (.gpr q) .LSL 0)
    (v : reg s q = x) (keep : reg (set s r x) 18 = reg s 18)
    (raw : (set s r x).regs.read 31 = s.regs.read 31 := by rfl) :
    Route c s [cpu c.d.key j none] (set s r x).advancePC ∧
    At c data (j+1) (set s r x).advancePC := by
  have effect := moveReg c.d.b.entry s r q
  rw [v] at effect
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial effect,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,⟨keep.trans h.1.platform.1,raw.trans h.1.platform.2⟩⟩,?_⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · change s.pc+4 = _
    rw [h.2,nextAddress]

theorem spIs (h : Ready c data s) : s.sp = (c.d.b.stack os.profile).base := by
  rw [stackFrame];exact h.sp

theorem spOK (h : Ready c data s) : s.spAligned = true := by
  apply Quic.DerSigGet.ARM64.spAlignedOf
  rw [spIs h,stackAlign,profileStack]

theorem addressAt (r : BitVec 5) (imm : BitVec 12) (h : At c data j s)
    (hj : j < words.length) (dec : instruction j = .addSubImm .W64 .ADD (.gpr r) .sp imm false)
    (off : imm.zeroExtend 64 = BitVec.ofNat 64 i)
    (keep : reg (set s r (slot c.d.b os.profile i)) 18 = reg s 18)
    (raw : (set s r (slot c.d.b os.profile i)).regs.read 31 = s.regs.read 31 := by rfl) :
    let t := (set s r (slot c.d.b os.profile i)).advancePC
    Route c s [cpu c.d.key j none] t ∧ At c data (j+1) t := by
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial ?_,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,⟨keep.trans h.1.platform.1,raw.trans h.1.platform.2⟩⟩,?_⟩
  · change Event.caller s.pc none = _
    rw [h.2];rfl
  · change (set s r (AddWithCarry64 s.sp (imm.zeroExtend 64) false).1).advancePC = _
    rw [addCarry,off,spIs h.1];rfl
  · change s.pc+4 = _
    rw [h.2,nextAddress]

theorem spillAt (r : BitVec 5) (h : At c data j s) (hj : j < words.length)
    (dec : instruction j = .str .X64 (.gpr r) (.Offset .sp (BitVec.ofNat 64 i)))
    (f : ScratchSlot os.profile i) (v : reg s r = x) :
    let t := (spill c s i x).advancePC
    Route c s [cpu c.d.key j (some (.write,Offset (fp c.d.b) i,8))] t ∧
      At c data (j+1) t := by
  have eq : slot c.d.b os.profile i = Offset (fp c.d.b) i := by
    unfold slot;rw [stackFrame];rfl
  have fit := spillSafe c f
  have ready := h.1.spilled f x
  refine ⟨tick hj h.2 h.1.live h.1.permission.caller dec ?_ (.inr (eq ▸ fit)) ?_,
    ⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,ready.platform⟩,?_⟩
  · change Event.caller s.pc (some (.write,s.sp + BitVec.ofNat 64 i,8)) = _
    rw [h.2,h.1.sp];rfl
  · change (if !s.spAligned then _ else _) = _
    rw [spOK h.1]
    change (if !(s.mem.canWrite (s.sp + BitVec.ofNat 64 i) 8) then _
      else (s.setMem (s.mem.write64 (s.sp + BitVec.ofNat 64 i) (reg s r))).advancePC) = _
    have ok := h.1.permission.stackWrite _ _ fit
    unfold slot Offset at ok
    rw [spIs h.1,v,ok];rfl
  · change s.pc+4 = _
    rw [h.2,nextAddress]


end Quic.HistoryReserve.ARM64
