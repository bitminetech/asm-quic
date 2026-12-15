import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Pressure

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

theorem saveAddr (c : Call os) (j : Nat) :
    savedAt c.d j = Offset (fp c.d.b) (8*j) := by
  unfold savedAt slot
  rw [stackFrame,show savePos os.profile j = 8*j by cases os <;> rfl];rfl

theorem onStack (c : Call os) {i w : Nat} (fit : i+w ≤ 128) (pos : 0 < w) :
    inside (frame c.d.b) (Offset (fp c.d.b) i) w :=
  HeapAlloc.Registered.inside_offset (r := frame c.d.b)
    (by rw [← stackFrame os];exact c.d.valid.frame) fit pos

theorem reloaded {data : Bytes} (h : Ready c data s) {j : Nat} (hj : j < 12) :
    s.mem.read64 (s.sp + BitVec.ofNat 64 (8*j)) = savedValue c.s j := by
  rw [h.sp];exact (saveAddr c j ▸ h.view.saved hj : s.mem.read64 (Offset (fp c.d.b) (8*j)) = _)

def recover (c : Call os) (s : State) (r q : BitVec 5) (j : Nat) :=
  (set (set s r (savedValue c.s j)) q (savedValue c.s (j+1))).advancePC

theorem restoreAt {n : Nat} {data : Bytes} (r q : BitVec 5) (j : Nat) (h : At c data n s)
    (hn : n < words.length) (hj : j+1 < 12)
    (dec : instruction n = .ldp .W64 false (.gpr r) (.gpr q) (.Offset .sp (BitVec.ofNat 64 (8*j))))
    (keep : reg (recover c s r q j) 18 = reg s 18)
    (raw : (recover c s r q j).regs.read 31 = s.regs.read 31 := by rfl) :
    Route c s [cpu c.d.key n (some (.read,Offset (fp c.d.b) (8*j),16))] (recover c s r q j) ∧
      At c data (n+1) (recover c s r q j) := by
  have next : s.sp + BitVec.ofNat 64 (8*j) + 8 = s.sp + BitVec.ofNat 64 (8*(j+1)) := by
    simp only [Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have lo := h.1.permission.stackRead _ _ (onStack c (i := 8*j) (w := 8) (by omega) (by decide))
  have hi := h.1.permission.stackRead _ _ (onStack c (i := 8*(j+1)) (w := 8) (by omega) (by decide))
  rw [← h.1.sp] at lo hi
  refine ⟨tick hn h.2 h.1.live h.1.permission.caller dec ?_
    (.inr (.inr (onStack c (by omega) (by decide)))) ?_,
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,⟨keep.trans h.1.platform.1,raw.trans h.1.platform.2⟩⟩,?_⟩
  · change Event.caller s.pc (some (.read,s.sp + BitVec.ofNat 64 (8*j),16)) = _
    rw [h.2,h.1.sp];rfl
  · change (if !s.spAligned then _ else _) = _
    rw [spOK h.1]
    simp only [Bool.not_true,Bool.false_eq_true,if_false]
    change (if !(s.mem.canRead (s.sp + BitVec.ofNat 64 (8*j)) 8 &&
      s.mem.canRead (s.sp + BitVec.ofNat 64 (8*j) + 8) 8) then _ else
      (set (set s r (s.mem.read64 (s.sp + BitVec.ofNat 64 (8*j)))) q
        (s.mem.read64 (s.sp + BitVec.ofNat 64 (8*j) + 8))).advancePC) = _
    unfold Offset at lo hi
    rw [next,lo,hi,reloaded h.1 (j := j) (by omega),reloaded h.1 hj]
    rfl
  · change s.pc+4 = _;rw [h.2,nextAddress]

end Quic.HistoryReserve.ARM64
