import Proofs.QuicDropSpaceRecordsARM64Step

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

def recover (c : Call os) (s : State) (j : Nat) :=
  set (set s (savedReg j) (reg c.s (savedReg j))) (savedReg (j+1)) (reg c.s (savedReg (j+1)))

theorem pairLoad (s : State) (lo hi : BitVec 5) (off : Word)
    (aligned : s.spAligned = true)
    (readLow : s.mem.canRead (s.sp + off) 8 = true)
    (readHigh : s.mem.canRead (s.sp + off + 8) 8 = true) :
    program.evalInst (.ldp .W64 false (.gpr lo) (.gpr hi) (.Offset .sp off)) s =
      (set (set s lo (s.mem.read64 (s.sp + off))) hi
        (s.mem.read64 (s.sp + off + 8))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8) 8) then _ else _) = _
  rw [readLow,readHigh];rfl

theorem restoreAt (h : Live c d s) (n j : Nat) (small : n < 63) (room : j+1 < 12)
    (pc : s.pc = addr c.a.b.base n)
    (op : code n = .ldp .W64 false (.gpr (savedReg j)) (.gpr (savedReg (j+1)))
      (.Offset .sp (w (8*j)))) :
    Route c.a.b s [.fetch (addr c.a.b.base n),.read (stackWord c.a.b j) 16]
      ((recover c s j).setPC (addr c.a.b.base (n+1))) := by
  have p : s.sp + w (8*j) = stackWord c.a.b j := by rw [h.sp];rfl
  have q : s.sp + w (8*j)+8 = stackWord c.a.b (j+1) := by
    simp [h.sp,stackWord,w,Nat.mul_add,BitVec.ofNat_add,BitVec.add_assoc]
  have lo := h.mem.permits.stackRead _ (c.ws (j := j) (by omega))
  have hi := h.mem.permits.stackRead _ (c.ws (j := j+1) (by omega))
  rw [← p] at lo
  rw [← q] at hi
  refine unitStep small h.mem.permits.image h.running pc op ?_ (by simp [readHere]) ?_
  · change [Event.fetch s.pc,.read (s.sp + w (8*j)) 16] = _
    rw [pc,p]
  · rw [pairLoad _ _ _ _ h.aligned lo hi,q,p,h.mem.saved j (by omega),h.mem.saved _ room]
    exact advanceEq (b := c.a.b) (n := n) pc

theorem finalLoad (h : Live c d s) (pc : s.pc = addr c.a.b.base 61) :
    Route c.a.b s [.fetch (addr c.a.b.base 61),.read (fp c.a.b) 16]
      (((recover c s 0).writeReg64 .sp c.s.sp).setPC (addr c.a.b.base 62)) := by
  have p : s.sp = stackWord c.a.b 0 := by simp [stackWord,w,h.sp]
  have q : s.sp + 8 = stackWord c.a.b 1 := by rw [h.sp];rfl
  have lo := h.mem.permits.stackRead _ (c.ws (j := 0) (by decide))
  have hi := h.mem.permits.stackRead _ (c.ws (j := 1) (by decide))
  rw [← p] at lo
  rw [← q] at hi
  have back : s.sp + 112 = c.s.sp := by rw [h.sp,c.sp,fp];bv_omega
  refine unitStep (n := 61) (i := .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 112))
    (by decide) h.mem.permits.image h.running pc (by decide +kernel) ?_ (by simp [readHere]) ?_
  · change [Event.fetch s.pc,.read s.sp 16] = _
    rw [pc,h.sp]
  · have step : program.evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 112)) s =
        ((set (set s 29 (s.mem.read64 s.sp)) 30 (s.mem.read64 (s.sp + 8))).writeReg64 .sp
          (s.sp + 112)).advancePC := by
      change (if !s.spAligned then _ else _) = _
      rw [h.aligned]
      simp only [Bool.not_true,Bool.false_eq_true,if_false]
      change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp+8) 8) then _ else _) = _
      rw [lo,hi];rfl
    rw [step,back,q,p,h.mem.saved 0 (by decide),h.mem.saved 1 (by decide)]
    exact advanceEq (b := c.a.b) (n := 61) pc

end Quic.DropSpaceRecords.ARM64
