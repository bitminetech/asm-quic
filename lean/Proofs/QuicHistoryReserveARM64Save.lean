import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Return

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


def save (c : Call os) (s : State) (j : Nat) :=
  s.setMem (s.mem.write64 (savedAt c.d j) (savedValue c.s j))

theorem saveOne {j : Nat} (h : View c c.d.a.readByte j s) (fr : Frame c s) (hj : j < 12) :
    View c c.d.a.readByte (j+1) (save c s j) ∧ Frame c (save c s j) := by
  have lt : j < saveCount os.profile := by cases os <;> exact hj
  constructor
  · change MemoryView _ _ _ _ _ (bytes (s.mem.write64 _ _))
    rw [putView _ _ _ (savedFits c.d lt)]
    exact h.save lt
  · have safe : inside (frame c.d.b) (savedAt c.d j) 8 := by
      rw [saveAddr];exact onStack c (by omega) (by decide)
    exact fr.extend (Quic.StreamDropRx.ARM64.MemoryFrame.word
      (allowed := (ARM64.frame c.d.b).Contains) s.mem _ _
      (fun _ hit => HeapAlloc.Registered.offset_in
        (by rw [← frameIs os];exact frameValid c.d) safe hit)) (fun _ hit => .inr hit)

structure Saving (c : Call os) (j pc : Nat) (s : State) : Prop where
  view : View c c.d.a.readByte j s
  frame : Frame c s
  live : s.status = .Running
  sp : s.sp = fp c.d.b
  pcAt : s.pc = address c.d.b.entry pc

theorem savePair (j pc : Nat) (a b : BitVec 5) (h : Saving c j pc s)
    (hj : j+1 < 12) (hi : pc < words.length)
    (dec : instruction pc = .stp .W64 (.gpr a) (.gpr b) (.Offset .sp (BitVec.ofNat 64 (8*j))))
    (lo : reg s a = savedValue c.s j) (up : reg s b = savedValue c.s (j+1)) :
    let t := (save c (save c s j) (j+1)).advancePC
    Route c s [cpu c.d.key pc (some (.write,Offset (fp c.d.b) (8*j),16))] t ∧
    Saving c (j+2) (pc+1) t := by
  obtain ⟨v,f⟩ := saveOne h.view h.frame (by omega)
  obtain ⟨vv,ff⟩ := saveOne v f hj
  have addr : s.sp + BitVec.ofNat 64 (8*j) = savedAt c.d j := by rw [h.sp,saveAddr];rfl
  have addr' : s.sp + BitVec.ofNat 64 (8*j) + 8 = savedAt c.d (j+1) := by
    rw [addr,saveAddr,saveAddr,Nat.mul_add,Nat.mul_one];exact offPlus _ _ 8
  have w (i : Nat) (lt : i < 12) : s.mem.canWrite (savedAt c.d i) 8 = true :=
    h.frame.permits.stackWrite _ _ (by rw [saveAddr];exact onStack c (by omega) (by decide))
  refine ⟨tick hi h.pcAt h.live h.frame.permits.caller dec ?_
    (.inr (onStack c (by omega) (by decide))) ?_,vv,ff,h.live,h.sp,?_⟩
  · change Event.caller s.pc (some (.write,s.sp + BitVec.ofNat 64 (8*j),16)) = _
    rw [h.pcAt,h.sp];rfl
  · change (if !s.spAligned then _ else _) = _
    rw [show s.spAligned = true by
      apply Quic.DerSigGet.ARM64.spAlignedOf
      rw [h.sp,show fp c.d.b = (c.d.b.stack os.profile).base by rw [stackFrame];rfl,stackAlign,profileStack]]
    change (if !(s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*j)) 8 &&
      s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*j) + 8) 8) then _ else _) = _
    rw [show s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*j)) 8 = true by rw [addr];exact w j (by omega),
      show s.mem.canWrite (s.sp + BitVec.ofNat 64 (8*j) + 8) 8 = true by rw [addr'];exact w _ hj]
    change (s.setMem ((s.mem.write64 (s.sp + BitVec.ofNat 64 (8*j)) (reg s a)).write64 (s.sp + BitVec.ofNat 64 (8*j) + 8) (reg s b))).advancePC = _
    rw [addr',addr,lo,up];rfl
  · change s.pc+4 = _
    rw [h.pcAt,nextAddress]

end Quic.HistoryReserve.ARM64
