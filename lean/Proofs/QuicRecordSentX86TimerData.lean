import Proofs.QuicRecordSentX86TimerCode

namespace Quic.RecordSent.X86_64

open X86
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.DiscardSpace.Registered (timer_slots)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.PTOPeriod (apart extent connectionSize)
open Quic.SetLossTimer.RFC9002 (readSlots)
open Quic.SetLossTimer (spaceLossOffset spaceFlightOffset spaceSentOffset lossTimerOffset)

theorem TimerReady.timer_slot_fit (h : TimerReady a s) (e : Loaded load a) {i : Nat} (fit : i + 8 ≤ 72) :
    let v := SetLossTimer.RFC9002.X86_64.timerStack s + BitVec.ofNat 64 i
    inside (a.b.scratch os.profile) v 8 ∧
      v.toNat = s.regs.rsp.toNat - 64 + i ∧ v.toNat + 8 ≤ 2^64 := by
  have sub := (timer_stack e.geometry).2.1
  let r := timerStack os.profile a.b
  have valid : r.Valid := Nat.le_trans sub.2 e.geometry.scratch
  have b : SetLossTimer.RFC9002.X86_64.timerStack s = r.base := by
    unfold SetLossTimer.RFC9002.X86_64.timerStack;rw [h.sp_eq]
    cases os <;> rfl
  have size : r.size = 72 := by cases os <;> rfl
  have ok : i + 8 ≤ r.size := by rw [size];exact fit
  have inner := inside_offset valid ok (by decide : 0 < 8)
  have lo : 64 ≤ s.regs.rsp.toNat := by
    rw [h.sp_eq];cases os <;> exact (timer_stack e.geometry).1
  have base : r.base.toNat = s.regs.rsp.toNat - 64 := by
    rw [← b]
    change (s.regs.rsp - 64).toNat = _
    rw [BitVec.toNat_sub_of_le (by exact lo)]
    rfl
  dsimp only
  rw [b]
  exact ⟨⟨Nat.le_trans sub.1 inner.1,Nat.le_trans inner.2 sub.2⟩,
    (offset_nat valid ok (by decide : 0 < 8)).trans (congrArg (· + i) base),
    Nat.le_trans inner.2 valid⟩

theorem TimerReady.timer_align (h : TimerReady a s) (e : Loaded load a) :
    s.regs.rsp.toNat % 16 = 8 := by
  rw [h.sp_eq]
  cases os <;> exact e.geometry.child_aligned

theorem TimerReady.timer_slot_extent (h : TimerReady a s) (e : Loaded load a) {i : Nat}
    (fit : i + 8 ≤ 72) (al : i % 8 = 0) :
    extent (SetLossTimer.RFC9002.X86_64.timerStack s + BitVec.ofNat 64 i) 8 := by
  obtain ⟨_,eq,limit⟩ := h.timer_slot_fit e fit
  have aligned := h.timer_align e
  refine ⟨?_,limit⟩
  rw [eq]
  omega

theorem TimerReady.state_frame (h : TimerReady a s) (e : Loaded load a) {b : Address} {len : Nat}
    (fit : inside a.b.arena b len) : apart b len (SetLossTimer.RFC9002.X86_64.timerStack s) 64 := by
  unfold SetLossTimer.RFC9002.X86_64.timerStack;rw [h.sp_eq]
  intro i hi j hj eq
  have hit := offset_in e.geometry.state fit hi
  exact e.geometry.stateApart (r := a.b.stack os.profile) (by simp) _ hit (eq.symm ▸ submem (Geometry.scratchStack os.profile a.b) (timer_stack_address e hj).1)

theorem loss_slot_mem (conn : Address) (i : Fin 3) :
    conn + Space.Registered.result (BitVec.ofNat 64 i.val) + spaceLossOffset ∈ readSlots conn := by
  rw [timer_slots,BitVec.add_assoc]
  match i with
  | 0 => exact List.mem_map.mpr ⟨400,by decide,rfl⟩
  | 1 => exact List.mem_map.mpr ⟨896,by decide,rfl⟩
  | 2 => exact List.mem_map.mpr ⟨1392,by decide,rfl⟩

end Quic.RecordSent.X86_64
