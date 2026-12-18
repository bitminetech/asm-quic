import Proofs.QuicRecordSentARM64TimerCode

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.DiscardSpace.Registered (timer_slots)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.PTOPeriod (apart extent connectionSize)
open Quic.SetLossTimer.RFC9002 (readSlots)
open Quic.SetLossTimer (spaceLossOffset spaceFlightOffset spaceSentOffset lossTimerOffset)

theorem TimerReady.timer_slot_fit (h : TimerReady a s) (e : Loaded load a) {i : Nat} (fit : i + 8 ≤ 80) :
    let v := SetLossTimer.RFC9002.ARM64.frame s + BitVec.ofNat 64 i
    inside (a.b.scratch os.profile) v 8 ∧
      v.toNat = s.sp.toNat - 80 + i ∧ v.toNat + 8 ≤ 2^64 := by
  have sub := (timer_stack e.geometry).2.1
  let r := timerStack os.profile a.b
  have valid : r.Valid := Nat.le_trans sub.2 e.geometry.scratch
  have b : SetLossTimer.RFC9002.ARM64.frame s = r.base := by
    rw [h.frame_eq]
    cases os <;> rfl
  have size : r.size = 80 := by cases os <;> rfl
  have ok : i + 8 ≤ r.size := by rw [size];exact fit
  have inner := inside_offset valid ok (by decide : 0 < 8)
  have lo : 80 ≤ s.sp.toNat := by
    rw [h.sp_eq];cases os <;> exact (timer_stack e.geometry).1
  have base : r.base.toNat = s.sp.toNat - 80 := by
    rw [← b]
    change (s.sp - 80).toNat = _
    rw [BitVec.toNat_sub_of_le (by exact lo)]
    rfl
  dsimp only
  rw [b]
  exact ⟨⟨Nat.le_trans sub.1 inner.1,Nat.le_trans inner.2 sub.2⟩,
    (offset_nat valid ok (by decide : 0 < 8)).trans (congrArg (· + i) base),
    Nat.le_trans inner.2 valid⟩

theorem TimerReady.timer_align (h : TimerReady a s) (e : Loaded load a) :
    s.sp.toNat % 16 = 0 := by
  rw [h.sp_eq]
  cases os <;> exact e.geometry.child_aligned

theorem TimerReady.timer_slot_extent (h : TimerReady a s) (e : Loaded load a) {i : Nat}
    (fit : i + 8 ≤ 80) (al : i % 8 = 0) :
    extent (SetLossTimer.RFC9002.ARM64.frame s + BitVec.ofNat 64 i) 8 := by
  obtain ⟨_,eq,limit⟩ := h.timer_slot_fit e fit
  have aligned := h.timer_align e
  refine ⟨?_,limit⟩
  rw [eq]
  omega

theorem TimerReady.state_frame (h : TimerReady a s) (e : Loaded load a) {b : Address} {len : Nat}
    (fit : inside a.b.arena b len) : apart b len (SetLossTimer.RFC9002.ARM64.frame s) 80 := by
  rw [h.frame_eq]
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

open Quic.SetLossTimer.RFC9002.ARM64 (TimerExecutionEntry)

theorem TimerReady.timer_entry (h : TimerReady a s) (e : Loaded load a) (env : Loaded load a) :
    TimerExecutionEntry a.calls.timer.base s := by
  have inputs (v) (hit : v ∈ readSlots (PTOPeriod.ARM64.ptr s 0)) : s.mem.canRead v 8 = true := by
    rw [h.args.1] at hit
    obtain ⟨i,f⟩ := e.input.timer_read e.geometry hit
    exact h.held.frame.readable _ _ (e.readable _ _ (.inr (.inl (f.hit))))
  have frameRead (i : Nat) (fit : i+8 ≤ 80) :
      s.mem.canRead (SetLossTimer.RFC9002.ARM64.frame s + BitVec.ofNat 64 i) 8 = true :=
    h.held.frame.readable _ _ (e.readable _ _ (.inr (.inr (Geometry.inStack (h.timer_slot_fit e fit).1))))
  have preEntry : SetLossTimer.RFC9002.ARM64.PrefixEntry a.calls.timer.base s := by
    refine ⟨env.timer_live h,h.pc.trans e.located.timer,h.held.live,h.timer_align e,?_,
      env.timer_text.stack h e⟩
    intro i
    rw [h.held.frame.writeable]
    exact e.writable _ _ (.inr (h.timer_slot_fit e (i := 8*i.val) (by omega)).1)
  have scan : SetLossTimer.RFC9002.ARM64.LossScanEntry a.calls.timer.base s := by
    refine ⟨⟨preEntry,env.space_live h,env.space_text.stack h e,frameRead 48 (by decide)⟩,
      ?_,frameRead 56 (by decide),fun i => inputs _ (loss_slot_mem _ i)⟩
    rw [h.args.1]
    exact h.state_frame e (e.input.connArea e.geometry)
  refine ⟨scan,env.period_live h,env.period_text.stack h e,?_,
    h.timer_slot_extent e (i:=48) (by decide) (by decide),
    h.timer_slot_extent e (i:=56) (by decide) (by decide),?_,?_,?_,?_,
    fun i => frameRead (8*i.val) (by omega),inputs⟩
  · rw [h.args.1]
    exact (timerLease e.input e.geometry).connExtent
  · rw [h.args.2]
    exact h.state_frame e ((e.input.clockField e.geometry).hit)
  · rw [h.args.1]
    exact env.timer_text.deadline e
  · rw [h.args.1,h.held.frame.writeable]
    exact e.writable _ _ (.inl ((e.input.connField e.geometry (d := 2304) (by decide) (by decide)).hit))
  · rw [h.args.2]
    exact h.held.frame.readable _ _ (e.readable _ _ (.inr (.inl ((e.input.clockField e.geometry).hit))))

end Quic.RecordSent.ARM64
