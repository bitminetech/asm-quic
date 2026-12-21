import Proofs.QuicOnAckARM64TimerCode
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckARM64TimerEnv
import Expected.QuicOnAckARM64TimerRun
import Proofs.QuicSetLossTimerRFCARM64Baseline
namespace Quic.OnAck.ARM64

open Arm64
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.ARM64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}



open Quic.PTOPeriod (apart extent connectionSize)
open Quic.SetLossTimer.RFC9002 (readSlots)
open Quic.SetLossTimer (spaceLossOffset spaceFlightOffset spaceSentOffset lossTimerOffset)

theorem TimerStart.timer_slot_fit (h : TimerStart a s) (e : Loaded l a) {i : Nat} (fit : i + 8 ≤ 80) :
    let v := SetLossTimer.RFC9002.ARM64.frame s + BitVec.ofNat 64 i
    inside ((buffers a).scratch os.profile) v 8 ∧
      v.toNat = s.sp.toNat - 80 + i ∧ v.toNat + 8 ≤ 2^64 := by
  have sub := (timer_stack e.geometry).2.1
  let r := timerStack os.profile (buffers a)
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

theorem TimerStart.timer_align (h : TimerStart a s) (e : Loaded l a) :
    s.sp.toNat % 16 = 0 := by
  rw [h.sp_eq]
  cases os <;> exact e.geometry.nested_aligned

theorem TimerStart.timer_slot_extent (h : TimerStart a s) (e : Loaded l a) {i : Nat}
    (fit : i + 8 ≤ 80) (al : i % 8 = 0) :
    extent (SetLossTimer.RFC9002.ARM64.frame s + BitVec.ofNat 64 i) 8 := by
  obtain ⟨_,eq,limit⟩ := h.timer_slot_fit e fit
  have aligned := h.timer_align e
  refine ⟨?_,limit⟩
  rw [eq]
  omega

theorem TimerStart.state_frame (h : TimerStart a s) (e : Loaded l a) {b : Address} {len : Nat}
    (fit : inside (buffers a).state b len) : apart b len (SetLossTimer.RFC9002.ARM64.frame s) 80 := by
  rw [h.frame_eq]
  intro i hi j hj eq
  have hit := offset_in e.geometry.state fit hi
  exact (List.pairwise_cons.mp e.geometry.apart).1 (a.b.stack os.profile) (by simp) _ hit (eq.symm ▸ submem (Geometry.scratchStack _ _) (timer_stack_address e hj).1)

theorem loss_slot_mem (conn : Address) (i : Fin 3) :
    conn + Space.Registered.result (BitVec.ofNat 64 i.val) + spaceLossOffset ∈ readSlots conn := by
  rw [timer_slots,BitVec.add_assoc]
  match i with
  | 0 => exact List.mem_map.mpr ⟨400,by decide,rfl⟩
  | 1 => exact List.mem_map.mpr ⟨896,by decide,rfl⟩
  | 2 => exact List.mem_map.mpr ⟨1392,by decide,rfl⟩

open Quic.SetLossTimer.RFC9002.ARM64 (TimerExecutionEntry)

theorem TimerStart.timer_entry (h : TimerStart a s) (e : Loaded l a) (env : TimerEnv a u) :
    TimerExecutionEntry u.load.base s := by
  have inputs (v) (hit : v ∈ readSlots (PTOPeriod.ARM64.ptr s 0)) : s.mem.canRead v 8 = true := by
    rw [h.args.1] at hit
    obtain ⟨f,_⟩ := e.geometry.timer_read hit
    exact h.writes.read e _ _ (.inl f)
  have frameRead (i : Nat) (fit : i+8 ≤ 80) :
      s.mem.canRead (SetLossTimer.RFC9002.ARM64.frame s + BitVec.ofNat 64 i) 8 = true :=
    h.writes.read e _ _ (.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) (h.timer_slot_fit e fit).1))))
  have preEntry : SetLossTimer.RFC9002.ARM64.PrefixEntry u.load.base s := by
    refine ⟨env.timer_live h,h.pc.trans (timer_target e u).1.symm,h.running,h.timer_align e,?_,
      env.timer_text.stack h e⟩
    intro i
    rw [MemoryFrame.writeable h.writes]
    exact e.writable _ _ (.inr (h.timer_slot_fit e (i := 8*i.val) (by omega)).1)
  have scan : SetLossTimer.RFC9002.ARM64.LossScanEntry u.load.base s := by
    refine ⟨⟨preEntry,env.space_live h,env.space_text.stack h e,frameRead 48 (by decide)⟩,
      ?_,frameRead 56 (by decide),fun i => inputs _ (loss_slot_mem _ i)⟩
    rw [h.args.1]
    exact h.state_frame e (e.geometry.connRegion)
  refine ⟨scan,env.period_live h,env.period_text.stack h e,?_,
    h.timer_slot_extent e (i:=48) (by decide) (by decide),
    h.timer_slot_extent e (i:=56) (by decide) (by decide),?_,?_,?_,?_,
    fun i => frameRead (8*i.val) (by omega),inputs⟩
  · rw [h.args.1]
    exact (timerLease e.geometry).connExtent
  · rw [h.args.2]
    exact h.state_frame e (e.geometry.clockAccess)
  · rw [h.args.1]
    exact env.timer_text.deadline e
  · rw [h.args.1,MemoryFrame.writeable h.writes]
    exact e.writable _ _ (.inl e.geometry.timerWord)
  · rw [h.args.2]
    exact h.writes.read e _ _ (.inl e.geometry.clockAccess)

theorem TimerStart.enter_timer (h : TimerStart a s) (e : Loaded l a) (env : TimerEnv a u) :
    SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u) :=
  h.timer_entry_proof e env.image env.wrapper (h.timer_entry e env)


end Quic.OnAck.ARM64
