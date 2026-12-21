import Proofs.QuicOnAckX86TimerView
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckX86TimerEnv
import Expected.QuicOnAckX86TimerRun

namespace Quic.OnAck.X86_64

open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

open Quic.StreamFree.Registered (readsImage)
open Quic.OnLossTimer.Registered (timer_slot timer_slots publicSlots public_slot_bounds match_public)
open Quic.TPWrite.X86_64 (read_word)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {u : TimerPlacement a.calls}

theorem timer_region (e : Loaded l a) {v : Address}
    (hit : (v ∈ SetLossTimer.RFC9002.X86_64.scratch (childSP os.profile (buffers a)) ∨ v = (childSP os.profile (buffers a)))) (i : Nat) (hi : i < 8) :
    (timerStack os.profile (buffers a)).Contains (v + BitVec.ofNat 64 i) := by
  have small : ∃ j : Nat, j + 8 ≤ 72 ∧ v = ((childSP os.profile (buffers a)) - 64) + BitVec.ofNat 64 j := by
    generalize (childSP os.profile (buffers a)) = sp at hit ⊢
    simp only [SetLossTimer.RFC9002.X86_64.scratch,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)|rfl
    · exact ⟨0,by decide,by bv_omega⟩
    · exact ⟨8,by decide,by bv_omega⟩
    · exact ⟨16,by decide,by bv_omega⟩
    · exact ⟨24,by decide,by bv_omega⟩
    · exact ⟨32,by decide,by bv_omega⟩
    · exact ⟨40,by decide,by bv_omega⟩
    · exact ⟨48,by decide,by bv_omega⟩
    · exact ⟨56,by decide,by bv_omega⟩
    · exact ⟨64,by decide,by bv_omega⟩
  obtain ⟨j,fit,eq⟩ := small
  let st := timerStack os.profile (buffers a)
  have valid : st.Valid := Nat.le_trans (timer_stack e.geometry).2.1.2 e.geometry.scratch
  have b : st.base = (childSP os.profile (buffers a)) - 64 := by cases os <;> rfl
  have sz : st.size = 72 := by cases os <;> rfl
  rw [eq,← b]
  exact offset_in valid (inside_offset valid (by rw [sz]; exact fit) (by omega)) hi

theorem TimerStart.timer_read (h : TimerStart a s) (e : Loaded l a) :
    ∀ v, SetLossTimer.RFC9002.X86_64.reads s v → ∀ i < 8, a.readable (v + BitVec.ofNat 64 i) := by
  have sp : s.regs.rsp = (childSP os.profile (buffers a)) := by rw [h.sp]
  intro v hit i hi
  unfold SetLossTimer.RFC9002.X86_64.reads at hit
  rw [sp,h.conn,h.now] at hit
  apply (e.readable _ ?_).1
  rcases hit with stack|ret|rfl|slot
  · exact .inr (.inr (.inr (submem (Geometry.scratchStack _ _) (timer_below e.geometry (timer_region e (.inl stack) i hi)).1)))
  · exact .inr (.inr (.inr (submem (Geometry.scratchStack _ _) (timer_below e.geometry (timer_region e (.inr ret) i hi)).1)))
  · exact .inl (offset_in e.geometry.state (e.geometry.clockAccess) hi)
  · exact .inl ((timerLease e.geometry).readsRFC v slot i hi)

theorem TimerStart.timer_write (h : TimerStart a s) (e : Loaded l a) :
    ∀ v, SetLossTimer.RFC9002.X86_64.writes s v → ∀ i < 8, a.writable (v + BitVec.ofNat 64 i) := by
  have sp : s.regs.rsp = (childSP os.profile (buffers a)) := by rw [h.sp]
  intro v hit i hi
  unfold SetLossTimer.RFC9002.X86_64.writes at hit
  rw [sp,h.conn] at hit
  apply (e.writable _ ?_).1
  rcases hit with stack|rfl
  · exact .inr (timer_below e.geometry (timer_region e (.inl stack) i hi)).1
  · exact .inl ((timerLease e.geometry).writeTimer i hi)


end Quic.OnAck.X86_64
