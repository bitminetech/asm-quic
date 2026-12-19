import Proofs.QuicOnLossTimerX86TimerView
import Proofs.QuicOnLossTimerTimerInputs
import Expected.QuicOnLossTimerX86TimerEnv
import Expected.QuicOnLossTimerX86TimerRun

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu}


open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : ArmSite} {u : TimerPlacement a.calls k}

theorem timer_region (e : Loaded l a) {v : Address}
    (hit : (v ∈ SetLossTimer.RFC9002.X86_64.scratch ((buffers a).childSP os.profile) ∨ v = ((buffers a).childSP os.profile))) (i : Nat) (hi : i < 8) :
    (timerStack os.profile (buffers a)).Contains (v + BitVec.ofNat 64 i) := by
  have small : ∃ j : Nat, j + 8 ≤ 72 ∧ v = (((buffers a).childSP os.profile) - 64) + BitVec.ofNat 64 j := by
    generalize ((buffers a).childSP os.profile) = sp at hit ⊢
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
  have b : st.base = ((buffers a).childSP os.profile) - 64 := by cases os <;> rfl
  have sz : st.size = 72 := by cases os <;> rfl
  rw [eq,← b]
  exact offset_in valid (inside_offset valid (by rw [sz]; exact fit) (by omega)) hi

theorem TimerStart.timer_read (h : TimerStart a k s) (e : Loaded l a) :
    ∀ v, SetLossTimer.RFC9002.X86_64.reads s v → ∀ i < 8, a.readable (v + BitVec.ofNat 64 i) := by
  have sp : s.regs.rsp = ((buffers a).childSP os.profile) := by rw [h.sp]
  intro v hit i hi
  unfold SetLossTimer.RFC9002.X86_64.reads at hit
  rw [sp,h.conn,h.now] at hit
  apply (e.readable _ ?_).1
  rcases hit with stack|ret|rfl|slot
  · exact .inr (.inr (submem (Geometry.scratchStack _ _) (timer_below e.geometry (timer_region e (.inl stack) i hi)).1))
  · exact .inr (.inr (submem (Geometry.scratchStack _ _) (timer_below e.geometry (timer_region e (.inr ret) i hi)).1))
  · exact .inr (.inl (offset_in e.geometry.state (e.geometry.clock) hi))
  · exact .inr (.inl ((timerLease e.geometry).readsRFC v slot i hi))

theorem TimerStart.timer_write (h : TimerStart a k s) (e : Loaded l a) :
    ∀ v, SetLossTimer.RFC9002.X86_64.writes s v → ∀ i < 8, a.writable (v + BitVec.ofNat 64 i) := by
  have sp : s.regs.rsp = ((buffers a).childSP os.profile) := by rw [h.sp]
  intro v hit i hi
  unfold SetLossTimer.RFC9002.X86_64.writes at hit
  rw [sp,h.conn] at hit
  apply (e.writable _ ?_).1
  rcases hit with stack|rfl
  · exact .inr (timer_below e.geometry (timer_region e (.inl stack) i hi)).1
  · exact .inl ((timerLease e.geometry).writeTimer i hi)


end Quic.OnLossTimer.X86_64
