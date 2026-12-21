import Proofs.QuicOnAckARM64TimerChild
import Proofs.QuicOnAckTimerInputs
import Expected.QuicOnAckARM64TimerEnv
import Expected.QuicOnAckARM64TimerRun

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


open Quic.SetLossTimer (lossTimerOffset)
variable {h : TimerStart a s} {e : Loaded l a} {es : List TimerEvent} {m : Bytes}

open Quic.SetLossTimer.RFC9002.ARM64 (ProbeScratch applyStackWords timer_schedule_equal)

theorem stack_permissions (s : Arm64.State) (words : List (Address × Address)) :
    MemoryFrame (fun _ => True) s.mem (applyStackWords s words) := by
  unfold applyStackWords
  suffices ∀ m : Memory, MemoryFrame (fun _ => True) m
      (words.foldl (fun m (p,v) => m.write64 p v) m) from this s.mem
  induction words with
  | nil => exact fun m => MemoryFrame.refl _ m
  | cons head tail ih =>
    intro m
    rw [List.foldl_cons]
    exact (MemoryFrame.word _ _ _ (fun _ _ => trivial)).trans (ih _)

theorem probe_permissions {sp : Address} {m n : Memory} (w : ProbeScratch sp m n) :
    MemoryFrame (fun _ => True) m n := by
  induction w with
  | same => exact MemoryFrame.refl _ _
  | index _ _ ih | result _ _ ih =>
    exact ih.trans (MemoryFrame.word _ _ _ (fun _ _ => trivial))

theorem TimerResult.permissions (r : TimerResult h e u m es t)
    (grant : SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u)) :
    MemoryFrame (fun _ => True) s.mem t.mem := by
  let q := timerCall h e u
  obtain ⟨before,y,ran,scratch,wr,pc,_⟩ := timer_schedule_equal q.load.base s grant.initial
  have apart : SetLossTimer.RFC9002.Outside q.load.base
      (SetLossTimer.RFC9002.ARM64.spaceBase q.load.base)
      (SetLossTimer.RFC9002.ARM64.ptoBase q.load.base) q.load.ret := by
    have sep := grant.layout.separateReturn
    cases os <;> exact sep
  have fy : SetLossTimer.RFC9002.First SetLossTimer.RFC9002.ARM64.advance
      (fun v => some v.pc = some q.load.ret) s y := by
    simp only [Option.some.injEq]
    exact ⟨ran.untilReturn apart,pc.trans grant.link⟩
  have ret : q.load.ret = resume a.b .timer := (timer_ret u).trans ((timer_target e u).2)
  rw [ret] at fy
  rw [r.run.1.unique fy,wr]
  exact ((stack_permissions _ _).trans (probe_permissions scratch)).trans
    (MemoryFrame.word _ _ _ (fun _ _ => trivial))

theorem TimerResult.frame (r : TimerResult h e u m es t)
    (grant : SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u)) :
    MemoryFrame (timerWrite os.profile a.b) s.mem t.mem := by
  have perm := r.permissions grant
  refine ⟨?_,perm.perm,perm.readable⟩
  intro v free
  have same : t.mem.cells v = s.mem.cells v := by
    apply r.output.2.1
    · change ∀ j < 80, v ≠ SetLossTimer.RFC9002.ARM64.frame s + BitVec.ofNat 64 j
      rw [h.frame_eq]
      exact fun j hj eq => free (.inr (eq.symm ▸ timer_stack_address e hj))
    · change ∀ j < 8, v ≠ PTOPeriod.ARM64.ptr s 0 + lossTimerOffset + BitVec.ofNat 64 j
      rw [h.args.1]
      exact fun j hj eq => free (.inl (eq.symm ▸ offset_in e.geometry.state e.geometry.timerWord hj))
  unfold Memory.read8
  rw [same]


end Quic.OnAck.ARM64
