import Proofs.QuicDiscardSpaceARM64ExitFrame
import Proofs.QuicDiscardSpaceARM64TimerFrame
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

set_option maxHeartbeats 300000
theorem finish_view {m n out : Bytes} {i j : Nat}
    (post : View p n (rearm m i)) (idx : i = j) (mem : out = n) :
    Same p.extent out (rearm m j) := by
  rw [idx] at post
  rw [mem]
  exact post

theorem Cleanable.complete {b : State} (clean : Cleanable a b) {out : Bytes}
    (v : View (buffers a) out (rearm (clear (arena a b) (req a)) (connIndex (bytes a.initial.mem) (buffers a)))) :
    Detailed a.input (requestBytes (bytes a.initial.mem) (buffers a)) out := by
  have index : connIndex (bytes a.initial.mem) (buffers a) = (req a).connection := by
    unfold connIndex req
    simp only [DropSpaceRecords.decode]
  exact clean out (finish_view v index rfl)

theorem TimerStart.finish (h : TimerStart a s) (e : Loaded l a)
    {m : Bytes}
    (v : View (buffers a) (arena a s) m)
    (admit : SetLossTimer.RFC9002.ARM64.Admitted (timerCall h e u)) :
    ∃ es t w, TimerResult h e u m es t ∧
      Steps (buffers a).entry (returnTrace (buffers a)) t w ∧ Returned a w ∧
      View (buffers a) (arena a w) (rearm m (connIndex (bytes a.initial.mem) (buffers a))) := by
  obtain ⟨es,t,r⟩ := h.checked_timer e u v admit
  obtain ⟨w,path,ret,same⟩ := return_run e (r.control admit) r.pc r.status
  have post := r.effect v
  have mem : arena a w = arena a t := by unfold arena;rw [same]
  exact ⟨es,t,w,r,path,ret,mem.symm ▸ post⟩

end Quic.DiscardSpace.Machine.ARM64
