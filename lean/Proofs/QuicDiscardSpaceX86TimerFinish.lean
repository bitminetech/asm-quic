import Proofs.QuicDiscardSpaceX86ExitFrame
import Proofs.QuicDiscardSpaceX86TimerFrame
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {u : TimerPlacement d}

set_option maxHeartbeats 300000
theorem finish_view {m n out : Bytes} {i j : Nat}
    (post : View p n (rearm m i)) (idx : i = j) (mem : out = n) :
    Same p.extent out (rearm m j) := by
  rw [idx] at post
  rw [mem]
  exact post

theorem Cleanable.complete {b : Cpu} (clean : Cleanable a b) {out : Bytes}
    (v : View (buffers a) out (rearm (clear (arena a b) (req a)) (connIndex (bytes a.initial.mem) (buffers a)))) :
    Detailed a.input (requestBytes (bytes a.initial.mem) (buffers a)) out := by
  have index : connIndex (bytes a.initial.mem) (buffers a) = (req a).connection := by
    unfold connIndex req
    simp only [DropSpaceRecords.decode]
  exact clean out (finish_view v index rfl)

theorem TimerStart.finish (h : TimerStart a s) (e : Loaded l a)
    {m : Bytes}
    (v : View (buffers a) (arena a s) m)
    (admit : SetLossTimer.RFC9002.X86_64.Admitted (timerCall h e u)) :
    ∃ es t w, TimerResult h e u m es t ∧
      Steps (buffers a).entry (returnTrace (buffers a)) t w ∧ Returned a w ∧
      View (buffers a) (arena a w) (rearm m (connIndex (bytes a.initial.mem) (buffers a))) := by
  obtain ⟨es,t,r⟩ := h.checked_timer e u v admit
  obtain ⟨w,path,ret,same⟩ := return_run e r.control r.pc r.status
  have post := r.effect v
  have mem : arena a w = arena a t := by unfold arena;rw [same]
  exact ⟨es,t,w,r,path,ret,mem.symm ▸ post⟩

end Quic.DiscardSpace.Machine.X86_64
