import Proofs.QuicDiscardSpaceRISCV64ExitFrame
import Proofs.QuicDiscardSpaceRISCV64TimerFrame
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {d : Children l} {u : TimerPlacement d}

set_option maxHeartbeats 300000
theorem finish_view {m n out : Bytes} {i j : Nat}
    (post : View p n (rearm m i)) (idx : i = j) (mem : out = n) :
    Same p.extent out (rearm m j) := by
  rw [idx] at post
  rw [mem]
  exact post

theorem Cleanable.complete {b : RAMMachine} (clean : Cleanable a b) {out : Bytes}
    (v : View (buffers a) out (rearm (clear (arena a b) (req a)) (connIndex (bytes a a.initial) (buffers a)))) :
    Detailed a.input (requestBytes (bytes a a.initial) (buffers a)) out := by
  have index : connIndex (bytes a a.initial) (buffers a) = (req a).connection := by
    unfold connIndex req
    simp only [DropSpaceRecords.decode]
  exact clean out (finish_view v index rfl)

theorem TimerStart.finish (h : TimerStart a s) (e : Loaded l a)
    {m : Bytes}
    (v : View (buffers a) (arena a s) m)
    (admit : SetLossTimer.RFC9002.RISCV64.Admitted (timerCall h e u)) :
    ∃ es t w, TimerResult h e u m es t ∧
      Steps (buffers a).entry (returnTrace (buffers a)) t w ∧ Returned a w ∧
      View (buffers a) (arena a w) (rearm m (connIndex (bytes a a.initial) (buffers a))) := by
  obtain ⟨es,t,r⟩ := h.checked_timer e u v admit
  obtain ⟨w,path,ret,same⟩ := return_run e r.control r.pc r.status
  have post := r.effect v
  have mem : arena a w = arena a t := by unfold arena;rw [same]
  exact ⟨es,t,w,r,path,ret,mem.symm ▸ post⟩

end Quic.DiscardSpace.Machine.RISCV64
