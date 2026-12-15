import Expected.QuicStreamAdvanceX86Checked
import Proofs.QuicStreamAdvanceX86Permission
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}


variable {t u : Cpu} {xs ys : List Event}

theorem Checked.full (srv : Services a d) (e : Loaded l a) (check : Checked a d xs s t) :
    FullSteps (buffers a).entry ((buffers a).rangesPC os.profile) (buffers a).heapEntry xs s t := by
  induction check with
  | straight path _ => exact path.full
  | release c extent reads writes exec state request entry path back => exact (embed_callee path).full
  | remove station same entry state request path _ back =>
    rw [← (remove_pos e srv).2.1]
    exact removeFull path
  | append _ _ ih jh => exact ih.append jh

structure Segment (a : Invocation os) (d : Load os.profile) (xs : List Event) (s t : Cpu) : Prop where
  checked : Checked a d xs s t
  allowed : ∀ ev ∈ xs, eventAllowed os.profile (buffers a) ev

theorem Segment.append (x : Segment a d xs s t) (y : Segment a d ys t u) :
    Segment a d (xs ++ ys) s u :=
  ⟨x.checked.append y.checked,fun ev h => (List.mem_append.mp h).elim
    (x.allowed ev) (y.allowed ev)⟩

theorem Segment.straight (path : Steps (buffers a).entry (buffers a).heapEntry xs s t)
    (bounds : ∀ ev ∈ xs, ((buffers a).code os.profile).Contains ev.pc ∧
      eventAllowed os.profile (buffers a) ev) : Segment a d xs s t :=
  ⟨.straight path (fun ev h => (bounds ev h).1),fun ev h => (bounds ev h).2⟩

end Quic.StreamAdvance.X86_64
