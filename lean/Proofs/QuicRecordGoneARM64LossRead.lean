import Proofs.QuicRecordGoneARM64Choose
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def pair (p : Buffers) (m : Memory) (v w : Address) :=
  putLocal p (putLocal p m 8 v) 16 w

theorem store_pair (e : Loaded l a) {i : Nat} (h : Prepared a s i 188)
    (mem : t.mem = pair (buffers a) s.mem (conn a) (pn a))
    (keep : ∀ j, reg t j = reg s j) (pc : AtSite a t (callOffset .loss))
    (live : t.status = s.status) (sp : t.sp = s.sp) (fixed : Fixed a t) :
    LossArgs a t i ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  let u := putLocal p s.mem 8 (conn a)
  have st := (local_frame e.geometry s.mem 8 (by decide) (conn a)).trans
    (local_frame e.geometry u 16 (by decide) (pn a))
  have saves := (h.saved.put e.geometry 8 (by decide) (conn a)).put e.geometry 16 (by decide) (pn a)
  have mem' : t.mem = putLocal p u 16 (pn a) := mem
  rw [← mem'] at st saves
  have c : Control a t :=
    ⟨live.trans h.running,sp.trans h.sp,fixed,saves,h.writes.trans (st.weaken fun _ => Or.inr)⟩
  refine ⟨⟨⟨⟨c,pc,(keep _).trans h.base,(keep _).trans h.recPtr,(keep _).trans h.connPtr,
    (keep _).trans h.ack,(keep _).trans h.detail,(keep _).trans h.cursor,(keep _).trans h.remaining⟩,
    (keep _).trans h.stateArg,(keep _).trans h.requestArg,?_⟩,?_,?_⟩,?_⟩
  · rw [mem',local_keep e.geometry _ _ _ (by decide) (by decide) (by decide)]
    exact (local_keep e.geometry _ 8 0 (by decide) (by decide) (by decide) _).trans h.first
  · rw [mem',local_keep e.geometry _ _ _ (by decide) (by decide) (by decide)]
    exact local_written e.geometry _ 8 (by decide) _
  · rw [mem'];exact local_written e.geometry _ 16 (by decide) _
  · exact keep_state st e.geometry.stateValid fun _ state hit => e.geometry.stateApart _ state (stack_in hit)

end Quic.RecordGone.ARM64