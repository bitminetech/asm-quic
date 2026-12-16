import Proofs.QuicConfirmARM64FreeSetup
import Proofs.QuicConfirmARM64Finish
import Proofs.QuicDiscardSpaceWord

namespace Quic.Confirm.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

set_option maxHeartbeats 540000

def clearTrace (a : Invocation os) : List Event :=
  let p := buffers a
  [⟨p.entry+92,4,[(.write,connection a+2032,8)]⟩] ++ finishTrace p

theorem clear_run (e : Loaded l a) (h : FreeReturn a s) :
    ∃ u, Steps (buffers a).entry (clearTrace a) s u ∧ Returned a u ∧
      View (buffers a) (arena a u) (DropSpaceRecords.writeWord (arena a s) (index a+2032) 0) := by
  let p := buffers a
  have field := tlsField a
  have image := h.image e
  let t := scalar s 23
  have pct : t.pc = p.entry + 96 := by
    change s.pc + 4 = _
    have before : s.pc = p.entry + 92 := h.pc
    rw [before,BitVec.add_assoc]; rfl
  have ptr : reg s 19 = connection a := h.connPtr
  have gw : Grant s 23 := by
    change s.mem.canWrite (reg s 19+2032) 8 = true
    rw [ptr,h.writes.writeable]
    exact e.writable _ _ (.inl (field.area e.geometry))
  have mem : t.mem = s.mem.write64 (connection a+2032) 0 := by
    rw [← ptr];rfl
  have path := scalarStep (s := s) ⟨23,by decide⟩ image h.running h.pc gw
    (.stop t)
  obtain ⟨ctrl,view⟩ := Control.store (orig := arena a s) h.toControl e (fun _ _ => rfl) field 0 mem
    h.running h.sp h.fixed
  obtain ⟨u,tail,ret,same⟩ := finish_run e ctrl pct
  refine ⟨u,?_,ret,?_⟩
  · simpa only [clearTrace,observe,ptr] using path.append tail
  unfold arena
  rw [same]
  rw [DiscardSpace.Registered.word_bytes] at view
  exact view

end Quic.Confirm.Machine.ARM64
