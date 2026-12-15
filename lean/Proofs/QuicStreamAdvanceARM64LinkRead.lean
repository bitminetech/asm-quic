import Proofs.QuicStreamAdvanceChunkNext
import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Mark
import Expected.QuicStreamAdvanceARM64Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveARM64Baseline


namespace Quic.StreamAdvance.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : State}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
variable {p : Buffers} {t : State} {m : Bytes} {i : Nat}

def linkTrace (p : Buffers) (off : Nat) : List Event :=
  [⟨pcAt p 132,4,[(.read,chunkPtr p off,8)]⟩]

theorem linkTraceSafe (g : Geometry os.profile p) {off : Nat} (fit : off + 8 ≤ p.extent) :
    ∀ ev ∈ linkTrace p off, localEvent os.profile p ev := by
  intro ev mem
  simp only [linkTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 132 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (inside_offset g.stateValid fit (by decide))

theorem readLink (e : Loaded l a) (ctl : Control a s) (pc : Located a s 132)
    (view : View (buffers a) (arena a s) m)
    {off : Nat} (held : Held a s off)
    (ptr : reg s 11 = chunkPtr (buffers a) off)
    (fit : off + 8 ≤ (buffers a).extent) {v : Nat} (link : readLE m off 8 = v) :
    ∃ t, Segment a d (linkTrace (buffers a) off) s t ∧ Located a t 136 ∧ Control a t ∧
      bytes t.mem = bytes s.mem ∧ Held a t off ∧
      reg t 11 = BitVec.ofNat 64 v := by
  let p := buffers a
  have safe := linkTraceSafe e.geometry fit
  have next := (view.le fit).trans link
  let t := scalar s 33
  have path : Steps p.entry p.heapEntry (linkTrace p off) s t := by
    have grant : Grant s 33 := by
      change s.mem.canRead (reg s 11) 8 = true
      rw [ptr];exact ctl.read e _ _ (Or.inl (state_inside e.geometry.stateValid fit (by decide)))
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨33,by decide⟩ (ctl.image e) ctl.live pc grant (.stop t)
    simpa only [observe,linkTrace,ptr] using exec
  refine ⟨t,Segment.straight path safe,nextPC (show s.pc = pcAt p 132 from pc),?_,rfl,
    ⟨held.base,held.offset,held.state⟩,?_⟩
  · exact ctl.put 11 (by decide) (s.mem.read64 (reg s 11))
  · change s.mem.read64 (reg s 11) = _
    rw [ptr]
    have eq := (read_arena s.mem e.geometry.stateValid fit).trans next
    exact BitVec.eq_of_toNat_eq (eq.trans (by rw [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show v < 2^64 from link ▸ StreamDrop.readLE_bound _ _ _)]))

end Quic.StreamAdvance.ARM64
