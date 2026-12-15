import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64WriteFlags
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

def flagTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 188,4,[(.read,streamAddress p k + 48,8)]⟩,
   ⟨pcAt p 192,4,[]⟩]

theorem flagTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ flagTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [flagTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 188 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 48 8 (by decide) (by decide))
  · apply siteBound g 192 (by decide)
    simp

def recordTrace (p : Buffers) (k : Nat) := flagTrace p k ++ writeFlagsTrace p k

theorem recordFin (e : Loaded l a) (ctl : Control a s) (pc : Located a s 188)
    (view : View (buffers a) (arena a s) m) (base : reg s 9 = streamPtr a) :
    ∃ t, Segment a d (recordTrace (buffers a) (streamKey a)) s t ∧
      Located a t 200 ∧ Control a t ∧
      View (buffers a) (arena a t) ((markFin (streamKey a) m).apply m) := by
  let p := buffers a
  let k := streamKey a
  let old := readWord m (flagsField k)
  let value := old ||| 64
  have safe := flagTraceSafe e.geometry (tableFit a)
  let u := scalar s 47
  let w := scalar u 48
  have grant : Grant s 47 := by
    change s.mem.canRead (reg s 9 + 48) 8 = true
    rw [base];exact fieldRead e ctl 48 (by decide)
  have prev : reg u 10 = old := by
    change s.mem.read64 (reg s 9 + 48) = _
    rw [base];exact readField e view 48 (by decide)
  have word : reg w 10 = value := by change reg u 10 ||| 64 = _; rw [prev]
  have pu : u.pc = pcAt p 192 := nextPC (show s.pc = pcAt p 188 from pc)
  have pw : Located a w 196 := nextPC pu
  have cu : Control a u := ctl.put 10 (by decide) (s.mem.read64 (reg s 9 + 48))
  have cw : Control a w := cu.put 10 (by decide) (reg u 10 ||| 64)
  have path : Steps p.entry p.heapEntry (flagTrace p k) s w := by
    have img := ctl.image e
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨47,by decide⟩ img ctl.live pc grant
      (scalarStep (s := u) ⟨48,by decide⟩ img cu.live pu trivial (.stop w))
    simpa only [flagTrace,observe,base] using exec
  obtain ⟨t,run,pt,ct,vt,_⟩ := writeFlags (d := d) e cw pw view base word
  exact ⟨t,(Segment.straight path safe).append run,pt,ct,vt⟩

end Quic.StreamAdvance.ARM64
