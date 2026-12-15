import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64FinOp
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

def seenTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 164,4,[(.read,streamAddress p k + 200,8)]⟩,
   ⟨pcAt p 168,4,[]⟩]

theorem seenTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ seenTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [seenTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 164 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 200 8 (by decide) (by decide))
  · apply siteBound g 168 (by decide)
    simp

theorem seen (e : Loaded l a) (ctl : Control a s) (pc : Located a s 164)
    (view : View (buffers a) (arena a s) m) (base : reg s 9 = streamPtr a) :
    ∃ t, Segment a d (seenTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if finSeen (streamKey a) m = true then 172 else 200) ∧
      Control a t ∧ bytes t.mem = bytes s.mem ∧ reg t 9 = streamPtr a := by
  let p := buffers a
  let k := streamKey a
  have safe := seenTraceSafe e.geometry (tableFit a)
  let u := scalar s 41
  let t := scalar u 42
  have grant : Grant s 41 := by
    change s.mem.canRead (reg s 9 + 200) 8 = true
    rw [base];exact fieldRead e ctl 200 (by decide)
  have word : reg u 10 = readWord m (ranges k) := by
    change s.mem.read64 (reg s 9 + 200) = _
    rw [base];exact readField e view 200 (by decide)
  have cu : Control a u := ctl.put 10 (by decide) (s.mem.read64 (reg s 9 + 200))
  have pu : u.pc = pcAt p 168 := nextPC (show s.pc = pcAt p 164 from pc)
  have path : Steps p.entry p.heapEntry (seenTrace p k) s t := by
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨41,by decide⟩ (ctl.image e) ctl.live pc grant
      (scalarStep (s := u) ⟨42,by decide⟩ (cu.image e) cu.live pu trivial (.stop t))
    simpa only [seenTrace,observe,base] using exec
  have branch : t = if finSeen (streamKey a) m = true then u.advancePC else u.setPC (u.pc+32) := by
    unfold t;rw [seen_effect,word];rfl
  refine ⟨t,Segment.straight path safe,?_⟩
  rw [branch];split
  · exact ⟨nextPC pu,cu.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,rfl,base⟩
  · refine ⟨?_,cu.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,rfl,base⟩
    change u.pc + 32 = pcAt p 200
    rw [pu,pcAt,pcAt];bv_omega

end Quic.StreamAdvance.ARM64
