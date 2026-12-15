import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Seen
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

def coveredTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 172,4,[(.read,streamAddress p k + 112,8)]⟩,
   ⟨pcAt p 176,4,[(.read,streamAddress p k + 96,8)]⟩,
   ⟨pcAt p 180,4,[]⟩,
   ⟨pcAt p 184,4,[]⟩]

theorem coveredTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ coveredTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [coveredTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · apply siteBound g 172 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 112 8 (by decide) (by decide))
  · apply siteBound g 176 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 96 8 (by decide) (by decide))
  · apply siteBound g 180 (by decide)
    simp
  · apply siteBound g 184 (by decide)
    simp

theorem covered (e : Loaded l a) (ctl : Control a s) (pc : Located a s 172)
    (view : View (buffers a) (arena a s) m) (base : reg s 9 = streamPtr a) :
    ∃ t, Segment a d (coveredTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if (frontier (streamKey a) m).toNat < readLE m (writtenField (streamKey a)) 8 then 200 else 188) ∧
      Control a t ∧ bytes t.mem = bytes s.mem ∧ reg t 9 = streamPtr a := by
  let p := buffers a
  let k := streamKey a
  have safe := coveredTraceSafe e.geometry (tableFit a)
  let f := frontier (streamKey a) m
  let written := readWord m (writtenField (streamKey a))
  have count : written.toNat = readLE m (writtenField (streamKey a)) 8 := wordNat _ _
  let u := scalar s 43
  let v := scalar u 44
  let w := scalar v 45
  let t := scalar w 46
  have b : reg u 9 = streamPtr a := base
  have ack : reg v 10 = f := by
    change s.mem.read64 (reg s 9 + 112) = _
    rw [base];exact readField e view 112 (by decide)
  have size : reg v 11 = written := by
    change s.mem.read64 (reg u 9 + 96) = _
    rw [b];exact readField e view 96 (by decide)
  have cu : Control a u := ctl.put 10 (by decide) (s.mem.read64 (reg s 9 + 112))
  have cv : Control a v := cu.put 11 (by decide) (s.mem.read64 (reg u 9 + 96))
  have cmp : w = (v.setPState (Quic.RangesRemove.ARM64.compareFlags (reg v 10) (reg v 11))).advancePC :=
    cmp_effect v 10 11
  have fl : w.pstate = Quic.RangesRemove.ARM64.compareFlags f written := by rw [cmp,ack,size];rfl
  have cw : Control a w := by rw [cmp];exact cv.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl
  have pu : u.pc = pcAt p 176 := nextPC (show s.pc = pcAt p 172 from pc)
  have pv : v.pc = pcAt p 180 := nextPC pu
  have pw : w.pc = pcAt p 184 := by rw [cmp];exact nextPC pv
  have ga : Grant s 43 := by
    change s.mem.canRead (reg s 9 + 112) 8 = true
    rw [base];exact fieldRead e ctl 112 (by decide)
  have gb : Grant u 44 := by
    change s.mem.canRead (reg u 9 + 96) 8 = true
    rw [b];exact fieldRead e ctl 96 (by decide)
  have path : Steps p.entry p.heapEntry (coveredTrace p k) s t := by
    have img := ctl.image e
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨43,by decide⟩ img ctl.live pc ga
      (scalarStep (s := u) ⟨44,by decide⟩ img cu.live pu gb
        (scalarStep (s := v) ⟨45,by decide⟩ img cv.live pv trivial
          (scalarStep (s := w) ⟨46,by decide⟩ (cw.image e) cw.live pw trivial (.stop t))))
    simpa only [observe,coveredTrace,base,b] using exec
  have branch : t = if f.toNat < written.toNat then w.setPC (w.pc+16) else w.advancePC :=
    below_effect w fl
  have mt : bytes w.mem = bytes s.mem := by rw [cmp];rfl
  have ptr : reg w 9 = streamPtr a := by rw [cmp];exact base
  refine ⟨t,Segment.straight path safe,?_⟩
  rw [branch,count];unfold f;split
  · refine ⟨?_,cw.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,mt,ptr⟩
    change w.pc + 16 = pcAt p 200
    rw [pw,pcAt,pcAt];bv_omega
  · exact ⟨nextPC pw,cw.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,mt,ptr⟩

end Quic.StreamAdvance.ARM64
