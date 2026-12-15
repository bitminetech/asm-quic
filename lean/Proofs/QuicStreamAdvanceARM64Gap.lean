import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Field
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

def gapTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 32,4,[(.read,streamAddress p k + 208,16)]⟩,
   ⟨pcAt p 36,4,[(.read,streamAddress p k + 112,8)]⟩,
   ⟨pcAt p 40,4,[]⟩,
   ⟨pcAt p 44,4,[]⟩]

theorem gapTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ gapTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [gapTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · apply siteBound g 32 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 208 16 (by decide) (by decide))
  · apply siteBound g 36 (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inl (fieldFit g fit 112 8 (by decide) (by decide))
  · apply siteBound g 40 (by decide)
    simp
  · apply siteBound g 44 (by decide)
    simp

theorem testGap (e : Loaded l a) (ctl : Control a s)
    (pc : Located a s 32) (view : View (buffers a) (arena a s) m)
    (base : reg s 9 = streamPtr a)
    {r : Interval} {rs : List Interval} (shape : pending (streamKey a) m = r :: rs) :
    let f := frontier (streamKey a) m
    ∃ t, Segment a d (gapTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if f.toNat < r.start.toNat then 84 else 48) ∧
      Control a t ∧ bytes t.mem = bytes s.mem ∧
      reg t 9 = streamPtr a ∧ reg t 12 = r.stop ∧ reg t 13 = f := by
  let p := buffers a
  let f := frontier (streamKey a) m
  have safe := gapTraceSafe e.geometry (tableFit a)
  have start := (readField e view 208 (by decide)).trans (fields shape).1
  have last := (readField e view 216 (by decide)).trans (fields shape).2
  have ack := readField e view 112 (by decide)
  let u := scalar s 8
  let v := scalar u 9
  let w := scalar v 10
  let t := scalar w 11
  have b : reg u 9 = streamPtr a := base
  have plus : reg s 9 + 208 + 8 = streamPtr a + 216 := by rw [base];bv_omega
  have arg : reg v 11 = r.start := by
    change s.mem.read64 (reg s 9 + 208) = _
    rw [base];exact start
  have limit : reg v 12 = r.stop := by
    change s.mem.read64 (reg s 9 + 208 + 8) = _
    rw [plus];exact last
  have val : reg v 13 = f := by
    change s.mem.read64 (reg u 9 + 112) = _
    rw [b];exact ack
  have grant8 : Grant s 8 := by
    change s.mem.canRead (reg s 9 + 208) 8 = true ∧ s.mem.canRead (reg s 9 + 208 + 8) 8 = true
    rw [plus,base]
    exact ⟨fieldRead e ctl 208 (by decide),fieldRead e ctl 216 (by decide)⟩
  have grant9 : Grant u 9 := by
    change s.mem.canRead (reg u 9 + 112) 8 = true
    rw [b];exact fieldRead e ctl 112 (by decide)
  have pc8 : u.pc = pcAt p 36 := nextPC (show s.pc = pcAt p 32 from pc)
  have pc9 : v.pc = pcAt p 40 := nextPC pc8
  have cmp : w = (v.setPState (Quic.RangesRemove.ARM64.compareFlags (reg v 11) (reg v 13))).advancePC :=
    cmp_effect v 11 13
  have pc10 : w.pc = pcAt p 44 := by rw [cmp];exact nextPC pc9
  have fl : w.pstate = Quic.RangesRemove.ARM64.compareFlags r.start f := by
    rw [cmp, arg, val];rfl
  have live : w.status = .Running := by rw [cmp];exact ctl.live
  have img := ctl.image e
  have image : HasImage p.entry w.mem := by rw [cmp];exact img
  have path : Steps p.entry p.heapEntry (gapTrace p (streamKey a)) s t := by
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨8,by decide⟩ img ctl.live pc grant8
      (scalarStep (s := u) ⟨9,by decide⟩ img ctl.live pc8 grant9
        (scalarStep (s := v) ⟨10,by decide⟩ img ctl.live pc9 trivial
          (scalarStep (s := w) ⟨11,by decide⟩ image live pc10 trivial (.stop t))))
    simpa only [observe,gapTrace,b,base] using exec
  have c9 : Control a v := by
    apply ctl.keep (t := v) rfl rfl rfl rfl _ rfl
    intro j hi _ _
    have n11 : j ≠ 11#5 := by intro eq;subst j;contradiction
    have n12 : j ≠ 12#5 := by intro eq;subst j;contradiction
    have n13 : j ≠ 13#5 := by intro eq;subst j;contradiction
    change (((s.regs.write 11 (s.mem.read64 (reg s 9 + 208))).write 12
      (s.mem.read64 (reg s 9 + 208 + 8))).write 13 (s.mem.read64 (reg u 9 + 112))).read j = _
    simp [RegFile.read,RegFile.write,n11,n12,n13]
  have branch : t = if f.toNat < r.start.toNat then w.setPC (w.pc + 40) else w.advancePC :=
    above_effect w fl
  refine ⟨t,Segment.straight path safe,?_⟩
  rw [branch]
  split
  · rw [cmp] at pc10 ⊢
    refine ⟨?_,c9.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,rfl,base,limit,val⟩
    change v.pc + 4 + 40 = pcAt p 84
    rw [pc9,pcAt,pcAt];bv_omega
  · rw [cmp]
    refine ⟨?_,c9.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,rfl,base,limit,val⟩
    change v.pc + 4 + 4 = pcAt p 48
    rw [pc9,pcAt,pcAt];bv_omega

end Quic.StreamAdvance.ARM64
