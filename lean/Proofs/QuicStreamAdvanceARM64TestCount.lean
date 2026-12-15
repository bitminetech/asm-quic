import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64CountTrace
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


theorem testCount (e : Loaded l a) (ctl : Control a s)
    (pc : Located a s 20) (view : View (buffers a) (arena a s) m) :
    ∃ t, Segment a d (countTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if RangesRemove.count m (ranges (streamKey a)) = 0 then 84 else 32) ∧
      Control a t ∧ bytes t.mem = bytes s.mem ∧
      reg t 9 = streamAddress (buffers a) (streamKey a) := by
  let p := buffers a
  let k := streamKey a
  let n := RangesRemove.count m (ranges k)
  have count := countRead e view
  have safe := countTraceSafe e.geometry (tableFit a)
  let u := scalar s 5
  let v := scalar u 6
  let t := scalar v 7
  have base : reg u 9 = streamAddress p k := by
    change s.mem.read64 (s.sp + 24) = _
    rw [ctl.sp];exact ctl.saved.stream
  have atByte : reg u 9 + 200 = listPtr p k := by rw [base];exact field _ _ 200
  have grant5 : Grant s 5 := by
    change s.spAligned = true ∧ s.mem.canRead (s.sp + 24) 8 = true
    rw [ctl.sp]
    exact ⟨spAligned_of_mod _ (ctl.sp.symm ▸ frame_mod e.geometry e.stackAligned),read_at_frame ctl e 24 (by decide)⟩
  have grant6 : Grant u 6 := by
    change s.mem.canRead (reg u 9 + 200) 1 = true
    rw [atByte]
    exact ctl.read e _ _ (Or.inl (list_head e.geometry (tableFit a)))
  have pc5 : u.pc = pcAt p 24 := by
    change s.pc + 4 = _
    rw [show s.pc = pcAt p 20 from pc,pcAt,pcAt];bv_omega
  have pc6 : v.pc = pcAt p 28 := by
    change u.pc + 4 = _
    rw [pc5,pcAt,pcAt];bv_omega
  have img := ctl.image e
  have path : Steps p.entry p.heapEntry (countTrace p k) s t := by
    have exec := scalarStep (callee := p.heapEntry) (s := s) ⟨5, by decide⟩ img ctl.live
      pc grant5 (scalarStep (s := u) ⟨6, by decide⟩ img ctl.live pc5 grant6
        (scalarStep (s := v) ⟨7, by decide⟩ img ctl.live pc6 trivial (.stop t)))
    simpa only [observe,countTrace,ctl.sp,base] using exec
  have kept : Control a v := by
    apply ctl.keep (t := v) rfl rfl rfl rfl _ rfl
    intro j hi _ _
    have n9 : j ≠ 9#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (9#5).toNat) hi
    have n10 : j ≠ 10#5 := by intro eq; subst j; exact (by decide : ¬ 18 ≤ (10#5).toNat) hi
    change ((s.regs.write 9 (s.mem.read64 (s.sp + 24))).write 10
      ((s.mem.read8 (reg u 9 + 200)).zeroExtend 64)).read j = _
    simp [RegFile.read,RegFile.write,n9,n10]
  have read : reg v 10 = (s.mem.read8 (listPtr p k)).zeroExtend 64 := by
    rw [← atByte];rfl
  have branch : t = if n = 0 then v.setPC (v.pc + 56) else v.advancePC := by
    rw [show t = _ from countBranch v _ read,count]
  refine ⟨t,Segment.straight path safe,?_⟩
  rw [branch]
  by_cases h : n = 0
  · rw [if_pos h,if_pos h]
    refine ⟨?_,kept.keep (t := _) rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,rfl,base⟩
    change v.pc + 56 = pcAt p 84
    rw [pc6,pcAt,pcAt];bv_omega
  · rw [if_neg h,if_neg h]
    refine ⟨?_,kept.keep (t := _) rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,rfl,base⟩
    change v.pc + 4 = pcAt p 32
    rw [pc6,pcAt,pcAt];bv_omega

end Quic.StreamAdvance.ARM64
