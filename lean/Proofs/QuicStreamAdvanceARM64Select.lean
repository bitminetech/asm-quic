import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Gap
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

def selectTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 48,4,[]⟩,
   ⟨pcAt p 52,4,[]⟩]

theorem selectTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ selectTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [selectTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 48 (by decide)
    simp
  · apply siteBound g 52 (by decide)
    simp

theorem selectEnd (e : Loaded l a) (ctl : Control a s) (pc : Located a s 48)
    (base : reg s 9 = streamPtr a) {f stop : Address} (last : reg s 12 = stop) (ack : reg s 13 = f) :
    ∃ t, Segment a d (selectTrace (buffers a) (streamKey a)) s t ∧
      Located a t 56 ∧ Control a t ∧ bytes t.mem = bytes s.mem ∧
      reg t 9 = streamPtr a ∧ reg t 13 = (if f ≤ stop then stop else f) := by
  let p := buffers a
  let u := scalar s 12
  let t := scalar u 13
  have cmp : u = (s.setPState (Quic.RangesRemove.ARM64.compareFlags (reg s 12) (reg s 13))).advancePC :=
    cmp_effect s 12 13
  have fl : u.pstate = Quic.RangesRemove.ARM64.compareFlags (reg u 12) (reg u 13) := by rw [cmp];rfl
  have pu : u.pc = pcAt p 52 := by rw [cmp];exact nextPC (show s.pc = pcAt p 48 from pc)
  have live : u.status = .Running := by rw [cmp];exact ctl.live
  have img := ctl.image e
  have img' : HasImage p.entry u.mem := by rw [cmp];exact img
  have path : Steps p.entry p.heapEntry (selectTrace p (streamKey a)) s t :=
    scalarStep (s := s) ⟨12,by decide⟩ img ctl.live pc trivial
      (scalarStep (s := u) ⟨13,by decide⟩ img' live pu trivial (.stop t))
  have effect : t = (u.writeReg64 (.gpr 13) (if f ≤ stop then stop else f)).advancePC := by
    have h := select_effect u fl
    rw [show reg u 13 = f by rw [cmp];exact ack,show reg u 12 = stop by rw [cmp];exact last] at h
    exact h
  refine ⟨t,Segment.straight path (selectTraceSafe e.geometry (tableFit a)),?_⟩
  rw [effect,cmp]
  refine ⟨?_,?_,rfl,base,?_⟩
  · exact nextPC pu
  · refine ctl.keep rfl rfl rfl rfl ?_ rfl
    intro j hi _ _
    have n13 : j ≠ 13#5 := by intro eq;subst j;contradiction
    change (s.regs.write 13 (if f ≤ stop then stop else f)).read j = _
    simp [RegFile.read,RegFile.write,n13]
  · change (s.regs.write 13 (if f ≤ stop then stop else f)).read 13 = _
    simp [RegFile.read,RegFile.write]

end Quic.StreamAdvance.ARM64
