import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Measure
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

def compareTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 120,4,[]⟩,
   ⟨pcAt p 124,4,[]⟩]

theorem compareTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ compareTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [compareTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · apply siteBound g 120 (by decide)
    simp
  · apply siteBound g 124 (by decide)
    simp

theorem checkBoundary (e : Loaded l a) (ctl : Control a s) (pc : Located a s 120)
    {base off state ptr total ack : Address}
    (h0 : reg s 9 = base)
    (h1 : reg s 10 = off)
    (h2 : reg s 0 = state)
    (h3 : reg s 11 = ptr)
    (h4 : reg s 12 = total)
    (h5 : reg s 13 = ack) :
    ∃ t, Segment a d (compareTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if ack.toNat < total.toNat then 164 else 128) ∧ Control a t ∧
      bytes t.mem = bytes s.mem ∧
      reg t 9 = base ∧ reg t 10 = off ∧ reg t 0 = state ∧ reg t 11 = ptr ∧ reg t 12 = total := by
  let p := buffers a
  have safe := compareTraceSafe e.geometry (tableFit a)
  let u := scalar s 30
  let t := scalar u 31
  have cmp : u = (s.setPState (Quic.RangesRemove.ARM64.compareFlags (reg s 12) (reg s 13))).advancePC :=
    cmp_effect s 12 13
  have fl : u.pstate = Quic.RangesRemove.ARM64.compareFlags total ack := by rw [cmp,h4,h5];rfl
  have pu : u.pc = pcAt p 124 := by rw [cmp];exact nextPC (show s.pc = pcAt p 120 from pc)
  have live : u.status = .Running := by rw [cmp];exact ctl.live
  have img : HasImage p.entry u.mem := by rw [cmp];exact ctl.image e
  have path : Steps p.entry p.heapEntry (compareTrace p (streamKey a)) s t :=
    scalarStep (s := s) ⟨30,by decide⟩ (ctl.image e) ctl.live pc trivial
      (scalarStep (s := u) ⟨31,by decide⟩ img live pu trivial (.stop t))
  have branch : t = if ack.toNat < total.toNat then u.setPC (u.pc + 40) else u.advancePC :=
    above_effect u fl
  refine ⟨t,Segment.straight path safe,?_⟩
  rw [branch,cmp]
  split
  · refine ⟨?_,ctl.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,rfl,h0,h1,h2,h3,h4⟩
    change s.pc + 4 + 40 = p.entry + 164
    rw [show s.pc = p.entry + 120 from pc];bv_omega
  · refine ⟨?_,ctl.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,rfl,h0,h1,h2,h3,h4⟩
    change s.pc + 4 + 4 = p.entry + 128
    rw [show s.pc = p.entry + 120 from pc];bv_omega

end Quic.StreamAdvance.ARM64
