import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64LinkRead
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

def lastTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨pcAt p 140,4,[]⟩]

theorem lastTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ lastTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [lastTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 140 (by decide)
    simp

theorem testLast (e : Loaded l a) (ctl : Control a s) (pc : Located a s 140)
    {off : Nat} (h : Held a s off) {v : Address}
    (word : reg s 11 = v) :
    ∃ t, Segment a d (lastTrace (buffers a) (streamKey a)) s t ∧
      Located a t (if v = 0 then 144 else 148) ∧ Control a t ∧
      bytes t.mem = bytes s.mem ∧ Held a t off := by
  let p := buffers a
  have safe := lastTraceSafe e.geometry (tableFit a)
  let t := scalar s 35
  have path : Steps p.entry p.heapEntry (lastTrace p (streamKey a)) s t :=
    scalarStep (s := s) ⟨35,by decide⟩ (ctl.image e) ctl.live pc trivial (.stop t)
  have branch : t = if v = 0 then s.advancePC else s.setPC (s.pc+8) := by
    change (program 0).evalInst (.cbz .W64 true (.gpr 11) 8) s = _
    change s.readReg64 (.gpr 11#5) = v at word
    simp [Program.evalInst,execInstWithSvc,State.readReg,word]
  refine ⟨t,Segment.straight path safe,?_⟩
  rw [branch]
  split
  · exact ⟨nextPC (show s.pc = pcAt p 140 from pc),ctl.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,
      rfl,⟨h.base,h.offset,h.state⟩⟩
  · refine ⟨?_,ctl.keep rfl rfl rfl rfl (fun _ _ _ _ => rfl) rfl,rfl,⟨h.base,h.offset,h.state⟩⟩
    change s.pc + 8 = p.entry + 148
    rw [show s.pc = p.entry + 140 from pc];bv_omega

end Quic.StreamAdvance.ARM64
