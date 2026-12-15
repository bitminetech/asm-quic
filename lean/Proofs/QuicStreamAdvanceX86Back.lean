import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Enter
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

def backTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 97,2,[]⟩]

theorem backTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ backTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [backTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 97 2 (by decide) (by decide)
    simp

theorem back (e : Loaded l a) (srv : Services a d) (ctl : Control a s)
    (pc : s.rip = Remove.returnPC d) :
    ∃ t, Segment a d (backTrace (buffers a) (streamKey a)) s t ∧
      Located a t 19 ∧ Control a t ∧ bytes t.mem = bytes s.mem := by
  let p := buffers a
  have here : Located a s 97 := by rw [(removalAddress e srv).2] at pc;exact pc
  have safe := backTraceSafe e.geometry (tableFit a)
  let t := scalar p.entry s 97
  have path : Steps p.entry p.heapEntry (backTrace p (streamKey a)) s t :=
    simpleStep e ctl here (by decide) (by decide) (.stop t)
  exact ⟨t,Segment.straight path safe,rfl,ctl.keep rfl rfl (fun _ _ => rfl) rfl rfl,rfl⟩

end Quic.StreamAdvance.X86_64
