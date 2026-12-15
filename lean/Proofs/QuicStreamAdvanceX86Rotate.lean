import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Free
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

def rotateTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 168,2,[]⟩]

theorem rotateTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ rotateTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [rotateTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl
  · apply siteBound g 168 2 (by decide) (by decide)
    simp

theorem rotate (e : Loaded l a) (ctl : Control a s)
    (here : Located a s 168) :
    ∃ t, Segment a d (rotateTrace (buffers a) (streamKey a)) s t ∧
      Located a t 99 ∧ Control a t ∧ bytes t.mem = bytes s.mem := by
  let p := buffers a
  have safe := rotateTraceSafe e.geometry (tableFit a)
  let t := scalar p.entry s 168
  have path : Steps p.entry p.heapEntry (rotateTrace p (streamKey a)) s t :=
    simpleStep e ctl here (by decide) (by decide) (.stop t)
  exact ⟨t,Segment.straight path safe,rfl,ctl.keep rfl rfl (fun _ _ => rfl) rfl rfl,rfl⟩

end Quic.StreamAdvance.X86_64
