import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86WriteFlags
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

def recordTrace (p : Buffers) (k : Nat) := writeFlagsTrace p k

theorem recordFin (e : Loaded l a) (ctl : Control a s) (pc : Located a s 190)
    (view : View (buffers a) (arena a s) m) (base : s.regs.rcx = streamPtr a) :
    ∃ t, Segment a d (recordTrace (buffers a) (streamKey a)) s t ∧
      Located a t 195 ∧ Control a t ∧
      View (buffers a) (arena a t) ((markFin (streamKey a) m).apply m) := by
  obtain ⟨t,run,pt,ct,vt,_⟩ := writeFlags (d := d) e ctl pc view base
  exact ⟨t,run,pt,ct,vt⟩

end Quic.StreamAdvance.X86_64
