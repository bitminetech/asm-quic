import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Cmp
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


abbrev streamPtr (a : Invocation os) := streamAddress (buffers a) (streamKey a)

theorem fieldRoom (a : Invocation os) {o : Nat} (room : o + 8 ≤ 352) :
    streamKey a + o + 8 ≤ (buffers a).extent := by
  have fit := tableFit a
  unfold streamBytes at fit
  omega

theorem readField (e : Loaded l a) (view : View (buffers a) (arena a s) m)
    (o : Nat) (room : o + 8 ≤ 352) :
    s.mem.readSize .q (streamPtr a + BitVec.ofNat 64 o) =
      readWord m (streamKey a + o) := by
  have bound := fieldRoom a room
  rw [streamPtr,field,← view.word bound]
  apply BitVec.eq_of_toNat_eq
  rw [wordNat]
  exact read_arena s.mem e.geometry.stateValid bound

theorem simpleStep (e : Loaded l a) (ctl : Control a s) (pc : Located a s i)
    (site : i ∈ x86Sites) (plain : i ≠ 92 ∧ i ≠ 163 ∧ i ≠ 201)
    {es : List Event} (tail : Steps (buffers a).entry (buffers a).heapEntry es
      (scalar (buffers a).entry s i) t) :
    Steps (buffers a).entry (buffers a).heapEntry (observe (buffers a).entry i s :: es) s t :=
  scalarStep i site (ctl.image e) pc ctl.live (canonical_code e)
    (fun h => (plain.2.1 h).elim) (fun h => (plain.2.2 h).elim) tail (fun h => (plain.1 h).elim)

end Quic.StreamAdvance.X86_64
