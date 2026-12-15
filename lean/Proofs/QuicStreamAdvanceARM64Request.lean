import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceARM64Bump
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

theorem Saved.stackWrite (g : Geometry os.profile p)
    {initial : State} {k : Nat} {mem : Memory} (saved : Saved p initial k mem)
    (i : Nat) (which : i = 32 ∨ i = 40) (v : Address) :
    Saved p initial k (mem.write64 (frame p + BitVec.ofNat 64 i) v) := by
  refine ⟨?_,(stack_keep g mem 8 i (by decide) (by omega) (by omega) v).trans saved.lr,
    (stack_keep g mem 16 i (by decide) (by omega) (by omega) v).trans saved.state,
    (stack_keep g mem 24 i (by decide) (by omega) (by omega) v).trans saved.stream⟩
  have h := stack_keep g mem 0 i (by decide) (by omega) (by omega) v
  rw [show frame p + BitVec.ofNat 64 0 = frame p from BitVec.add_zero _] at h
  exact h.trans saved.fp

def request (p : Buffers) (m : Memory) : Memory :=
  ((m.write64 (frame p + BitVec.ofNat 64 32) 0).write64 (frame p + BitVec.ofNat 64 40) 6)

theorem requestFrame (g : Geometry os.profile p) (m : Memory) :
    MemoryFrame (p.stackRead os.profile).Contains m (request p m) :=
  (stack_store g m 32 (by decide) 0).trans (stack_store g _ 40 (by decide) 6)

theorem requestWords (g : Geometry os.profile p) (m : Memory) :
    (request p m).read64 (frame p + BitVec.ofNat 64 32) = 0 ∧
    (request p m).read64 (frame p + BitVec.ofNat 64 40) = 6 := by
  unfold request
  constructor
  · rw [stack_keep g _ 32 40 (by decide) (by decide) (by decide),stack_written g _ 32 (by decide)]
  · exact stack_written g _ 40 (by decide) _

theorem requestView (g : Geometry os.profile p) (m : Memory) :
    View p (stateBytes (bytes (request p m)) p) (stateBytes (bytes m) p) :=
  (requestFrame g m).state g.stateValid (fun v h w =>
    g.stateApart (p.stackRead os.profile) (by simp) v h w)

theorem requestSaved (e : Loaded l a) (ctl : Control a s) :
    Saved (buffers a) a.initial (streamKey a) (request (buffers a) s.mem) :=
  (ctl.saved.stackWrite e.geometry 32 (by decide) 0).stackWrite e.geometry 40 (by decide) 6

end Quic.StreamAdvance.ARM64
