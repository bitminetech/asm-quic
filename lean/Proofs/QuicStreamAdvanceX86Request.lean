import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Bump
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

theorem Saved.stackWrite {os : OS} {p : Buffers} (geo : Geometry os.profile p)
    {stream : Nat} {m : Mem} (saved : Saved p stream m) (d : Nat) (which : d = 0 ∨ d = 24 ∨ d = 32)
    (v : Address) : Saved p stream (m.writeSize .q (frame p + BitVec.ofNat 64 d) v) := by
  have mid : workingStack p + 8 = frame p + BitVec.ofNat 64 16 := by
    unfold workingStack; rw [BitVec.add_assoc]; rfl
  have ret : p.sp = frame p + BitVec.ofNat 64 48 := by unfold frame; bv_omega
  refine ⟨(stack_keep geo m 8 d (by decide) (by omega) (by omega) v).trans saved.state,?_,?_⟩
  · rw [mid,stack_keep geo m 16 d (by decide) (by omega) (by omega),← mid]; exact saved.stream
  · rw [ret,stack_keep geo m 48 d (by decide) (by omega) (by omega),← ret]; exact saved.returning

def request (p : Buffers) (m : Mem) : Mem :=
  ((m.writeSize .q (frame p + BitVec.ofNat 64 24) 0).writeSize .q (frame p + BitVec.ofNat 64 32) 6)

theorem requestFrame (g : Geometry os.profile p) (m : Mem) :
    MemoryFrame (p.stackWrite os.profile).Contains m (request p m) :=
  (stack_store g m 24 (by decide) 0).trans (stack_store g _ 32 (by decide) 6)

theorem requestWords (g : Geometry os.profile p) (m : Mem) :
    (request p m).readSize .q (frame p + BitVec.ofNat 64 24) = 0 ∧
    (request p m).readSize .q (frame p + BitVec.ofNat 64 32) = 6 := by
  unfold request
  constructor
  · rw [stack_keep g _ 24 32 (by decide) (by decide) (by decide),stack_written g _ 24 (by decide)]
  · exact stack_written g _ 32 (by decide) _

theorem requestView (g : Geometry os.profile p) (m : Mem) :
    View p (stateBytes (bytes (request p m)) p) (stateBytes (bytes m) p) :=
  (requestFrame g m).state g.stateValid (fun v h w =>
    g.stateApart (p.stackRead os.profile) (by simp) v h (write_is_readable_stack os p v w))

theorem requestSaved (e : Loaded l a) (ctl : Control a s) :
    Saved (buffers a) (streamKey a) (request (buffers a) s.mem) :=
  (ctl.saved.stackWrite e.geometry 24 (by decide) 0).stackWrite e.geometry 32 (by decide) 6

end Quic.StreamAdvance.X86_64
