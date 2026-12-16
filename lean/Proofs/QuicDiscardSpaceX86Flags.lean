import Proofs.QuicDiscardSpaceMask
import Proofs.QuicDiscardSpaceX86SpaceFound
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



def req (a : Invocation os) := DropSpaceRecords.decode (requestBytes (bytes a.initial.mem) (buffers a))
def pn (a : Invocation os) := connection a + spaceResult a
def flags (a : Invocation os) := RangesAdd.readWord (arena a a.initial) (DiscardSpace.space (req a))
def repeated (a : Invocation os) := discarded (arena a a.initial) (req a)

theorem pn_field (a : Invocation os) (d : Nat) (fit : d+8 ≤ 496) (al : d%8 = 0) :
    Field (buffers a) (pn a + BitVec.ofNat 64 d) (DiscardSpace.space (req a) + d) := by
  have eq : (space a).toNat = spaceIndex (bytes a.initial.mem) (buffers a) := space_nat _ _
  unfold pn spaceResult DiscardSpace.space req connection
  simp only [DropSpaceRecords.decode]
  rw [eq]
  have f := Input.spaceField (mem := (bytes a.initial.mem)) (p := buffers a) a.input d fit al
  unfold connIndex spaceIndex at f
  unfold spaceIndex
  exact f

theorem flag_field (a : Invocation os) : Field (buffers a) (pn a) (DiscardSpace.space (req a)) := by
  exact drop_zero (pn_field a 0 (by decide) (by decide))

theorem flag_mask (a : Invocation os) : (flags a &&& 4 != 0) = repeated a :=
  discard_mask (arena a a.initial) (req a)

end Quic.DiscardSpace.Machine.X86_64
