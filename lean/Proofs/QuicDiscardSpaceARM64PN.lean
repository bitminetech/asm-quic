import Proofs.QuicDiscardSpaceSelector
import Proofs.QuicDiscardSpaceARM64Locate
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def space (a : Invocation os) := spaceWord (bytes a.initial.mem) (buffers a)

structure SpaceStart (a : Invocation os) (s : State) : Prop extends Launched a .space s where
  base : reg s 27 = (buffers a).state
  request : reg s 20 = ((buffers a).request)
  connPtr : reg s 19 = (connection a)
  arg : reg s 0 = (buffers a).selector
  out : reg s 1 = (buffers a).arg os.profile
  valid : (space a).toNat < 3
  view : View (buffers a) (arena a s) (arena a a.initial)

theorem SpaceStart.indexWord (h : SpaceStart a s) (e : Loaded l a) :
    s.mem.read64 (buffers a).selector = space a := by
  rw [h.writes.read64 _ e.geometry.selector_protected]
  exact input_read e.geometry (m := a.initial.mem) (t := a.initial.mem)
    (MemoryFrame.refl _ _) 8 (by decide)

end Quic.DiscardSpace.Machine.ARM64
