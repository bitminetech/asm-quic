import Expected.QuicDiscardSpaceARM64FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeARM64
import Proofs.QuicDiscardSpaceARM64FreeReturn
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
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)

def handle (a : Invocation os) (k : BufferKind) (s : State) :=
  RangesAdd.readWord (arena a s) (DiscardSpace.space (req a) + k.field)

theorem handle_field (a : Invocation os) (k : BufferKind) :
    Field (buffers a) (pn a + BitVec.ofNat 64 k.field) (DiscardSpace.space (req a) + k.field) :=
  pn_field a k.field (by cases k <;> decide) (by cases k <;> decide)

theorem handle_value (a : Invocation os) (k : BufferKind) (s : State) :
    (handle a k s).toNat = DropSpaceRecords.readWord (arena a s)
      (DiscardSpace.space (req a) + k.field) :=
  StreamAdvance.wordNat _ _

theorem local_value (e : Loaded l a) (s : State) :
    freePayload a s = (getLocal (buffers a) s.mem 0).toNat := by
  unfold freePayload
  rw [local_arg]
  apply HeapAlloc.ARM64.le64
  rw [← local_arg (buffers a) os]
  exact e.geometry.arg_valid

structure FreePoint (a : Invocation os) (k : BufferKind) (s : State) : Prop extends Control a s where
  pc : AtSite a s (resumeOffset (if k = .send then .records else .tx))
  base : reg s 27 = (buffers a).state
  connPtr : HeapFree.ARM64.reg s 19 = connection a
  ptr : reg s 21 = pn a

theorem Retired.point (h : Retired a s) : FreePoint a .send s :=
  ⟨h.toControl,h.pc,h.base,h.connPtr,h.ptr⟩

theorem FreeReturn.point (h : FreeReturn a .send s) : FreePoint a .receive s :=
  ⟨h.toControl,h.pc,h.base,h.connPtr,h.ptr⟩

def freeSetup (p : Buffers) (v : Address) : BufferKind → List Event
  | .send => [⟨p.entry + 96,4,[(.read,v + 368,8)]⟩,
      ⟨p.entry + 100,4,[(.write,localWord p 0,8)]⟩,
      ⟨p.entry + 104,4,[]⟩,
      ⟨p.entry + 108,4,[]⟩]
  | .receive => [⟨p.entry + 116,4,[(.read,v + 392,8)]⟩,
      ⟨p.entry + 120,4,[(.write,localWord p 0,8)]⟩,
      ⟨p.entry + 124,4,[]⟩,
      ⟨p.entry + 128,4,[]⟩]

def HandoffFree (a : Invocation os) (k : BufferKind) (s t : State) : Prop :=
  Steps (buffers a).entry (freeSetup (buffers a) (pn a) k ++ [callEvent (buffers a) k.site]) s t ∧
  FreeStart a k t ∧ View (buffers a) (arena a t) (arena a s) ∧
  freePayload a t = (handle a k s).toNat

end Quic.DiscardSpace.Machine.ARM64
