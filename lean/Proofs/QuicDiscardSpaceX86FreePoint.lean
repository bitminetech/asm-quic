import Expected.QuicDiscardSpaceX86FreeEnv
import Proofs.QuicDiscardSpaceFreeLink
import Proofs.QuicDiscardSpaceRelease
import Proofs.QuicHeapFreeX86
import Proofs.QuicDiscardSpaceX86FreeReturn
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
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



variable {d : Children l} {k : BufferKind}
open Quic.HeapAlloc (Heap readLE)

def handle (a : Invocation os) (k : BufferKind) (s : Cpu) :=
  RangesAdd.readWord (arena a s) (DiscardSpace.space (req a) + k.field)

theorem handle_field (a : Invocation os) (k : BufferKind) :
    Field (buffers a) (pn a + BitVec.ofNat 64 k.field) (DiscardSpace.space (req a) + k.field) :=
  pn_field a k.field (by cases k <;> decide) (by cases k <;> decide)

theorem handle_value (a : Invocation os) (k : BufferKind) (s : Cpu) :
    (handle a k s).toNat = DropSpaceRecords.readWord (arena a s)
      (DiscardSpace.space (req a) + k.field) :=
  StreamAdvance.wordNat _ _

theorem local_value (e : Loaded l a) (s : Cpu) :
    freePayload a s = (getLocal (buffers a) s.mem 0).toNat := by
  unfold freePayload
  rw [local_arg]
  apply HeapFree.X86_64.le64
  rw [← local_arg (buffers a) os]
  exact e.geometry.arg_valid

structure FreePoint (a : Invocation os) (k : BufferKind) (s : Cpu) : Prop extends Control a s where
  pc : AtSite a s (resumeOffset (if k = .send then .records else .tx))
  base : s.regs.r15 = (buffers a).state
  connPtr : s.regs.rbx = connection a
  ptr : s.regs.r12 = pn a

theorem Retired.point (h : Retired a s) : FreePoint a .send s :=
  ⟨h.toControl,h.pc,h.base,h.connPtr,h.ptr⟩

theorem FreeReturn.point (h : FreeReturn a .send s) : FreePoint a .receive s :=
  ⟨h.toControl,h.pc,h.base,h.connPtr,h.ptr⟩

def freeSetup (p : Buffers) (v : Address) : BufferKind → List Event
  | .send => [⟨addr p.entry 81,8,[(.read,v + 368,8)]⟩,
      ⟨addr p.entry 89,5,[(.write,localWord p 0,8)]⟩,
      ⟨addr p.entry 94,5,[]⟩,
      ⟨addr p.entry 99,3,[]⟩]
  | .receive => [⟨addr p.entry 107,8,[(.read,v + 392,8)]⟩,
      ⟨addr p.entry 115,5,[(.write,localWord p 0,8)]⟩,
      ⟨addr p.entry 120,5,[]⟩,
      ⟨addr p.entry 125,3,[]⟩]

def HandoffFree (a : Invocation os) (k : BufferKind) (s t : Cpu) : Prop :=
  Steps (buffers a).entry (freeSetup (buffers a) (pn a) k ++ [callEvent (buffers a) k.site]) s t ∧
  FreeStart a k t ∧ View (buffers a) (arena a t) (arena a s) ∧
  freePayload a t = (handle a k s).toNat

end Quic.DiscardSpace.Machine.X86_64
