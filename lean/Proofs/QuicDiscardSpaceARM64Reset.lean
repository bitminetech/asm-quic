import Proofs.QuicDiscardSpaceARM64FreePair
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
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



structure ResetAt (a : Invocation os) (s : State) (off : Nat) (m : Bytes) : Prop extends Control a s where
  pc : AtSite a s off
  base : reg s 27 = (buffers a).state
  connPtr : reg s 19 = connection a
  ptr : reg s 21 = pn a
  ones : (off = 164 ∨ off = 168) → reg s 9 = -1
  view : View (buffers a) (arena a s) m

theorem FreeReturn.reset (h : FreeReturn a .receive s) :
    ResetAt a s 136 (arena a s) :=
  ⟨h.toControl,h.pc,h.base,h.connPtr,h.ptr,(by intro no; omega),fun _ _ => rfl⟩

theorem pto_field (a : Invocation os) :
    Field (buffers a) (connection a + 2296) ((req a).connection + 2296) :=
  by
    unfold connection req
    simp only [DropSpaceRecords.decode]
    have f := Input.connField (p := buffers a) (mem := bytes a.initial.mem) a.input 2296 (by decide) (by decide)
    unfold connIndex at f
    exact f

end Quic.DiscardSpace.Machine.ARM64
