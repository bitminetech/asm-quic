import Proofs.QuicDiscardSpaceX86FreePair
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



structure ResetAt (a : Invocation os) (s : Cpu) (off : Nat) (m : Bytes) : Prop extends Control a s where
  pc : AtSite a s off
  base : s.regs.r15 = (buffers a).state
  connPtr : s.regs.rbx = connection a
  ptr : s.regs.r12 = pn a
  view : View (buffers a) (arena a s) m

theorem FreeReturn.reset (h : FreeReturn a .receive s) :
    ResetAt a s 133 (arena a s) :=
  ⟨h.toControl,h.pc,h.base,h.connPtr,h.ptr,fun _ _ => rfl⟩

theorem pto_field (a : Invocation os) :
    Field (buffers a) (connection a + 2296) ((req a).connection + 2296) :=
  by
    unfold connection req
    simp only [DropSpaceRecords.decode]
    have f := Input.connField (p := buffers a) (mem := bytes a.initial.mem) a.input 2296 (by decide) (by decide)
    unfold connIndex at f
    exact f

end Quic.DiscardSpace.Machine.X86_64
