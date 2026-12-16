import Proofs.QuicDiscardSpaceSelector
import Proofs.QuicDiscardSpaceX86Locate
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


def space (a : Invocation os) := spaceWord (bytes a.initial.mem) (buffers a)

structure SpaceStart (a : Invocation os) (s : Cpu) : Prop extends Launched a .space s where
  base : s.regs.r15 = (buffers a).state
  request : s.regs.rbp = ((buffers a).request)
  connPtr : s.regs.rbx = (connection a)
  arg : s.regs.rdi = (buffers a).selector
  out : s.regs.rsi = (buffers a).arg os.profile
  valid : (space a).toNat < 3
  view : View (buffers a) (arena a s) (arena a a.initial)

theorem SpaceStart.indexWord (h : SpaceStart a s) (e : Loaded l a) :
    s.mem.readSize .q (buffers a).selector = space a := by
  rw [h.writes.read64 _ e.geometry.selector_protected]
  exact input_read e.geometry (m := a.initial.mem) (t := a.initial.mem)
    (MemoryFrame.refl _ _) 8 (by decide)

end Quic.DiscardSpace.Machine.X86_64
