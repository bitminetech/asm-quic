import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86TagSites

namespace Quic.StreamFrame.X86_64
open X86
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

structure Writing {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Cpu) (off : Nat) (xs : List UInt8) : Prop where
  exitAt : ExitAt a t off
  filled : Filling os.profile a.b fit (bytes a.initial.mem) (bytes t.mem)
    (saved a.initial) (stagedReader a.b.q fit) xs
  dest : t.regs.rdi = StreamRead.address a.b.cursor xs.length
  stream : t.regs.rbp = a.b.stream
  request : t.regs.r13 = a.b.request
  packet : t.regs.rbx = a.b.packet
  report : t.regs.r14 = a.b.report
  direction : t.flags.df = false

theorem cursorSlot {b : Buffers} {fit : representable b.q} (g : Geometry os.profile b)
    (reach : reachesReader b.q fit) : inside b.wire b.cursor 1 := by
  simpa [StreamRead.address] using g.wireByte reach (i := 0) (by have := (overheadBound b.q fit).1;omega)

def tagLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+342,4,[(.read,localPtr p b 56,4)]⟩,
   ⟨b.entry+346,3,[]⟩,
   ⟨b.entry+349,4,[(.read,b.request+56,8)]⟩,
   ⟨b.entry+353,3,[]⟩,
   ⟨b.entry+356,2,[(.write,b.cursor,1)]⟩,
   ⟨b.entry+358,3,[]⟩]

theorem tagScope (e : Loaded l a) (reach : reachesReader a.b.q fit) : Scoped os.profile a.b (tagLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 342)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,4)) (show reads os.profile a.b (localPtr os.profile a.b 56) 4 from
        .inr (.inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 346)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 349)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+56,8)) (show reads os.profile a.b (a.b.request+56) 8 from
        .inr (.inr (.inl (g.requestRead (d := 56) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 353)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 356)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.cursor,1)) (show writes os.profile a.b (a.b.cursor) 1 from
        .inr (.inl (cursorSlot g reach))))) ?_
  refine Scoped.cons (g.observed (d := 358)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem CheckedReader.beginHeader (h : CheckedReader a fit s 0) (reach : reachesReader a.b.q fit) :
    Filling os.profile a.b fit (bytes a.initial.mem) (bytes s.mem) (saved a.initial) (stagedReader a.b.q fit) [] := by
  obtain ⟨_,setup,pair,ok⟩ := h.memory
  exact Filling.start reach setup pair ok

end Quic.StreamFrame.X86_64
