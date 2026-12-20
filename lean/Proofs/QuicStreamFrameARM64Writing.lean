import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64TagSites

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {fit : representable a.b.q}

structure Writing {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Arm64.State) (off : Nat) (xs : List UInt8) : Prop where
  exitAt : ExitAt a t off
  filled : Filling os.profile a.b fit (bytes a.initial.mem) (bytes t.mem)
    (saved a.initial) (stagedReader a.b.q fit) xs
  dest : reg t 21 = StreamRead.address a.b.cursor xs.length
  stream : reg t 20 = a.b.stream
  request : reg t 22 = a.b.request
  packet : reg t 23 = a.b.packet
  report : reg t 25 = a.b.report
  count : reg t 26 = lengthValue a.b.q fit
  total : reg t 24 = frameSize a.b.q fit
  selectedFin : reg t 10 = finWord (plan a.b.q fit).fin

theorem cursorSlot {b : Buffers} {fit : representable b.q} (g : Geometry os.profile b)
    (reach : reachesReader b.q fit) : inside b.wire b.cursor 1 := by
  simpa [StreamRead.address] using g.wireByte reach (i := 0) (by have := (overheadBound b.q fit).1;omega)

def tagLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+312,4,[(.read,b.request+56,8)]⟩,
   ⟨b.entry+316,4,[]⟩,
   ⟨b.entry+320,4,[(.read,localPtr p b 56,8)]⟩,
   ⟨b.entry+324,4,[]⟩,
   ⟨b.entry+328,4,[]⟩,
   ⟨b.entry+332,4,[(.write,b.cursor,1)]⟩]

theorem tagScope (e : Loaded l a) (reach : reachesReader a.b.q fit) : Scoped os.profile a.b (tagLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+56,8)) (show reads os.profile a.b (a.b.request+56) 8 from
        .inr (.inr (.inl (g.requestRead (d := 56) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 316)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 320)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,8)) (show reads os.profile a.b (localPtr os.profile a.b 56) 8 from
        .inr (.inr (.inr (.inr (g.localInside (off := 56) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 324)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,a.b.cursor,1)) (show writes os.profile a.b (a.b.cursor) 1 from
        .inr (.inl (cursorSlot g reach))))) ?_
  exact .empty


theorem CheckedReader.beginHeader (h : CheckedReader a fit s 0) (reach : reachesReader a.b.q fit) :
    Filling os.profile a.b fit (bytes a.initial.mem) (bytes s.mem) (saved a.initial) (stagedReader a.b.q fit) [] := by
  obtain ⟨_,setup,pair,ok⟩ := h.memory
  exact Filling.start reach setup pair ok

end Quic.StreamFrame.ARM64
