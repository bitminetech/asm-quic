import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64PairSites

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

structure HeaderReady {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Arm64.State) : Prop where
  exitAt : ExitAt a t 400
  filled : Filling os.profile a.b fit (bytes a.initial.mem) (bytes t.mem)
    (saved a.initial) (stagedReader a.b.q fit) (headerBytes a.b.q fit)
  stream : reg t 20 = a.b.stream
  request : reg t 22 = a.b.request
  packet : reg t 23 = a.b.packet
  report : reg t 25 = a.b.report
  count : reg t 26 = lengthValue a.b.q fit
  total : reg t 24 = frameSize a.b.q fit
  selectedFin : reg t 10 = finWord (plan a.b.q fit).fin

def pairLog (p : Profile) (b : Buffers) (fit : representable b.q) : List Event :=
  [⟨b.entry+384,4,[(.read,localPtr p b 48,1)]⟩,
   ⟨b.entry+388,4,[(.write,pairPtr b fit,1)]⟩,
   ⟨b.entry+392,4,[(.read,localPtr p b 48+1,1)]⟩,
   ⟨b.entry+396,4,[(.write,pairPtr b fit+1,1)]⟩]

theorem pairScope (e : Loaded l a) (reach : reachesReader a.b.q fit) : Scoped os.profile a.b (pairLog os.profile a.b fit) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 384)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 48,1)) (show reads os.profile a.b (localPtr os.profile a.b 48) 1 from
        .inr (.inr (.inr (.inr g.pairRead.1)))))) ?_
  refine Scoped.cons (g.observed (d := 388)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,pairPtr a.b fit,1)) (show writes os.profile a.b (pairPtr a.b fit) 1 from
        .inr (.inl (g.pairRange reach).1)))) ?_
  refine Scoped.cons (g.observed (d := 392)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 48+1,1)) (show reads os.profile a.b (localPtr os.profile a.b 48+1) 1 from
        .inr (.inr (.inr (.inr g.pairRead.2)))))) ?_
  refine Scoped.cons (g.observed (d := 396)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,pairPtr a.b fit+1,1)) (show writes os.profile a.b (pairPtr a.b fit+1) 1 from
        .inr (.inl (g.pairRange reach).2)))) ?_
  exact .empty


end Quic.StreamFrame.ARM64
