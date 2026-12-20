import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86PairSites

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

structure HeaderReady {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Cpu) : Prop where
  exitAt : ExitAt a t 398
  filled : Filling os.profile a.b fit (bytes a.initial.mem) (bytes t.mem)
    (saved a.initial) (stagedReader a.b.q fit) (headerBytes a.b.q fit)
  stream : t.regs.rbp = a.b.stream
  request : t.regs.r13 = a.b.request
  packet : t.regs.rbx = a.b.packet
  report : t.regs.r14 = a.b.report
  direction : t.flags.df = false

def pairLog (p : Profile) (b : Buffers) (fit : representable b.q) : List Event :=
  [⟨b.entry+385,4,[(.read,localPtr p b 48,1)]⟩,
   ⟨b.entry+389,2,[(.write,pairPtr b fit,1)]⟩,
   ⟨b.entry+391,4,[(.read,localPtr p b 48+1,1)]⟩,
   ⟨b.entry+395,3,[(.write,pairPtr b fit+1,1)]⟩]

theorem pairScope (e : Loaded l a) (reach : reachesReader a.b.q fit) : Scoped os.profile a.b (pairLog os.profile a.b fit) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 385)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 48,1)) (show reads os.profile a.b (localPtr os.profile a.b 48) 1 from
        .inr (.inr (.inr (.inr g.pairRead.1)))))) ?_
  refine Scoped.cons (g.observed (d := 389)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,pairPtr a.b fit,1)) (show writes os.profile a.b (pairPtr a.b fit) 1 from
        .inr (.inl (g.pairRange reach).1)))) ?_
  refine Scoped.cons (g.observed (d := 391)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 48+1,1)) (show reads os.profile a.b (localPtr os.profile a.b 48+1) 1 from
        .inr (.inr (.inr (.inr g.pairRead.2)))))) ?_
  refine Scoped.cons (g.observed (d := 395)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,pairPtr a.b fit+1,1)) (show writes os.profile a.b (pairPtr a.b fit+1) 1 from
        .inr (.inl (g.pairRange reach).2)))) ?_
  exact .empty


end Quic.StreamFrame.X86_64
