import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameX86GateImage
import Proofs.QuicStreamFrameX86RefWidth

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

theorem HeaderReady.staging (w : HeaderReady a fit s) (e : Loaded l a) :
    Staging os.profile a.b fit (bytes a.initial.mem) (bytes s.mem) (saved a.initial) := by
  apply w.filled.stage e.geometry (savedBounds a)
  · simp [stagedReader,sizeSlots,lengthSlots]
  · simp [stagedReader,sizeSlots,lengthSlots]
  · intro _;simp [stagedReader,sizeSlots]

structure RefHead {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Cpu) : Prop where
  exitAt : ExitAt a t 427
  stage : Staging os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial)
  head : ∃ prior, Stored prior (bytes t.mem) (localPtr os.profile a.b 64) 8 (refValue a.b.q fit).header.toNat
  request : t.regs.r13 = a.b.request
  packet : t.regs.rbx = a.b.packet
  report : t.regs.r14 = a.b.report
  direction : t.flags.df = false

structure BeforeAdd {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Cpu) : Prop where
  exitAt : ExitAt a t 453
  stage : Staging os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial)
  pair : RefPair os.profile a.b fit (bytes t.mem)
  packet : t.regs.rbx = a.b.packet
  report : t.regs.r14 = a.b.report
  direction : t.flags.df = false
  first : t.regs.rdi = a.b.packet
  second : t.regs.rsi = localPtr os.profile a.b 64

def refHeadLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+398,5,[(.write,localPtr p b 64,1)]⟩,
   ⟨b.entry+403,4,[(.read,localPtr p b 56,1)]⟩,
   ⟨b.entry+407,4,[(.write,localPtr p b 65,1)]⟩,
   ⟨b.entry+411,3,[(.read,b.stream,4)]⟩,
   ⟨b.entry+414,5,[(.write,localPtr p b 66,2)]⟩,
   ⟨b.entry+419,4,[(.read,b.request+24,4)]⟩,
   ⟨b.entry+423,4,[(.write,localPtr p b 68,4)]⟩]

theorem refHeadScope (e : Loaded l a) : Scoped os.profile a.b (refHeadLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 398)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 64,1)) (show writes os.profile a.b (localPtr os.profile a.b 64) 1 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 403)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 56,1)) (show reads os.profile a.b (localPtr os.profile a.b 56) 1 from
        .inr (.inr (.inr (.inr (g.localInside (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 407)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 65,1)) (show writes os.profile a.b (localPtr os.profile a.b 65) 1 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 411)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream,4)) (show reads os.profile a.b (a.b.stream) 4 from
        .inr (.inl (includes (by change 4 ≤ 352;decide)))))) ?_
  refine Scoped.cons (g.observed (d := 414)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 66,2)) (show writes os.profile a.b (localPtr os.profile a.b 66) 2 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 419)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+24,4)) (show reads os.profile a.b (a.b.request+24) 4 from
        .inr (.inr (.inl (inside_offset g.args (d := 24) (w := 4) (by change 24+4 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 423)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 68,4)) (show writes os.profile a.b (localPtr os.profile a.b 68) 4 from
        localWrite g (by decide) (by decide)))) ?_
  exact .empty

def refTailLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+427,5,[(.read,localPtr p b 40,8)]⟩,
   ⟨b.entry+432,4,[]⟩,
   ⟨b.entry+436,4,[(.read,b.request,8)]⟩,
   ⟨b.entry+440,5,[(.write,localPtr p b 72,8)]⟩,
   ⟨b.entry+445,3,[]⟩,
   ⟨b.entry+448,5,[]⟩]

theorem refTailScope (e : Loaded l a) : Scoped os.profile a.b (refTailLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 427)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,localPtr os.profile a.b 40,8)) (show reads os.profile a.b (localPtr os.profile a.b 40) 8 from
        .inr (.inr (.inr (.inr (g.localInside (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b (a.b.request) 8 from
        .inr (.inr (.inl (includes (by change 8 ≤ 64;decide))))))) ?_
  refine Scoped.cons (g.observed (d := 440)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 72,8)) (show writes os.profile a.b (localPtr os.profile a.b 72) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 445)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 448)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.StreamFrame.X86_64
