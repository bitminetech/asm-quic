import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64RefWidth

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

theorem HeaderReady.staging (w : HeaderReady a fit s) (e : Loaded l a) :
    Staging os.profile a.b fit (bytes a.initial.mem) (bytes s.mem) (saved a.initial) := by
  apply w.filled.stage e.geometry (savedBounds a)
  · simp [stagedReader,sizeSlots,lengthSlots]
  · simp [stagedReader,sizeSlots,lengthSlots]
  · intro impossible;cases os <;> contradiction

structure RefHead {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Arm64.State) : Prop where
  exitAt : ExitAt a t 428
  stage : Staging os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial)
  head : ∃ prior, Stored prior (bytes t.mem) (localPtr os.profile a.b 64) 8 (refValue a.b.q fit).header.toNat
  request : reg t 22 = a.b.request
  packet : reg t 23 = a.b.packet
  report : reg t 25 = a.b.report
  count : reg t 26 = lengthValue a.b.q fit
  total : reg t 24 = frameSize a.b.q fit

structure BeforeAdd {os : OS} (a : Invocation os) (fit : representable a.b.q)
    (t : Arm64.State) : Prop where
  exitAt : ExitAt a t 448
  stage : Staging os.profile a.b fit (bytes a.initial.mem) (bytes t.mem) (saved a.initial)
  pair : RefPair os.profile a.b fit (bytes t.mem)
  packet : reg t 23 = a.b.packet
  report : reg t 25 = a.b.report
  count : reg t 26 = lengthValue a.b.q fit
  total : reg t 24 = frameSize a.b.q fit
  first : reg t 0 = a.b.packet
  second : reg t 1 = localPtr os.profile a.b 64

def refHeadLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+400,4,[]⟩,
   ⟨b.entry+404,4,[(.write,localPtr p b 64,1)]⟩,
   ⟨b.entry+408,4,[(.write,localPtr p b 65,1)]⟩,
   ⟨b.entry+412,4,[(.read,b.stream,4)]⟩,
   ⟨b.entry+416,4,[(.write,localPtr p b 66,2)]⟩,
   ⟨b.entry+420,4,[(.read,b.request+24,4)]⟩,
   ⟨b.entry+424,4,[(.write,localPtr p b 68,4)]⟩]

theorem refHeadScope (e : Loaded l a) : Scoped os.profile a.b (refHeadLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 400)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 64,1)) (show writes os.profile a.b (localPtr os.profile a.b 64) 1 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 408)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 65,1)) (show writes os.profile a.b (localPtr os.profile a.b 65) 1 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 412)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.stream,4)) (show reads os.profile a.b (a.b.stream) 4 from
        .inr (.inl (includes (by change 4 ≤ 352;decide)))))) ?_
  refine Scoped.cons (g.observed (d := 416)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 66,2)) (show writes os.profile a.b (localPtr os.profile a.b 66) 2 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 420)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request+24,4)) (show reads os.profile a.b (a.b.request+24) 4 from
        .inr (.inr (.inl (inside_offset g.args (d := 24) (w := 4) (by change 24+4 ≤ 64;decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 424)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 68,4)) (show writes os.profile a.b (localPtr os.profile a.b 68) 4 from
        localWrite g (by decide) (by decide)))) ?_
  exact .empty

def refTailLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+428,4,[(.read,b.request,8)]⟩,
   ⟨b.entry+432,4,[]⟩,
   ⟨b.entry+436,4,[(.write,localPtr p b 72,8)]⟩,
   ⟨b.entry+440,4,[]⟩,
   ⟨b.entry+444,4,[]⟩]

theorem refTailScope (e : Loaded l a) : Scoped os.profile a.b (refTailLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 428)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.request,8)) (show reads os.profile a.b (a.b.request) 8 from
        .inr (.inr (.inl (includes (by change 8 ≤ 64;decide))))))) ?_
  refine Scoped.cons (g.observed (d := 432)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 436)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.write,localPtr os.profile a.b 72,8)) (show writes os.profile a.b (localPtr os.profile a.b 72) 8 from
        localWrite g (by decide) (by decide)))) ?_
  refine Scoped.cons (g.observed (d := 440)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 444)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

end Quic.StreamFrame.ARM64
