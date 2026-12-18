import Proofs.QuicSegmentAddX86Request
import Proofs.QuicSegmentAddFields


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


variable {m n : Bytes} {g : Gap} {node : Nat}

structure StartCopy (a : Invocation os) (s : Cpu) (m : Bytes) (g : Gap) (node : Nat) : Prop where
  iter : Iteration a s 216 (g.headers node (allocatedArena m g)) g.start node
  locals : Locals a s g
  dest : s.regs.rcx = recordPtr a.b node + 24
  count : s.regs.rdx = BitVec.ofNat 64 g.length

theorem StackBank (e : Loaded load a) (h : Bank a m)
    (same : StackSame os.profile a.b m n) : Bank a n := by
  intro j hj
  exact (same _ (save_cell e j hj).read).trans (h j hj)


theorem StackLocals (e : Loaded load a) (h : Locals a s g)
    (same : StackSame os.profile a.b (bytes s.mem) (bytes t.mem)) : Locals a t g :=
  ⟨(same _ (localCell e (d := 16) (by decide) (by decide)).read).trans h.successor,
    (same _ (localCell e (d := 24) (by decide) (by decide)).read).trans h.stop⟩

def headerLog (b : Buffers) (g : Gap) (node : Nat) : List Event :=
  [⟨b.entry + 177,4,[]⟩,
   ⟨b.entry + 181,5,[(.read,frameBase b + 16,8)]⟩,
   ⟨b.entry + 186,3,[(.write,recordPtr b node,8)]⟩,
   ⟨b.entry + 189,4,[(.write,recordPtr b node + 8,8)]⟩,
   ⟨b.entry + 193,5,[(.read,frameBase b + 24,8)]⟩,
   ⟨b.entry + 198,3,[]⟩,
   ⟨b.entry + 201,4,[(.write,recordPtr b node + 16,8)]⟩,
   ⟨b.entry + 205,4,[(.write,recordPtr b g.link,8)]⟩,
   ⟨b.entry + 209,3,[]⟩,
   ⟨b.entry + 212,4,[]⟩]

theorem headerScope (e : Loaded load a) (room : Space a.b a.x.request g node) :
    Scoped os.profile a.b (headerLog a.b g node) := by
  have geo := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (geo.observed (d := 177) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (geo.observed (d := 181) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b + 16,8) from .inr (.inr (.inr (localCell e (d := 16) (by decide) (by decide)).read))))) ?_
  refine Scoped.cons (geo.observed (d := 186) (w := 3) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,recordPtr a.b node,8) from .inr (.inl room.head.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 189) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,recordPtr a.b node + 8,8) from .inr (.inl room.offset.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 193) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b + 24,8) from .inr (.inr (.inr (localCell e (d := 24) (by decide) (by decide)).read))))) ?_
  refine Scoped.cons (geo.observed (d := 198) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (geo.observed (d := 201) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,recordPtr a.b node + 16,8) from .inr (.inl room.count.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 205) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,recordPtr a.b g.link,8) from .inr (.inl room.link.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 209) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (geo.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.SegmentAdd.X86_64
