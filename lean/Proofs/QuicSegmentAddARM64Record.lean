import Proofs.QuicSegmentAddARM64Request
import Proofs.QuicSegmentAddFields


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


variable {m n : Bytes} {g : Gap} {node : Nat}

structure StartCopy (a : Invocation os) (s : State) (m : Bytes) (g : Gap) (node : Nat) : Prop where
  iter : Iteration a s 216 (g.headers node (allocatedArena m g)) g.start node
  locals : Locals a s g
  dest : reg s 9 = recordPtr a.b node + 24
  count : reg s 10 = BitVec.ofNat 64 g.length

theorem StackBank (e : Loaded load a) (h : Bank a m)
    (same : StackSame os.profile a.b m n) : Bank a n := by
  intro j hj
  exact (same _ (save_cell e j hj).read).trans (h j hj)

def headerLog (b : Buffers) (g : Gap) (node : Nat) : List Event :=
  [⟨b.entry + 184,4,[]⟩,
   ⟨b.entry + 188,4,[(.write,recordPtr b node,8)]⟩,
   ⟨b.entry + 192,4,[(.write,recordPtr b node + 8,8)]⟩,
   ⟨b.entry + 196,4,[]⟩,
   ⟨b.entry + 200,4,[(.write,recordPtr b node + 16,8)]⟩,
   ⟨b.entry + 204,4,[(.write,recordPtr b g.link,8)]⟩,
   ⟨b.entry + 208,4,[]⟩,
   ⟨b.entry + 212,4,[]⟩]

theorem headerScope (e : Loaded load a) (room : Space a.b a.x.request g node) :
    Scoped os.profile a.b (headerLog a.b g node) := by
  have geo := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (geo.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (geo.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,recordPtr a.b node,8) from .inr (.inl room.head.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,recordPtr a.b node + 8,8) from .inr (.inl room.offset.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (geo.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,recordPtr a.b node + 16,8) from .inr (.inl room.count.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,recordPtr a.b g.link,8) from .inr (.inl room.link.hit)))) ?_
  refine Scoped.cons (geo.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (geo.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.SegmentAdd.ARM64
