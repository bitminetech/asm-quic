import Proofs.QuicSegmentAddARM64Return
import Proofs.QuicSegmentAddHandoff
import Proofs.QuicSegmentAddBaseline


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

theorem frameStore (e : Loaded load a) (d w : Nat)
    (fit : d+w ≤ 112) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq _ os]
  exact e.geometry.frameWord (by rw [show Registered.frame os.profile = 112 by cases os <;> rfl];exact fit) pos


theorem saveStore (e : Loaded load a) (d w : Nat) (fit : d+w ≤ 96) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (saveBase a.b + BitVec.ofNat 64 d) w := by
  have ok := frameStore e (0+d) w (by omega) pos
  rw [BitVec.ofNat_add,←BitVec.add_assoc] at ok
  exact ok

theorem pushScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+0,16) from .inr (.inr (saveStore e 0 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+16,16) from .inr (.inr (saveStore e 16 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+32,16) from .inr (.inr (saveStore e 32 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+48,16) from .inr (.inr (saveStore e 48 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+64,16) from .inr (.inr (saveStore e 64 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+80,16) from .inr (.inr (saveStore e 80 16 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem exitScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 268) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+80,16) from .inr (.inr (.inr (Geometry.inStack (saveStore e 80 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 272) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+64,16) from .inr (.inr (.inr (Geometry.inStack (saveStore e 64 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 276) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+48,16) from .inr (.inr (.inr (Geometry.inStack (saveStore e 48 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 280) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+32,16) from .inr (.inr (.inr (Geometry.inStack (saveStore e 32 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 284) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+16,16) from .inr (.inr (.inr (Geometry.inStack (saveStore e 16 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 288) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+0,16) from .inr (.inr (.inr (Geometry.inStack (saveStore e 0 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 292) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

abbrev Bank (a : Invocation os) (m : Bytes) :=
  Spill (saveBase a.b) (saved a) m

structure Live (a : Invocation os) (s : State) (off : Nat) : Prop where
  atPC : At a s off
  stack : s.sp = frameBase a.b
  bank : Bank a (bytes s.mem)
  out : reg s 19 = a.b.outcome
  vector : s.vregs = a.initial.vregs
  thread : s.tpidrEl0 = a.initial.tpidrEl0
  fpsr : s.fpsr = a.initial.fpsr
  reserved : s.regs.read 18 = a.initial.regs.read 18
  zero : s.regs.read 31 = a.initial.regs.read 31


structure Iteration (a : Invocation os) (s : State) (off : Nat)
    (m : Bytes) (pos anchor : Nat) : Prop where
  active : Live a s off
  state : reg s 27 = a.b.state
  limit : reg s 23 = BitVec.ofNat 64 a.x.request.stop
  position : reg s 21 = BitVec.ofNat 64 pos
  source : reg s 22 = a.b.data + BitVec.ofNat 64 (a.x.request.source pos)
  link : reg s 24 = a.b.state + BitVec.ofNat 64 (anchor)
  arena : Mirror a.b.extent (view (bytes s.mem) a.b.state) m

end Quic.SegmentAdd.ARM64
