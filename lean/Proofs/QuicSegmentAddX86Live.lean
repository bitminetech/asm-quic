import Proofs.QuicSegmentAddX86Return
import Proofs.QuicSegmentAddHandoff
import Proofs.QuicSegmentAddBaseline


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

theorem frameStore (e : Loaded load a) (d w : Nat)
    (fit : d+w ≤ 104) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq _ os]
  exact e.geometry.frameWord (by rw [show Registered.frame os.profile = 104 by cases os <;> rfl];exact fit) pos

theorem pushedWord (e : Loaded load a) (d : Nat) (pos : 8 ≤ d) (hi : d ≤ 48) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 d) 8 := by
  have eq : a.b.sp - BitVec.ofNat 64 d = frameBase a.b + BitVec.ofNat 64 (104-d) := by
    have z : 104-d+d = 104 := by omega
    have w := congrArg (BitVec.ofNat 64) z
    rw [BitVec.ofNat_add] at w
    unfold frameBase
    bv_omega
  rw [eq]
  exact frameStore e _ _ (by omega) (by decide)

theorem pushScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-8,8) from .inr (.inr (pushedWord e 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-16,8) from .inr (.inr (pushedWord e 16 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-24,8) from .inr (.inr (pushedWord e 24 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-32,8) from .inr (.inr (pushedWord e 32 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-40,8) from .inr (.inr (pushedWord e 40 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-48,8) from .inr (.inr (pushedWord e 48 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem exitScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 261) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 265) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-48,8) from .inr (.inr (.inr (Geometry.inStack (pushedWord e 48 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 267) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-40,8) from .inr (.inr (.inr (Geometry.inStack (pushedWord e 40 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 269) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-32,8) from .inr (.inr (.inr (Geometry.inStack (pushedWord e 32 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 271) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-24,8) from .inr (.inr (.inr (Geometry.inStack (pushedWord e 24 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 273) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-16,8) from .inr (.inr (.inr (Geometry.inStack (pushedWord e 16 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 274) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-8,8) from .inr (.inr (.inr (Geometry.inStack (pushedWord e 8 (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 275) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp,8) from .inr (.inr (.inr (return_slot e)))))) ?_
  exact Scoped.empty

abbrev Bank (a : Invocation os) (m : Bytes) :=
  Spill (saveBase a.b) (saved a) m

structure Live (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  atPC : At a s off
  stack : s.regs.rsp = frameBase a.b
  bank : Bank a (bytes s.mem)
  ambient : Quic.HeapFree.X86_64.ambient s = Quic.HeapFree.X86_64.ambient a.initial
  out : s.regs.rbx = a.b.outcome


structure Iteration (a : Invocation os) (s : Cpu) (off : Nat)
    (m : Bytes) (pos anchor : Nat) : Prop where
  active : Live a s off
  state : s.regs.r15 = a.b.state
  limit : s.regs.r14 = BitVec.ofNat 64 a.x.request.stop
  position : s.regs.r12 = BitVec.ofNat 64 pos
  source : s.regs.r13 = a.b.data + BitVec.ofNat 64 (a.x.request.source pos)
  link : s.regs.rbp = a.b.state + BitVec.ofNat 64 (anchor)
  arena : Mirror a.b.extent (view (bytes s.mem) a.b.state) m

end Quic.SegmentAdd.X86_64
