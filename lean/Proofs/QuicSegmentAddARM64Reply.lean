import Proofs.QuicSegmentAddARM64Resumed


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


variable {m : Bytes} {g : Gap} {node : Nat}

structure Reply (a : Invocation os) (s : State) (m : Bytes) (g : Gap) (node off : Nat) : Prop where
  iter : Iteration a s off (allocatedArena m g) g.start g.link
  locals : Locals a s g
  successor : reg s 0 = BitVec.ofNat 64 node

def replyLog (b : Buffers) : List Event :=
  [⟨b.entry + 176,4,[(.read,frameBase b + 104,8)]⟩]

theorem replyScope (e : Loaded load a) :
    Scoped os.profile a.b (replyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b + 104,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 104 8 (by decide) (by decide)))))))) ?_
  exact Scoped.empty

theorem readReply (e : Loaded load a) (r : Resumed a s 176 m g)
    (w : wordAt (bytes s.mem) (a.b.output os.profile) = BitVec.ofNat 64 node) :
    ∃ t, Runs a (replyLog a.b) s t ∧ Reply a t m g node 180 := by
  have it := r.iter
  have h := it.active
  have slot := e.geometry.output
  have fit := subvalid e.geometry.scratch slot.1
  rw [outputAddr] at slot fit w
  have p := h.atPC
  let u45 := opf94037e0 s
  have r44 := site44 e p (aligned_sp e h.stack) (p.frame.read e _ _ (by rw [h.stack];exact .inr (.inr (.inr (Geometry.inStack slot.1)))) )
  have p45 : At a u45 180 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r44
  simp only [observe,h.stack] at run
  refine ⟨u45,run,⟨⟨p45,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,⟨r.locals.successor,r.locals.stop⟩,?_⟩
  change s.mem.read64 (s.sp + 104) = _
  rw [h.stack,read_word _ _ fit];exact w

def emptyTestLog (b : Buffers) : List Event :=
  [⟨b.entry + 180,4,[]⟩]

theorem emptyTestScope (e : Loaded load a) :
    Scoped os.profile a.b (emptyTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptyTest (e : Loaded load a) (c : Reply a s m g node 180)
    (lo : node < 2^64) :
    ∃ t, Runs a (emptyTestLog a.b) s t ∧
      Reply a t m g node (if node = 0 then 248 else 184) := by
  have ln := c
  have it := ln.iter
  have h := it.active
  have p := h.atPC
  have q := site45 e p
  have cond : (reg s 0 == 0#64) = decide (node = 0) := by
    rw [ln.successor]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if node = 0 then 248 else 184)
  let z := {s with pc := dest}
  have jump : opb4000220 s = z := by
    unfold opb4000220 z dest
    rw [cond,p.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := q
  exact ⟨z,path,⟨⟨⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,⟨ln.locals.successor,ln.locals.stop⟩,ln.successor⟩⟩


end Quic.SegmentAdd.ARM64
