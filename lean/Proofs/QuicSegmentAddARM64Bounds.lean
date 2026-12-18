import Proofs.QuicSegmentAddARM64Compare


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

variable {m : Bytes} {pos anchor node : Nat}

def finishedLog (b : Buffers) : List Event :=
  [⟨b.entry + 56,4,[]⟩,
   ⟨b.entry + 60,4,[]⟩]

theorem finishedScope (e : Loaded load a) :
    Scoped os.profile a.b (finishedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem finished (e : Loaded load a) (c : Iteration a s 56 m pos anchor)
    (lo : pos < 2^64) (hi : a.x.request.stop < 2^64) :
    ∃ t, Runs a (finishedLog a.b) s t ∧
      Iteration a t (if a.x.request.stop ≤ pos then 256 else 64) m pos anchor := by
  have it := c
  have h := it.active
  have p := h.atPC
  let u15 := opeb1702bf s
  have r14 := site14 e p
  have p15 : At a u15 60 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site15 e p15
  have cond : ConditionHolds .CS u15.pstate = decide (a.x.request.stop ≤ pos) := by
    unfold u15 opeb1702bf
    dsimp only
    rw [unsignedGE,it.position,it.limit]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
  let dest := a.b.entry + BitVec.ofNat 64 (if a.x.request.stop ≤ pos then 256 else 64)
  let z := {u15 with pc := dest}
  have jump : op54000622 u15 = z := by
    unfold op54000622 z dest
    rw [cond,p15.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r14.append q
  exact ⟨z,path,⟨⟨⟨rfl,p15.live,p15.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩⟩

def isNullLog (b : Buffers) : List Event :=
  [⟨b.entry + 68,4,[]⟩]

theorem isNullScope (e : Loaded load a) :
    Scoped os.profile a.b (isNullLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem isNull (e : Loaded load a) (c : Linked a s m pos anchor node 68)
    (lo : node < 2^64) :
    ∃ t, Runs a (isNullLog a.b) s t ∧
      Linked a t m pos anchor node (if node = 0 then 144 else 72) := by
  have ln := c
  have it := ln.iter
  have h := it.active
  have p := h.atPC
  have q := site17 e p
  have cond : (reg s 25 == 0#64) = decide (node = 0) := by
    rw [ln.successor]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if node = 0 then 144 else 72)
  let z := {s with pc := dest}
  have jump : opb4000279 s = z := by
    unfold opb4000279 z dest
    rw [cond,p.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := q
  exact ⟨z,path,⟨⟨⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,ln.successor⟩⟩


end Quic.SegmentAdd.ARM64
