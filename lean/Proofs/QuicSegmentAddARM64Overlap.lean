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

def behindLog (b : Buffers) : List Event :=
  [⟨b.entry + 88,4,[]⟩,
   ⟨b.entry + 92,4,[]⟩]

theorem behindScope (e : Loaded load a) :
    Scoped os.profile a.b (behindLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem behind (e : Loaded load a) (c : Inspect a s m pos anchor node 88)
    {edge : Nat} (value : reg s 11 = BitVec.ofNat 64 edge)
    (lo : pos < 2^64) (hi : edge < 2^64) :
    ∃ t, Runs a (behindLog a.b) s t ∧
      Inspect a t m pos anchor node (if edge ≤ pos then 124 else 96) := by
  have ln := c.link
  have it := ln.iter
  have h := it.active
  have p := h.atPC
  let u23 := opeb0b02bf s
  have r22 := site22 e p
  have p23 : At a u23 92 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site23 e p23
  have cond : ConditionHolds .CS u23.pstate = decide (edge ≤ pos) := by
    unfold u23 opeb0b02bf
    dsimp only
    rw [unsignedGE,it.position,value]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
  let dest := a.b.entry + BitVec.ofNat 64 (if edge ≤ pos then 124 else 96)
  let z := {u23 with pc := dest}
  have jump : op54000102 u23 = z := by
    unfold op54000102 z dest
    rw [cond,p23.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r22.append q
  exact ⟨z,path,⟨⟨⟨⟨⟨rfl,p23.live,p23.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,ln.successor⟩,c.addr,c.low,c.high⟩⟩

def hasGapLog (b : Buffers) : List Event :=
  [⟨b.entry + 96,4,[]⟩,
   ⟨b.entry + 100,4,[]⟩]

theorem hasGapScope (e : Loaded load a) :
    Scoped os.profile a.b (hasGapLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hasGap (e : Loaded load a) (c : Inspect a s m pos anchor node 96)
    {edge : Nat} (value : reg s 10 = BitVec.ofNat 64 edge)
    (lo : pos < 2^64) (hi : edge < 2^64) :
    ∃ t, Runs a (hasGapLog a.b) s t ∧
      Inspect a t m pos anchor node (if pos < edge then 132 else 104) := by
  have ln := c.link
  have it := ln.iter
  have h := it.active
  have p := h.atPC
  let u25 := opeb0a02bf s
  have r24 := site24 e p
  have p25 : At a u25 100 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site25 e p25
  have cond : ConditionHolds .CC u25.pstate = decide (pos < edge) := by
    unfold u25 opeb0a02bf
    dsimp only
    rw [unsignedLT,it.position,value]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
  let dest := a.b.entry + BitVec.ofNat 64 (if pos < edge then 132 else 104)
  let z := {u25 with pc := dest}
  have jump : op54000103 u25 = z := by
    unfold op54000103 z dest
    rw [cond,p25.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r24.append q
  exact ⟨z,path,⟨⟨⟨⟨⟨rfl,p25.live,p25.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,ln.successor⟩,c.addr,c.low,c.high⟩⟩

def coveredLog (b : Buffers) : List Event :=
  [⟨b.entry + 104,4,[]⟩,
   ⟨b.entry + 108,4,[]⟩]

theorem coveredScope (e : Loaded load a) :
    Scoped os.profile a.b (coveredLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem covered (e : Loaded load a) (c : Inspect a s m pos anchor node 104)
    {edge : Nat} (value : reg s 11 = BitVec.ofNat 64 edge)
    (lo : edge < 2^64) (hi : a.x.request.stop < 2^64) :
    ∃ t, Runs a (coveredLog a.b) s t ∧
      Inspect a t m pos anchor node (if a.x.request.stop ≤ edge then 256 else 112) := by
  have ln := c.link
  have it := ln.iter
  have h := it.active
  have p := h.atPC
  let u27 := opeb17017f s
  have r26 := site26 e p
  have p27 : At a u27 108 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site27 e p27
  have cond : ConditionHolds .CS u27.pstate = decide (a.x.request.stop ≤ edge) := by
    unfold u27 opeb17017f
    dsimp only
    rw [unsignedGE,value,it.limit]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
  let dest := a.b.entry + BitVec.ofNat 64 (if a.x.request.stop ≤ edge then 256 else 112)
  let z := {u27 with pc := dest}
  have jump : op540004a2 u27 = z := by
    unfold op540004a2 z dest
    rw [cond,p27.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r26.append q
  exact ⟨z,path,⟨⟨⟨⟨⟨rfl,p27.live,p27.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,ln.successor⟩,c.addr,c.low,c.high⟩⟩


end Quic.SegmentAdd.ARM64
