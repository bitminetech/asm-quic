import Proofs.QuicSegmentAddX86Compare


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

variable {m : Bytes} {pos anchor node : Nat}

def finishedLog (b : Buffers) : List Event :=
  [⟨b.entry + 48,3,[]⟩,
   ⟨b.entry + 51,6,[]⟩]

theorem finishedScope (e : Loaded load a) :
    Scoped os.profile a.b (finishedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 48) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 51) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem finished (e : Loaded load a) (c : Iteration a s 48 m pos anchor)
    (lo : pos < 2^64) (hi : a.x.request.stop < 2^64) :
    ∃ t, Runs a (finishedLog a.b) s t ∧
      Iteration a t (if a.x.request.stop ≤ pos then 254 else 57) m pos anchor := by
  have it := c
  have h := it.active
  have p := h.atPC
  let u17 := op4d39f4 s
  have r16 := site16 e p
  have p17 : At a u17 51 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site17 e p17
  have cond : Cc.ae.eval u17.flags = decide (a.x.request.stop ≤ pos) := by
    unfold u17 op4d39f4
    dsimp only
    rw [unsignedGE,it.position,it.limit]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
  let dest := a.b.entry + BitVec.ofNat 64 (if a.x.request.stop ≤ pos then 254 else 57)
  let z := {u17 with rip := dest}
  have jump : op0f83c5000000 u17 = z := by
    unfold op0f83c5000000 z dest
    rw [cond,p17.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 51#64 + 6 + 197 = a.b.entry + BitVec.ofNat 64 254 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 254 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r16.append q
  simp only [observe,p.pc,p17.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨rfl,p17.live,p17.frame⟩,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩⟩

def isNullLog (b : Buffers) : List Event :=
  [⟨b.entry + 66,3,[]⟩,
   ⟨b.entry + 69,2,[]⟩]

theorem isNullScope (e : Loaded load a) :
    Scoped os.profile a.b (isNullLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 66) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 69) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem isNull (e : Loaded load a) (c : Linked a s m pos anchor node 66)
    (lo : node < 2^64) :
    ∃ t, Runs a (isNullLog a.b) s t ∧
      Linked a t m pos anchor node (if node = 0 then 122 else 71) := by
  have ln := c
  have it := ln.iter
  have h := it.active
  have p := h.atPC
  let u21 := op4885c9 s
  have r20 := site20 e p
  have p21 : At a u21 69 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site21 e p21
  have cond : Cc.e.eval u21.flags = decide (node = 0) := by
    unfold u21 op4885c9
    dsimp only
    rw [testZero,ln.successor]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if node = 0 then 122 else 71)
  let z := {u21 with rip := dest}
  have jump : op7433 u21 = z := by
    unfold op7433 z dest
    rw [cond,p21.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 69#64 + 2 + 51 = a.b.entry + BitVec.ofNat 64 122 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 122 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r20.append q
  simp only [observe,p.pc,p21.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨⟨rfl,p21.live,p21.frame⟩,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,ln.successor,ln.savedNode⟩⟩


end Quic.SegmentAdd.X86_64
