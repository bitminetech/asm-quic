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

def behindLog (b : Buffers) : List Event :=
  [⟨b.entry + 86,3,[]⟩,
   ⟨b.entry + 89,2,[]⟩]

theorem behindScope (e : Loaded load a) :
    Scoped os.profile a.b (behindLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 86) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 89) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem behind (e : Loaded load a) (c : Inspect a s m pos anchor node 86)
    {edge : Nat} (value : s.regs.r8 = BitVec.ofNat 64 edge)
    (lo : pos < 2^64) (hi : edge < 2^64) :
    ∃ t, Runs a (behindLog a.b) s t ∧
      Inspect a t m pos anchor node (if edge ≤ pos then 117 else 91) := by
  have ln := c.link
  have it := ln.iter
  have h := it.active
  have p := h.atPC
  let u27 := op4d39c4 s
  have r26 := site26 e p
  have p27 : At a u27 89 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site27 e p27
  have cond : Cc.ae.eval u27.flags = decide (edge ≤ pos) := by
    unfold u27 op4d39c4
    dsimp only
    rw [unsignedGE,it.position,value]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
  let dest := a.b.entry + BitVec.ofNat 64 (if edge ≤ pos then 117 else 91)
  let z := {u27 with rip := dest}
  have jump : op731a u27 = z := by
    unfold op731a z dest
    rw [cond,p27.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 89#64 + 2 + 26 = a.b.entry + BitVec.ofNat 64 117 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 117 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r26.append q
  simp only [observe,p.pc,p27.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨⟨⟨rfl,p27.live,p27.frame⟩,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,ln.successor,ln.savedNode⟩,c.addr,c.low,c.high⟩⟩

def hasGapLog (b : Buffers) : List Event :=
  [⟨b.entry + 91,3,[]⟩,
   ⟨b.entry + 94,2,[]⟩]

theorem hasGapScope (e : Loaded load a) :
    Scoped os.profile a.b (hasGapLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 91) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 94) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hasGap (e : Loaded load a) (c : Inspect a s m pos anchor node 91)
    {edge : Nat} (value : s.regs.rdx = BitVec.ofNat 64 edge)
    (lo : pos < 2^64) (hi : edge < 2^64) :
    ∃ t, Runs a (hasGapLog a.b) s t ∧
      Inspect a t m pos anchor node (if pos < edge then 125 else 96) := by
  have ln := c.link
  have it := ln.iter
  have h := it.active
  have p := h.atPC
  let u29 := op4939d4 s
  have r28 := site28 e p
  have p29 : At a u29 94 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site29 e p29
  have cond : Cc.b.eval u29.flags = decide (pos < edge) := by
    unfold u29 op4939d4
    dsimp only
    rw [unsignedLT,it.position,value]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
  let dest := a.b.entry + BitVec.ofNat 64 (if pos < edge then 125 else 96)
  let z := {u29 with rip := dest}
  have jump : op721d u29 = z := by
    unfold op721d z dest
    rw [cond,p29.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 94#64 + 2 + 29 = a.b.entry + BitVec.ofNat 64 125 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 125 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r28.append q
  simp only [observe,p.pc,p29.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨⟨⟨rfl,p29.live,p29.frame⟩,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,ln.successor,ln.savedNode⟩,c.addr,c.low,c.high⟩⟩

def coveredLog (b : Buffers) : List Event :=
  [⟨b.entry + 96,3,[]⟩,
   ⟨b.entry + 99,6,[]⟩]

theorem coveredScope (e : Loaded load a) :
    Scoped os.profile a.b (coveredLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 96) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 99) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem covered (e : Loaded load a) (c : Inspect a s m pos anchor node 96)
    {edge : Nat} (value : s.regs.r8 = BitVec.ofNat 64 edge)
    (lo : edge < 2^64) (hi : a.x.request.stop < 2^64) :
    ∃ t, Runs a (coveredLog a.b) s t ∧
      Inspect a t m pos anchor node (if a.x.request.stop ≤ edge then 254 else 105) := by
  have ln := c.link
  have it := ln.iter
  have h := it.active
  have p := h.atPC
  let u31 := op4d39f0 s
  have r30 := site30 e p
  have p31 : At a u31 99 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site31 e p31
  have cond : Cc.ae.eval u31.flags = decide (a.x.request.stop ≤ edge) := by
    unfold u31 op4d39f0
    dsimp only
    rw [unsignedGE,value,it.limit]
    simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi]
  let dest := a.b.entry + BitVec.ofNat 64 (if a.x.request.stop ≤ edge then 254 else 105)
  let z := {u31 with rip := dest}
  have jump : op0f8395000000 u31 = z := by
    unfold op0f8395000000 z dest
    rw [cond,p31.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 99#64 + 6 + 149 = a.b.entry + BitVec.ofNat 64 254 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 254 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r30.append q
  simp only [observe,p.pc,p31.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨⟨⟨rfl,p31.live,p31.frame⟩,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,ln.successor,ln.savedNode⟩,c.addr,c.low,c.high⟩⟩


end Quic.SegmentAdd.X86_64
