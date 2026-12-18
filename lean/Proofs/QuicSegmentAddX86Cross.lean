import Proofs.QuicSegmentAddX86ReadNode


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


variable {pos anchor node edge : Nat} {m : Bytes}

theorem sourceStep (q : Request) (a : Address) (low : q.start ≤ pos) (le : pos ≤ edge) :
    a + BitVec.ofNat 64 (q.source pos) + (BitVec.ofNat 64 edge - BitVec.ofNat 64 pos) =
    a + BitVec.ofNat 64 (q.source edge) := by
  have eq : q.source edge + pos = q.source pos + edge := by unfold Request.source;omega
  have h := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_add,BitVec.ofNat_add] at h
  bv_omega

def crossLog (b : Buffers) : List Event :=
  [⟨b.entry + 105,3,[]⟩,
   ⟨b.entry + 108,3,[]⟩,
   ⟨b.entry + 111,3,[]⟩,
   ⟨b.entry + 114,3,[]⟩]

theorem crossScope (e : Loaded load a) :
    Scoped os.profile a.b (crossLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 105) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 108) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 111) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 114) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem cross (e : Loaded load a) (c : Inspect a s m pos anchor node 105)
    (low : a.x.request.start ≤ pos) (le : pos ≤ edge)
    (high : s.regs.r8 = BitVec.ofNat 64 edge) :
    ∃ t, Runs a (crossLog a.b) s t ∧ Iteration a t 117 m edge anchor ∧
      t.regs.rax = a.b.state + BitVec.ofNat 64 (node) := by
  have it := c.link.iter
  have h := it.active
  have p := h.atPC
  let u33 := op4c89c1 s
  have r32 := site32 e p
  have p33 : At a u33 108 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u34 := op4c29e1 u33
  have r33 := site33 e p33
  have p34 : At a u34 111 := by
    refine ⟨?_,p33.live,p33.frame⟩
    change u33.rip + 3 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  let u35 := op4901cd u34
  have r34 := site34 e p34
  have p35 : At a u35 114 := by
    refine ⟨?_,p34.live,p34.frame⟩
    change u34.rip + 3 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  let u36 := op4d89c4 u35
  have r35 := site35 e p35
  have p36 : At a u36 117 := by
    refine ⟨?_,p35.live,p35.frame⟩
    change u35.rip + 3 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  have run := r32.append (r33.append (r34.append (r35)))
  simp only [observe,p.pc,p33.pc,p34.pc,p35.pc,List.cons_append,List.nil_append] at run
  refine ⟨u36,run,⟨⟨p36,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,high,?_,it.link,it.arena⟩,c.addr⟩
  change s.regs.r13 + (s.regs.r8 - s.regs.r12) = _
  rw [it.source,high,it.position,sourceStep _ _ low le]

def followLog (b : Buffers) : List Event :=
  [⟨b.entry + 117,3,[]⟩,
   ⟨b.entry + 120,2,[]⟩]

theorem followScope (e : Loaded load a) :
    Scoped os.profile a.b (followLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 117) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 120) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem follow (e : Loaded load a) (it : Iteration a s 117 m pos anchor)
    (addr : s.regs.rax = a.b.state + BitVec.ofNat 64 (node)) :
    ∃ t, Runs a (followLog a.b) s t ∧ Iteration a t 48 m pos node := by
  have h := it.active
  have p := h.atPC
  let u37 := op4889c5 s
  have r36 := site36 e p
  have p37 : At a u37 120 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have dest : u37.rip + 2 + (-74) = a.b.entry + BitVec.ofNat 64 48 := by
    rw [p37.pc]
    unfold buffers
    bv_omega
  have r37 := site37 e p37 (by rw [dest];exact canonicalSite e 48 (by decide))
  let next := opebb6 u37
  have run := r36.append r37
  simp only [observe,p.pc,p37.pc,List.cons_append,List.nil_append] at run
  have atNext : At a next 48 := ⟨dest,h.atPC.live,h.atPC.frame⟩
  exact ⟨next,run,⟨⟨atNext,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,addr,it.arena⟩⟩

end Quic.SegmentAdd.X86_64
