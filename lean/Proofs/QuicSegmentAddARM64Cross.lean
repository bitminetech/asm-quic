import Proofs.QuicSegmentAddARM64ReadNode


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


variable {pos anchor node edge : Nat} {m : Bytes}

theorem sourceStep (q : Request) (a : Address) (low : q.start ≤ pos) (le : pos ≤ edge) :
    a + BitVec.ofNat 64 (q.source pos) + (BitVec.ofNat 64 edge - BitVec.ofNat 64 pos) =
    a + BitVec.ofNat 64 (q.source edge) := by
  have eq : q.source edge + pos = q.source pos + edge := by unfold Request.source;omega
  have h := congrArg (BitVec.ofNat 64) eq
  rw [BitVec.ofNat_add,BitVec.ofNat_add] at h
  bv_omega

def crossLog (b : Buffers) : List Event :=
  [⟨b.entry + 112,4,[]⟩,
   ⟨b.entry + 116,4,[]⟩,
   ⟨b.entry + 120,4,[]⟩]

theorem crossScope (e : Loaded load a) :
    Scoped os.profile a.b (crossLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem cross (e : Loaded load a) (c : Inspect a s m pos anchor node 112)
    (low : a.x.request.start ≤ pos) (le : pos ≤ edge)
    (high : reg s 11 = BitVec.ofNat 64 edge) :
    ∃ t, Runs a (crossLog a.b) s t ∧ Iteration a t 124 m edge anchor ∧
      reg t 9 = a.b.state + BitVec.ofNat 64 (node) := by
  have it := c.link.iter
  have h := it.active
  have p := h.atPC
  let u29 := opcb15016c s
  have r28 := site28 e p
  have p29 : At a u29 116 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u30 := op8b0c02d6 u29
  have r29 := site29 e p29
  have p30 : At a u30 120 := by
    refine ⟨?_,p29.live,p29.frame⟩
    change u29.pc + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  let u31 := opaa0b03f5 u30
  have r30 := site30 e p30
  have p31 : At a u31 124 := by
    refine ⟨?_,p30.live,p30.frame⟩
    change u30.pc + 4 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  have run := r28.append (r29.append (r30))
  refine ⟨u31,run,⟨⟨p31,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,high,?_,it.link,it.arena⟩,c.addr⟩
  change reg s 22 + (reg s 11 - reg s 21) = _
  rw [it.source,high,it.position,sourceStep _ _ low le]

def followLog (b : Buffers) : List Event :=
  [⟨b.entry + 124,4,[]⟩,
   ⟨b.entry + 128,4,[]⟩]

theorem followScope (e : Loaded load a) :
    Scoped os.profile a.b (followLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem follow (e : Loaded load a) (it : Iteration a s 124 m pos anchor)
    (addr : reg s 9 = a.b.state + BitVec.ofNat 64 (node)) :
    ∃ t, Runs a (followLog a.b) s t ∧ Iteration a t 56 m pos node := by
  have h := it.active
  have p := h.atPC
  let u32 := opaa0903f8 s
  have r31 := site31 e p
  have p32 : At a u32 128 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have r32 := site32 e p32
  let next := op17ffffee u32
  have dest : next.pc = a.b.entry + BitVec.ofNat 64 56 := by
    change u32.pc + (-72) = _
    rw [p32.pc]
    unfold buffers
    bv_omega
  have run := r31.append r32
  have atNext : At a next 56 := ⟨dest,h.atPC.live,h.atPC.frame⟩
  exact ⟨next,run,⟨⟨atNext,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,addr,it.arena⟩⟩

end Quic.SegmentAdd.ARM64
