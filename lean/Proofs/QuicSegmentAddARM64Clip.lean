import Proofs.QuicSegmentAddARM64Traverse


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


variable {pos anchor node : Nat} {m : Bytes}

structure Chosen (a : Invocation os) (s : State) (m : Bytes) (g : Gap) : Prop where
  link : Linked a s m g.start g.link g.successor 148
  stop : reg s 26 = BitVec.ofNat 64 g.stop

def tailLog (b : Buffers) : List Event :=
  [⟨b.entry + 144,4,[]⟩]

theorem tailScope (e : Loaded load a) :
    Scoped os.profile a.b (tailLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tailChoice (e : Loaded load a) (l : Linked a s m pos anchor node 144) :
    ∃ t, Runs a (tailLog a.b) s t ∧ Chosen a t m ⟨anchor,node,pos,a.x.request.stop⟩ := by
  have it := l.iter
  have h := it.active
  have p := h.atPC
  let u37 := opaa1703fa s
  have r36 := site36 e p
  have p37 : At a u37 148 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r36
  exact ⟨u37,run,⟨⟨⟨p37,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,l.successor⟩,it.limit⟩

def clipLog (b : Buffers) : List Event :=
  [⟨b.entry + 132,4,[]⟩,
   ⟨b.entry + 136,4,[]⟩,
   ⟨b.entry + 140,4,[]⟩]

theorem clipScope (e : Loaded load a) :
    Scoped os.profile a.b (clipLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem clipChoice (e : Loaded load a) (c : Inspect a s m pos anchor node 132)
    (high : left a.x.arena node < 2^64) :
    ∃ t, Runs a (clipLog a.b) s t ∧
      Chosen a t m ⟨anchor,node,pos,min a.x.request.stop (left a.x.arena node)⟩ := by
  have l := c.link
  have it := l.iter
  have h := it.active
  have p := h.atPC
  let u34 := opeb0a02ff s
  have r33 := site33 e p
  have p34 : At a u34 136 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u35 := op9a8a32fa u34
  have r34 := site34 e p34
  have p35 : At a u35 140 := by
    refine ⟨?_,p34.live,p34.frame⟩
    change u34.pc + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  have run := r33.append (r34)
  have r35 := site35 e p35
  let next := op14000002 u35
  have dest : next.pc = a.b.entry + BitVec.ofNat 64 148 := by
    change u35.pc + 8 = _
    rw [p35.pc]
    unfold buffers
    bv_omega
  have destPC : At a next 148 := ⟨dest,h.atPC.live,h.atPC.frame⟩
  refine ⟨next,run.append r35,⟨⟨⟨destPC,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,l.successor⟩,?_⟩
  change (if ConditionHolds .CC (AddWithCarry64 (reg s 23) (~~~(reg s 10)) true).2 then reg s 23 else reg s 10) =
    BitVec.ofNat 64 (min a.x.request.stop (left a.x.arena node))
  rw [unsignedLT,it.limit,c.low]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt (stopBound e),decide_eq_true_eq]
  split
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]

end Quic.SegmentAdd.ARM64
