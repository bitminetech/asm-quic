import Proofs.QuicSegmentAddX86Traverse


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


variable {pos anchor node : Nat} {m : Bytes}

structure Chosen (a : Invocation os) (s : Cpu) (m : Bytes) (g : Gap) : Prop where
  link : Linked a s m g.start g.link g.successor 132
  stop : s.regs.rdx = BitVec.ofNat 64 g.stop

def tailLog (b : Buffers) : List Event :=
  [⟨b.entry + 122,3,[]⟩,
   ⟨b.entry + 125,3,[]⟩,
   ⟨b.entry + 128,4,[]⟩]

theorem tailScope (e : Loaded load a) :
    Scoped os.profile a.b (tailLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 122) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 125) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tailChoice (e : Loaded load a) (l : Linked a s m pos anchor node 122) :
    ∃ t, Runs a (tailLog a.b) s t ∧ Chosen a t m ⟨anchor,node,pos,a.x.request.stop⟩ := by
  have it := l.iter
  have h := it.active
  have p := h.atPC
  let u39 := op4c89f2 s
  have r38 := site38 e p
  have p39 : At a u39 125 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u40 := op4c39f2 u39
  have r39 := site39 e p39
  have p40 : At a u40 128 := by
    refine ⟨?_,p39.live,p39.frame⟩
    change u39.rip + 3 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  let u41 := op490f47d6 u40
  have r40 := site40 e p40
  have p41 : At a u41 132 := by
    refine ⟨?_,p40.live,p40.frame⟩
    change u40.rip + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have run := r38.append (r39.append (r40))
  simp only [observe,p.pc,p39.pc,p40.pc,List.cons_append,List.nil_append] at run
  refine ⟨u41,run,⟨⟨⟨p41,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,l.successor,l.savedNode⟩,?_⟩
  change (if Cc.a.eval (Flags.sub .q s.regs.r14 s.regs.r14 s.flags) then s.regs.r14 else s.regs.r14) = _
  rw [ite_self];exact it.limit

def clipLog (b : Buffers) : List Event :=
  [⟨b.entry + 125,3,[]⟩,
   ⟨b.entry + 128,4,[]⟩]

theorem clipScope (e : Loaded load a) :
    Scoped os.profile a.b (clipLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 125) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem clipChoice (e : Loaded load a) (c : Inspect a s m pos anchor node 125)
    (high : left a.x.arena node < 2^64) :
    ∃ t, Runs a (clipLog a.b) s t ∧
      Chosen a t m ⟨anchor,node,pos,min a.x.request.stop (left a.x.arena node)⟩ := by
  have l := c.link
  have it := l.iter
  have h := it.active
  have p := h.atPC
  let u40 := op4c39f2 s
  have r39 := site39 e p
  have p40 : At a u40 128 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u41 := op490f47d6 u40
  have r40 := site40 e p40
  have p41 : At a u41 132 := by
    refine ⟨?_,p40.live,p40.frame⟩
    change u40.rip + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have run := r39.append (r40)
  simp only [observe,p.pc,p40.pc,List.cons_append,List.nil_append] at run
  refine ⟨u41,run,⟨⟨⟨p41,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,l.successor,l.savedNode⟩,?_⟩
  change (if Cc.a.eval (Flags.sub .q s.regs.rdx s.regs.r14 s.flags) then s.regs.r14 else s.regs.rdx) =
    BitVec.ofNat 64 (min a.x.request.stop (left a.x.arena node))
  rw [unsignedHi,it.limit,c.low]
  simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt high,Nat.mod_eq_of_lt (stopBound e),decide_eq_true_eq]
  split
  · rw [Nat.min_eq_left (by omega)]
  · rw [Nat.min_eq_right (by omega)]

end Quic.SegmentAdd.X86_64
