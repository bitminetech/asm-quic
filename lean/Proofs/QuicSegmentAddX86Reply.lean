import Proofs.QuicSegmentAddX86Resumed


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


variable {m : Bytes} {g : Gap} {node : Nat}

structure Reply (a : Invocation os) (s : Cpu) (m : Bytes) (g : Gap) (node off : Nat) : Prop where
  iter : Iteration a s off (allocatedArena m g) g.start g.link
  locals : Locals a s g
  successor : s.regs.rax = BitVec.ofNat 64 node

def replyLog (b : Buffers) : List Event :=
  [⟨b.entry + 167,5,[(.read,frameBase b + 40,8)]⟩]

theorem replyScope (e : Loaded load a) :
    Scoped os.profile a.b (replyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 167) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b + 40,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 40 8 (by decide) (by decide)))))))) ?_
  exact Scoped.empty

theorem readReply (e : Loaded load a) (r : Resumed a s 167 m g)
    (w : wordAt (bytes s.mem) (a.b.output os.profile) = BitVec.ofNat 64 node) :
    ∃ t, Runs a (replyLog a.b) s t ∧ Reply a t m g node 172 := by
  have it := r.iter
  have h := it.active
  have slot := e.geometry.output
  have fit := subvalid e.geometry.scratch slot.1
  rw [outputAddr] at slot fit w
  have p := h.atPC
  let u50 := op488b442428 s
  have r49 := site49 e p
  have p50 : At a u50 172 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r49
  simp only [observe,p.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,h.stack,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  refine ⟨u50,run,⟨⟨p50,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,⟨r.locals.successor,r.locals.stop⟩,?_⟩
  change s.mem.readSize .q (s.regs.rsp + 40) = _
  rw [h.stack,read_word _ _ fit];exact w

def emptyTestLog (b : Buffers) : List Event :=
  [⟨b.entry + 172,3,[]⟩,
   ⟨b.entry + 175,2,[]⟩]

theorem emptyTestScope (e : Loaded load a) :
    Scoped os.profile a.b (emptyTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 172) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 175) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptyTest (e : Loaded load a) (c : Reply a s m g node 172)
    (lo : node < 2^64) :
    ∃ t, Runs a (emptyTestLog a.b) s t ∧
      Reply a t m g node (if node = 0 then 247 else 177) := by
  have ln := c
  have it := ln.iter
  have h := it.active
  have p := h.atPC
  let u51 := op4885c0 s
  have r50 := site50 e p
  have p51 : At a u51 175 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have q := site51 e p51
  have cond : Cc.e.eval u51.flags = decide (node = 0) := by
    unfold u51 op4885c0
    dsimp only
    rw [testZero,ln.successor]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo]
    try rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if node = 0 then 247 else 177)
  let z := {u51 with rip := dest}
  have jump : op7446 u51 = z := by
    unfold op7446 z dest
    rw [cond,p51.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 175#64 + 2 + 70 = a.b.entry + BitVec.ofNat 64 247 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 247 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r50.append q
  simp only [observe,p.pc,p51.pc,List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨⟨⟨rfl,p51.live,p51.frame⟩,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,⟨ln.locals.successor,ln.locals.stop⟩,ln.successor⟩⟩


end Quic.SegmentAdd.X86_64
