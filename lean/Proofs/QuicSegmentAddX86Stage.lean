import Proofs.QuicSegmentAddX86Pack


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


def stageLog (b : Buffers) : List Event :=
  [⟨b.entry + 132,5,[(.write,frameBase b + 24,8)]⟩,
   ⟨b.entry + 137,3,[]⟩,
   ⟨b.entry + 140,4,[]⟩,
   ⟨b.entry + 144,5,[(.write,frameBase b + 32,8)]⟩]

theorem stageScope (e : Loaded load a) :
    Scoped os.profile a.b (stageLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 132) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b + 24,8) from .inr (.inr (frameStore e 24 8 (by decide) (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 137) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 144) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b + 32,8) from .inr (.inr (frameStore e 32 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem stageGap (e : Loaded load a) {m : Bytes} {g : Gap} {ns : List Nat}
    (c : Cursor a.x m g.start g.link ns) (pend : Pending a.x ns g)
    (d : Chosen a s m g) :
    ∃ t, Runs a (stageLog a.b) s t ∧ Packed a t m g := by
  have it := d.link.iter
  have h := it.active
  have p := h.atPC
  let u42 := op4889542418 s
  have r41 := site41 e p
  have store : u42.mem = s.mem.writeSize .q (frameBase a.b+24) (BitVec.ofNat 64 g.stop) := by
    rw [←h.stack,←d.stop];rfl
  obtain ⟨f,b,m0,w⟩ := localWrite (d := 24) e (by decide) (by decide) p.frame h.bank it.arena store
  have first := (localPreserve (j := 16) (d := 24) e (by decide) (by decide) store).trans d.link.savedNode
  have p42 : At a u42 137 := by
    refine ⟨?_,p.live,f⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc];rfl
  let u43 := op4c29e2 u42
  have r42 := site42 e p42
  have p43 : At a u43 140 := by
    refine ⟨?_,p42.live,p42.frame⟩
    change u42.rip + 3 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  let u44 := op488d7a18 u43
  have r43 := site43 e p43
  have p44 : At a u44 144 := by
    refine ⟨?_,p43.live,p43.frame⟩
    change u43.rip + 4 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have sp : u44.regs.rsp = frameBase a.b := h.stack
  have rq : u44.regs.rdi = BitVec.ofNat 64 g.requested := by
    change s.regs.rdx - s.regs.r12 + 24 = _
    rw [d.stop,it.position,requestWord pend.nonempty]
  let v := op48897c2420 u44
  have r44 := site44 e p44
  have update : v.mem = u44.mem.writeSize .q (frameBase a.b+32) (BitVec.ofNat 64 g.requested) := by
    rw [←sp,←rq];rfl
  obtain ⟨fv,bank,same,saved⟩ := localWrite (d := 32) e (by decide) (by decide) p44.frame b m0 update
  have node := (localPreserve (j := 16) (d := 32) e (by decide) (by decide) update).trans first
  have stop := (localPreserve (j := 24) (d := 32) e (by decide) (by decide) update).trans w
  have pv : At a v 149 := by
    refine ⟨?_,p.live,fv⟩
    change u44.rip + 5 = _
    rw [p44.pc,BitVec.add_assoc];rfl
  have run := r41.append (r42.append (r43.append r44))
  simp only [observe,p.pc,p42.pc,p43.pc,p44.pc,List.cons_append,List.nil_append,Ea.addr,Ea.offset,Regs.get,
    Size.bytes,h.stack,sp,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  exact ⟨v,run,⟨⟨pv,h.stack,bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,it.link,same⟩,⟨node,stop⟩,
    makeStage (s := v) e c pend same (by rw [requestAddr];exact saved)⟩

end Quic.SegmentAdd.X86_64
