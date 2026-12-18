import Proofs.QuicSegmentAddARM64Pack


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


def stageLog (b : Buffers) : List Event :=
  [⟨b.entry + 148,4,[]⟩,
   ⟨b.entry + 152,4,[]⟩,
   ⟨b.entry + 156,4,[(.write,frameBase b + 96,8)]⟩]

theorem stageScope (e : Loaded load a) :
    Scoped os.profile a.b (stageLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b + 96,8) from .inr (.inr (frameStore e 96 8 (by decide) (by decide)))))) ?_
  exact Scoped.empty

theorem stageGap (e : Loaded load a) {m : Bytes} {g : Gap} {ns : List Nat}
    (c : Cursor a.x m g.start g.link ns) (pend : Pending a.x ns g)
    (d : Chosen a s m g) :
    ∃ t, Runs a (stageLog a.b) s t ∧ Packed a t m g := by
  have it := d.link.iter
  have h := it.active
  have p := h.atPC
  let u38 := opcb150340 s
  have r37 := site37 e p
  have p38 : At a u38 152 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u39 := op91006000 u38
  have r38 := site38 e p38
  have p39 : At a u39 156 := by
    refine ⟨?_,p38.live,p38.frame⟩
    change u38.pc + 4 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  have sp : u39.sp = frameBase a.b := h.stack
  have rq : reg u39 0 = BitVec.ofNat 64 g.requested := by
    change reg s 26 - reg s 21 + 24 = _
    rw [d.stop,it.position,requestWord pend.nonempty]
  have r39 := site39 e p39 (aligned_sp e sp)
    (p39.frame.write e _ _ (.inr (.inr (by rw [sp,←requestAddr (os := os) a.b];exact e.geometry.request.1))))
  let v := opf90033e0 u39
  obtain ⟨f,eq⟩ := store_at e p39.frame (t := v) (w := BitVec.ofNat 64 g.requested)
    (.inr (.inr e.geometry.request.1)) (by
      change u39.mem.write64 (u39.sp+96) (reg u39 0) = _
      rw [rq,sp,requestAddr])
  obtain ⟨bank,same,saved⟩ := requestEffects e (s := u39) (t := v) h.bank it.arena eq
  have pv : At a v 160 := by
    refine ⟨?_,p.live,f⟩
    change u39.pc + 4 = _
    rw [p39.pc,BitVec.add_assoc];rfl
  have run := r37.append (r38.append r39)
  simp only [observe,sp,List.cons_append,List.nil_append] at run
  exact ⟨v,run,⟨⟨pv,h.stack,bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,it.link,same⟩,⟨d.link.successor,d.stop⟩,
    makeStage (s := v) e c pend same saved⟩

end Quic.SegmentAdd.ARM64
