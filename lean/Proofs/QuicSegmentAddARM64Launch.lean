import Proofs.QuicSegmentAddARM64Call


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


def launchLog (b : Buffers) : List Event :=
  [⟨b.entry + 160,4,[]⟩,
   ⟨b.entry + 164,4,[]⟩,
   ⟨b.entry + 168,4,[]⟩,
   ⟨b.entry + 172,4,[]⟩]

theorem launchScope (e : Loaded load a) :
    Scoped os.profile a.b (launchLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  refine Scoped.cons (g.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem launch (e : Loaded load a) {m : Bytes} {g : Gap} (d : Packed a s m g) :
    ∃ t, Runs a (launchLog a.b) s t ∧ InCall a t m g := by
  have it := d.iter
  have h := it.active
  have p := h.atPC
  let u41 := opaa1b03e0 s
  have r40 := site40 e p
  have p41 : At a u41 164 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u42 := op910183e1 u41
  have r41 := site41 e p41
  have p42 : At a u42 168 := by
    refine ⟨?_,p41.live,p41.frame⟩
    change u41.pc + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  let u43 := op9101a3e2 u42
  have r42 := site42 e p42
  have p43 : At a u43 172 := by
    refine ⟨?_,p42.live,p42.frame⟩
    change u42.pc + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  let t := op97ffcf2d u43
  have run := r40.append (r41.append (r42.append (site43 e p43)))
  have rq : reg t 1 = a.b.request os.profile := by
    change s.sp + 96 = _
    rw [h.stack,requestAddr]
  have out : reg t 2 = a.b.output os.profile := by
    change s.sp + 104 = _
    rw [h.stack,outputAddr]
  refine ⟨t,run,⟨p.frame,h.stack,p.live,?_,?_,it.state,rq,out⟩,d.stage,h.bank,
    ⟨d.locals.successor,d.locals.stop⟩,h.out,it.state,it.limit,it.position,it.source,it.link,
    h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  · change u43.pc + (-49996) = _
    rw [p43.pc];exact alloc_target e
  · change u43.pc + 4 = _
    rw [p43.pc,BitVec.add_assoc];rfl

end Quic.SegmentAdd.ARM64
