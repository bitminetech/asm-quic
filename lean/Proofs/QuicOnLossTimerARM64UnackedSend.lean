import Proofs.QuicOnLossTimerARM64UnackedBack
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def unackedSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 436, 4, []⟩,
   ⟨p.entry + 440, 4, [(.write, frameBase p + 96,16)]⟩,
   ⟨p.entry + 444, 4, []⟩,
   ⟨p.entry + 448, 4, []⟩,
   ⟨p.entry + 452, 4, []⟩,
   ⟨p.entry + 456, 4, []⟩]

theorem unackedSendScope (e : Loaded load a) :
    Scoped os.profile a.b (unackedSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 436) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 440) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 96,16) from .inr (frameStore e 96 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 444) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 448) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 452) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 456) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem unackedSend (e : Loaded load a)
    (h : Pending a q 436 (posted a.b (original a) q) s) :
    ∃ t, Runs a (unackedSendLog a.b) s t ∧ UnackedStart a q t ∧ UnackedSaved a q t := by
  have c := h.current
  have g := e.geometry
  let x := BitVec.ofNat 64 a.b.conn
  have low := g.work
  have high := g.workNext
  have index := h.index
  have offset : a.b.connection - a.b.state = x := by unfold Buffers.connection x;bv_omega
  have p := c.here
  let u110 := opcb180269 s
  have r109 := site109 e p
  have p110 : At a u110 440 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr : s.sp + 96 = a.b.work os.profile := by rw [c.sp,workAddr]
  have value : reg s 19 - reg s 24 = x := by
    rw [c.conn,c.state,offset]

  let u111 := opa9065be9 u110
  have r110 := site110 e p110 (aligned_sp e (s := u110) c.sp)
    (by change s.mem.canWrite (s.sp + 96) 8 = true;rw [addr];exact p.frame.write e _ _ (.inr low.write))
    (by change s.mem.canWrite (s.sp + 96 + 8) 8 = true;rw [addr];exact p.frame.write e _ _ (.inr high.write))
  let tmp := {s with mem := s.mem.write64 (a.b.work os.profile) x}
  have saved : tmp.mem = s.mem.write64 (a.b.work os.profile) x := rfl
  obtain ⟨f0,b0⟩ := store_at e p.frame (.inr low.write) saved
  have saved' : u111.mem = tmp.mem.write64 (a.b.work os.profile + 8) q.id := by
    change (s.mem.write64 (s.sp + 96) (reg s 19 - reg s 24)).write64
      (s.sp + 96 + 8) (reg s 22) = _
    rw [addr,value,index]
  obtain ⟨fr,b1⟩ := store_at e f0 (.inr high.write) saved'
  have p111 : At a u111 444 := by
    refine ⟨?_,p.live,fr⟩
    change u110.pc + 4 = _
    rw [p110.pc,BitVec.add_assoc];rfl
  let u112 := opaa1803e0 u111
  have r111 := site111 e p111
  have p112 : At a u112 448 := by
    refine ⟨?_,p111.live,p111.frame⟩
    change u111.pc + 4 = _
    rw [p111.pc,BitVec.add_assoc]
    rfl
  let u113 := op910183e1 u112
  have r112 := site112 e p112
  have p113 : At a u113 452 := by
    refine ⟨?_,p112.live,p112.frame⟩
    change u112.pc + 4 = _
    rw [p112.pc,BitVec.add_assoc]
    rfl
  let u114 := op9101c3e2 u113
  have r113 := site113 e p113
  have p114 : At a u114 456 := by
    refine ⟨?_,p113.live,p113.frame⟩
    change u113.pc + 4 = _
    rw [p113.pc,BitVec.add_assoc]
    rfl
  let t := op94000012 u114
  have bank := (Saved.store c.bank e (localWork e) x).store e (localNext e) q.id
  have view := (c.view.stack g low.read x).stack g high.read q.id
  have apart : (a.b.work os.profile).toNat + 8 ≤ (a.b.work os.profile + 8).toNat := by
    rw [g.work_nat,g.next_nat];omega
  rw [b0] at b1
  have r114 := site114 e p114
  have run := r109.append (r110.append (r111.append (r112.append (r113.append (r114)))))
  have pp : u110.sp = frameBase a.b := c.sp
  simp only [observe,pp,List.cons_append,List.nil_append] at run
  change bytes t.mem = _ at b1
  rw [← b1] at bank view
  refine ⟨t,run,⟨fr,?_,?_,?_,p.live,c.state,?_,?_,?_,?_,view⟩,
    ⟨bank,c.state,c.conn,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,h.index,h.saved⟩⟩
  · change u114.pc + (72) = _
    rw [p114.pc];exact target8 e
  · change u114.pc + 4 = a.b.resume os.profile 8
    rw [p114.pc,resume8,BitVec.add_assoc];rfl
  · rw [← frame_eq _ os];exact c.sp
  · exact addr
  · change s.sp + 112 = a.b.pnInput os.profile
    rw [c.sp,pnInputAddr]
  · rw [b1,wordPreserved _ _ _ _ (.inr apart),wordWritten]
  · rw [b1,wordWritten]

end Quic.OnLossTimer.ARM64
