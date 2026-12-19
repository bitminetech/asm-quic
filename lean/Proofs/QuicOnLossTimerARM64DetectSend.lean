import Proofs.QuicOnLossTimerARM64ReturnEnd
import Proofs.QuicOnLossTimerDetectorGeometry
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

structure DetectStart (a : Invocation os) (q : Space) (s : State) : Prop where
  framed : Framed a s
  pc : s.pc = a.b.child .detect
  link : reg s 30 = a.b.resume os.profile 1
  sp : s.sp = a.b.fp os.profile
  running : s.status = .Running
  conn : reg s 0 = a.b.state
  arg : reg s 1 = a.b.work os.profile
  args : DetectArgs os.profile a.b q (original a) (bytes s.mem)

structure DetectSaved (a : Invocation os) (s : State) : Prop where
  bank : Saved a (bytes s.mem)
  state : reg s 24 = a.b.state
  conn : reg s 19 = a.b.connection
  vector : s.vregs = a.initial.vregs
  reserved : s.regs.read 18 = a.initial.regs.read 18 ∧ reg s 31 = reg a.initial 31
  x25 : reg s 25 = reg a.initial 25
  x26 : reg s 26 = reg a.initial 26
  x27 : reg s 27 = reg a.initial 27
  x28 : reg s 28 = reg a.initial 28


def detectSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 108, 4, []⟩,
   ⟨p.entry + 112, 4, [(.write, frameBase p + 96,16)]⟩,
   ⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 120, 4, []⟩,
   ⟨p.entry + 124, 4, []⟩]

theorem detectSendScope (e : Loaded load a) :
    Scoped os.profile a.b (detectSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 96,16) from .inr (frameStore e 96 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem detectSend (e : Loaded load a)
    (h : Scan a s 108 3 (some q)) :
    ∃ t, Runs a (detectSendLog a.b) s t ∧ DetectStart a q t ∧ DetectSaved a t := by
  have c := h.ready
  have g := e.geometry
  let x := BitVec.ofNat 64 a.b.conn
  have low := g.work
  have high := g.workNext
  have index := h.lead.chosen q rfl
  have offset : a.b.connection - a.b.state = x := by unfold Buffers.connection x;bv_omega
  have p := c.here
  let u28 := opcb180269 s
  have r27 := site27 e p
  have p28 : At a u28 112 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr : s.sp + 96 = a.b.work os.profile := by rw [c.sp,workAddr]
  have value : reg s 19 - reg s 24 = x := by
    rw [c.conn,c.state,offset]

  let u29 := opa9065be9 u28
  have r28 := site28 e p28 (aligned_sp e (s := u28) c.sp)
    (by change s.mem.canWrite (s.sp + 96) 8 = true;rw [addr];exact p.frame.write e _ _ (.inr low.write))
    (by change s.mem.canWrite (s.sp + 96 + 8) 8 = true;rw [addr];exact p.frame.write e _ _ (.inr high.write))
  let tmp := {s with mem := s.mem.write64 (a.b.work os.profile) x}
  have saved : tmp.mem = s.mem.write64 (a.b.work os.profile) x := rfl
  obtain ⟨f0,b0⟩ := store_at e p.frame (.inr low.write) saved
  have saved' : u29.mem = tmp.mem.write64 (a.b.work os.profile + 8) q.id := by
    change (s.mem.write64 (s.sp + 96) (reg s 19 - reg s 24)).write64
      (s.sp + 96 + 8) (reg s 22) = _
    rw [addr,value,index]
  obtain ⟨fr,b1⟩ := store_at e f0 (.inr high.write) saved'
  have p29 : At a u29 116 := by
    refine ⟨?_,p.live,fr⟩
    change u28.pc + 4 = _
    rw [p28.pc,BitVec.add_assoc];rfl
  let u30 := opaa1803e0 u29
  have r29 := site29 e p29
  have p30 : At a u30 120 := by
    refine ⟨?_,p29.live,p29.frame⟩
    change u29.pc + 4 = _
    rw [p29.pc,BitVec.add_assoc]
    rfl
  let u31 := op910183e1 u30
  have r30 := site30 e p30
  have p31 : At a u31 124 := by
    refine ⟨?_,p30.live,p30.frame⟩
    change u30.pc + 4 = _
    rw [p30.pc,BitVec.add_assoc]
    rfl
  let t := op97fffe99 u31
  have bank := (Saved.store c.bank e (localWork e) x).store e (localNext e) q.id
  have view := (c.view.stack g low.read x).stack g high.read q.id
  have apart : (a.b.work os.profile).toNat + 8 ≤ (a.b.work os.profile + 8).toNat := by
    rw [g.work_nat,g.next_nat];omega
  rw [b0] at b1
  have r31 := site31 e p31
  have run := r27.append (r28.append (r29.append (r30.append (r31))))
  have pp : u28.sp = frameBase a.b := c.sp
  simp only [observe,pp,List.cons_append,List.nil_append] at run
  change bytes t.mem = _ at b1
  rw [← b1] at bank view
  refine ⟨t,run,⟨fr,?_,?_,?_,p.live,c.state,?_,⟨view,?_,?_⟩⟩,
    ⟨bank,c.state,c.conn,c.vector,c.reserved,c.x25,c.x26,c.x27,c.x28⟩⟩
  · change u31.pc + (-1436) = _
    rw [p31.pc];exact target1 e
  · change u31.pc + 4 = a.b.resume os.profile 1
    rw [p31.pc,resume1,BitVec.add_assoc];rfl
  · rw [← frame_eq _ os];exact c.sp
  · exact addr
  · rw [b1,wordPreserved _ _ _ _ (.inr apart),wordWritten]
  · rw [b1,wordWritten]

end Quic.OnLossTimer.ARM64
