import Proofs.QuicOnLossTimerX86TimerPublic
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def lossSendTimerLog (p : Buffers) : List Event :=
  [⟨p.entry + 139, 3, []⟩,
   ⟨p.entry + 142, 7, []⟩,
   ⟨p.entry + 149, 5, [(.write, frameBase p - 8,8)]⟩]

theorem lossSendTimerScope (e : Loaded load a) :
    Scoped os.profile a.b (lossSendTimerLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 139) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 142) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 149) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b - 8,8) from .inr (callWord e).write))) ?_
  exact Scoped.empty

theorem lossSendTimer (e : Loaded load a) {m : Bytes} (canonicalEntry : canonical (a.b.child .timer) = true)
    (c : Updated a s 139 m) :
    ∃ t, Runs a (lossSendTimerLog a.b) s t ∧ TimerStart a .loss t ∧ TimerSaved a t ∧
      View a.b (bytes t.mem) m := by
  have p := c.here
  let u40 := op4889df s
  have r39 := site39 e p
  have p40 : At a u40 142 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u41 := op498db7d0000000 u40
  have r40 := site40 e p40
  have p41 : At a u41 149 := by
    refine ⟨?_,p40.live,p40.frame⟩
    change u40.rip + 7 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  let t := ope8a6fdffff u41
  have target : u41.rip+5+(-602) = a.b.child .timer := by
    rw [p41.pc];exact target3 e
  have r41 := site41 e p41 (by rw [target];exact canonicalEntry)
  have link : u41.rip+5 = a.b.resume os.profile 3 := by
    rw [p41.pc,resume3,BitVec.add_assoc];rfl
  have cell := callWord e
  have stk : u41.regs.rsp = frameBase a.b := c.sp
  have ptr : t.regs.rsp = frameBase a.b-8 := by change u41.regs.rsp-8 = _;rw [stk]
  have outMem : t.mem = u41.mem.writeSize .q (frameBase a.b-8) (a.b.resume os.profile 3) := by
    change u41.mem.writeSize .q (u41.regs.rsp-8) (u41.rip+5) = _
    rw [stk,link]
  obtain ⟨fr1,b2⟩ := store_at e p41.frame (.inr cell.write) outMem
  change bytes t.mem = written (bytes s.mem) _ _ at b2
  have bank1 := Saved.store c.bank e (callLocal e) (a.b.resume os.profile 3)
  have view1 := c.view.stack e.geometry cell.read (a.b.resume os.profile 3)
  rw [←b2] at bank1 view1
  have run := r39.append (r40.append (r41))
  simp only [observe,p.pc,p40.pc,p41.pc,stk,List.cons_append,List.nil_append] at run
  refine ⟨t,run,⟨fr1,target,?_,?_,p.live,?_,c.conn,?_⟩,⟨bank1,c.ambient⟩,view1⟩
  · rw [ptr,read_word _ _ cell.fit,b2,wordWritten];rfl
  · rw [ptr,Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl];rfl
  · exact (congrArg Prod.fst c.ambient).trans e.direction
  · exact congrArg (fun w : Address => w + 208) c.state

def probeSendTimerLog (p : Buffers) : List Event :=
  [⟨p.entry + 497, 3, []⟩,
   ⟨p.entry + 500, 7, []⟩,
   ⟨p.entry + 507, 5, [(.write, frameBase p - 8,8)]⟩]

theorem probeSendTimerScope (e : Loaded load a) :
    Scoped os.profile a.b (probeSendTimerLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 497) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 500) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 507) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b - 8,8) from .inr (callWord e).write))) ?_
  exact Scoped.empty

theorem probeSendTimer (e : Loaded load a) {m : Bytes} (canonicalEntry : canonical (a.b.child .timer) = true)
    (c : Updated a s 497 m) :
    ∃ t, Runs a (probeSendTimerLog a.b) s t ∧ TimerStart a .probe t ∧ TimerSaved a t ∧
      View a.b (bytes t.mem) m := by
  have p := c.here
  let u124 := op4889df s
  have r123 := site123 e p
  have p124 : At a u124 500 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u125 := op498db7d0000000 u124
  have r124 := site124 e p124
  have p125 : At a u125 507 := by
    refine ⟨?_,p124.live,p124.frame⟩
    change u124.rip + 7 = _
    rw [p124.pc,BitVec.add_assoc]
    rfl
  let t := ope840fcffff u125
  have target : u125.rip+5+(-960) = a.b.child .timer := by
    rw [p125.pc];exact target9 e
  have r125 := site125 e p125 (by rw [target];exact canonicalEntry)
  have link : u125.rip+5 = a.b.resume os.profile 9 := by
    rw [p125.pc,resume9,BitVec.add_assoc];rfl
  have cell := callWord e
  have stk : u125.regs.rsp = frameBase a.b := c.sp
  have ptr : t.regs.rsp = frameBase a.b-8 := by change u125.regs.rsp-8 = _;rw [stk]
  have outMem : t.mem = u125.mem.writeSize .q (frameBase a.b-8) (a.b.resume os.profile 9) := by
    change u125.mem.writeSize .q (u125.regs.rsp-8) (u125.rip+5) = _
    rw [stk,link]
  obtain ⟨fr1,b2⟩ := store_at e p125.frame (.inr cell.write) outMem
  change bytes t.mem = written (bytes s.mem) _ _ at b2
  have bank1 := Saved.store c.bank e (callLocal e) (a.b.resume os.profile 9)
  have view1 := c.view.stack e.geometry cell.read (a.b.resume os.profile 9)
  rw [←b2] at bank1 view1
  have run := r123.append (r124.append (r125))
  simp only [observe,p.pc,p124.pc,p125.pc,stk,List.cons_append,List.nil_append] at run
  refine ⟨t,run,⟨fr1,target,?_,?_,p.live,?_,c.conn,?_⟩,⟨bank1,c.ambient⟩,view1⟩
  · rw [ptr,read_word _ _ cell.fit,b2,wordWritten];rfl
  · rw [ptr,Buffers.childSP,frame_eq _ os,show os.profile.stack = 8 by cases os <;> rfl];rfl
  · exact (congrArg Prod.fst c.ambient).trans e.direction
  · exact congrArg (fun w : Address => w + 208) c.state


end Quic.OnLossTimer.X86_64
