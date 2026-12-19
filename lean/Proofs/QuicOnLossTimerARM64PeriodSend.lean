import Proofs.QuicOnLossTimerARM64Call
import Proofs.QuicOnLossTimerARM64PeriodBack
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

variable {x : Address}

theorem workAddr (os : OS) (b : Buffers) :
    b.work os.profile = frameBase b + 96 := by
  rw [work_eq,← frame_eq _ os]
  cases os <;> rfl

theorem nextAddr (os : OS) (b : Buffers) :
    b.work os.profile + 8 = frameBase b + 104 := by
  rw [workAddr,BitVec.add_assoc];rfl

structure ToPeriod (a : Invocation os) (x : Address) (s t : State) : Prop where
  child : PeriodStart a x t
  anchor : Anchored a t
  keeps : Across s t

def periodSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 228, 4, []⟩,
   ⟨p.entry + 232, 4, []⟩,
   ⟨p.entry + 236, 4, [(.write, frameBase p + 96,8)]⟩,
   ⟨p.entry + 240, 4, []⟩,
   ⟨p.entry + 244, 4, []⟩,
   ⟨p.entry + 248, 4, []⟩]

theorem periodSendScope (e : Loaded load a) :
    Scoped os.profile a.b (periodSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 232) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 236) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 96,8) from .inr (frameStore e 96 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 240) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 244) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 248) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem periodSend (e : Loaded load a)
    (c : Ready a s 228) (value : reg s 20 = x) :
    ∃ t, Runs a (periodSendLog a.b) s t ∧ ToPeriod a x s t := by
  have lo := e.geometry.work
  have bank : Saved a (bytes s.mem) := c.bank
  have p := c.here
  let u58 := opaa1303e0 s
  have r57 := site57 e p
  have p58 : At a u58 232 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u59 := opaa1403e1 u58
  have r58 := site58 e p58
  have p59 : At a u59 236 := by
    refine ⟨?_,p58.live,p58.frame⟩
    change u58.pc + 4 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  have addr : s.sp + 96 = a.b.work os.profile := by rw [c.sp,workAddr]
  let u60 := opf90033e1 u59
  have r59 := site59 e p59 (aligned_sp e (s := u59) c.sp)
    (by change s.mem.canWrite (s.sp + 96) 8 = true;rw [addr];exact p.frame.write e _ _ (.inr lo.write))
  have writtenInput : u60.mem = s.mem.write64 (a.b.work os.profile) x := by
    change s.mem.write64 (s.sp + 96) (reg s 20) = _
    rw [addr,value]
  obtain ⟨fr,bytes0⟩ := store_at e p.frame (.inr lo.write) writtenInput
  have p60 : At a u60 240 := by
    refine ⟨?_,p.live,fr⟩
    change u59.pc + 4 = _
    rw [p59.pc,BitVec.add_assoc];rfl
  have bank0 := bank.store e (localWork e) x
  have view0 := c.view.stack e.geometry lo.read x
  let u61 := op910183e1 u60
  have r60 := site60 e p60
  have p61 : At a u61 244 := by
    refine ⟨?_,p60.live,p60.frame⟩
    change u60.pc + 4 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  let u62 := op9101a3e2 u61
  have r61 := site61 e p61
  have p62 : At a u62 248 := by
    refine ⟨?_,p61.live,p61.frame⟩
    change u61.pc + 4 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  let t := op97fffa2a u62
  have r62 := site62 e p62
  have index : t.mem.read64 (a.b.work os.profile) = x := by
    change u60.mem.read64 _ = _
    rw [read_word _ _ lo.fit,bytes0,wordWritten]
  have run := r57.append (r58.append (r59.append (r60.append (r61.append (r62)))))
  have pp : u59.sp = frameBase a.b := c.sp
  simp only [observe,pp,List.cons_append,List.nil_append] at run
  rw [←bytes0] at bank0 view0
  refine ⟨t,run,⟨⟨fr,?_,?_,?_,p.live,c.conn,?_,?_,index⟩,
    ⟨bank0,view0,c.state,c.conn,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩
  · change u62.pc + (-5976) = _
    rw [p62.pc];exact target5 e
  · change u62.pc + 4 = a.b.resume os.profile 5
    rw [p62.pc,resume5,BitVec.add_assoc];rfl
  · rw [←frame_eq _ os];exact c.sp
  · change s.sp + 96 = _
    exact addr
  · change s.sp + 104 = _
    rw [c.sp,nextAddr]

end Quic.OnLossTimer.ARM64
