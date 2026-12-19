import Proofs.QuicOnLossTimerARM64Call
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

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {k : Lookup} {x : Address}

def keysSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 332, 4, []⟩,
   ⟨p.entry + 336, 4, [(.write, frameBase p + 112,8)]⟩,
   ⟨p.entry + 340, 4, []⟩,
   ⟨p.entry + 344, 4, []⟩,
   ⟨p.entry + 348, 4, []⟩]

theorem keysSendScope (e : Loaded load a) :
    Scoped os.profile a.b (keysSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 332) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 112,8) from .inr (frameStore e 112 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 340) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 344) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 348) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem keysSend (e : Loaded load a)
    (c : Ready a s 332) (value : 1 = x)
    (valid : Space.Registered.validIndex x) :
    ∃ t, Runs a (keysSendLog a.b) s t ∧ Depart a .keys x s t := by
  have lo := e.geometry.pnInput
  have bank : Saved a (bytes s.mem) := c.bank
  have p := c.here
  let u84 := opd2800021 s
  have r83 := site83 e p
  have p84 : At a u84 336 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr : s.sp + 112 = a.b.pnInput os.profile := by rw [c.sp,pnInputAddr]
  let u85 := opf9003be1 u84
  have r84 := site84 e p84 (aligned_sp e (s := u84) c.sp)
    (by change s.mem.canWrite (s.sp + 112) 8 = true;rw [addr];exact p.frame.write e _ _ (.inr lo.write))
  have writtenInput : u85.mem = s.mem.write64 (a.b.pnInput os.profile) x := by
    change s.mem.write64 (s.sp + 112) (1) = _
    rw [addr,value]
  obtain ⟨fr,bytes0⟩ := store_at e p.frame (.inr lo.write) writtenInput
  have p85 : At a u85 340 := by
    refine ⟨?_,p.live,fr⟩
    change u84.pc + 4 = _
    rw [p84.pc,BitVec.add_assoc];rfl
  have bank0 := bank.store e (localInput e) x
  have view0 := c.view.stack e.geometry lo.read x
  let u86 := op9101c3e0 u85
  have r85 := site85 e p85
  have p86 : At a u86 344 := by
    refine ⟨?_,p85.live,p85.frame⟩
    change u85.pc + 4 = _
    rw [p85.pc,BitVec.add_assoc]
    rfl
  let u87 := op9101e3e1 u86
  have r86 := site86 e p86
  have p87 : At a u87 348 := by
    refine ⟨?_,p86.live,p86.frame⟩
    change u86.pc + 4 = _
    rw [p86.pc,BitVec.add_assoc]
    rfl
  let t := op97fff9ad u87
  have r87 := site87 e p87
  have index : t.mem.read64 (a.b.pnInput os.profile) = x := by
    change u85.mem.read64 _ = _
    rw [read_word _ _ lo.fit,bytes0,wordWritten]
  have run := r83.append (r84.append (r85.append (r86.append (r87))))
  have pp : u84.sp = frameBase a.b := c.sp
  simp only [observe,pp,List.cons_append,List.nil_append] at run
  rw [←bytes0] at bank0 view0
  refine ⟨t,run,⟨⟨fr,valid,?_,?_,?_,p.live,?_,?_,index⟩,
    ⟨bank0,view0,c.state,c.conn,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩
  · change u87.pc + (-6476) = _
    rw [p87.pc];exact target6 e
  · change u87.pc + 4 = a.b.resume os.profile 6
    rw [p87.pc,resume6,BitVec.add_assoc];rfl
  · rw [←frame_eq _ os];exact c.sp
  · change s.sp + 112 = _
    exact addr
  · change s.sp + 120 = _
    rw [c.sp,pnOutputAddr]

end Quic.OnLossTimer.ARM64
