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

def probeSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 168, 4, []⟩,
   ⟨p.entry + 172, 4, [(.write, frameBase p + 112,8)]⟩,
   ⟨p.entry + 176, 4, []⟩,
   ⟨p.entry + 180, 4, []⟩,
   ⟨p.entry + 184, 4, []⟩]

theorem probeSendScope (e : Loaded load a) :
    Scoped os.profile a.b (probeSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 112,8) from .inr (frameStore e 112 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeSend (e : Loaded load a)
    (c : Ready a s 168) (value : reg s 20 = x)
    (valid : Space.Registered.validIndex x) :
    ∃ t, Runs a (probeSendLog a.b) s t ∧ Depart a .probe x s t := by
  have lo := e.geometry.pnInput
  have bank : Saved a (bytes s.mem) := c.bank
  have p := c.here
  let u43 := opaa1403e1 s
  have r42 := site42 e p
  have p43 : At a u43 172 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr : s.sp + 112 = a.b.pnInput os.profile := by rw [c.sp,pnInputAddr]
  let u44 := opf9003be1 u43
  have r43 := site43 e p43 (aligned_sp e (s := u43) c.sp)
    (by change s.mem.canWrite (s.sp + 112) 8 = true;rw [addr];exact p.frame.write e _ _ (.inr lo.write))
  have writtenInput : u44.mem = s.mem.write64 (a.b.pnInput os.profile) x := by
    change s.mem.write64 (s.sp + 112) (reg s 20) = _
    rw [addr,value]
  obtain ⟨fr,bytes0⟩ := store_at e p.frame (.inr lo.write) writtenInput
  have p44 : At a u44 176 := by
    refine ⟨?_,p.live,fr⟩
    change u43.pc + 4 = _
    rw [p43.pc,BitVec.add_assoc];rfl
  have bank0 := bank.store e (localInput e) x
  have view0 := c.view.stack e.geometry lo.read x
  let u45 := op9101c3e0 u44
  have r44 := site44 e p44
  have p45 : At a u45 180 := by
    refine ⟨?_,p44.live,p44.frame⟩
    change u44.pc + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  let u46 := op9101e3e1 u45
  have r45 := site45 e p45
  have p46 : At a u46 184 := by
    refine ⟨?_,p45.live,p45.frame⟩
    change u45.pc + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let t := op97fff9d6 u46
  have r46 := site46 e p46
  have index : t.mem.read64 (a.b.pnInput os.profile) = x := by
    change u44.mem.read64 _ = _
    rw [read_word _ _ lo.fit,bytes0,wordWritten]
  have run := r42.append (r43.append (r44.append (r45.append (r46))))
  have pp : u43.sp = frameBase a.b := c.sp
  simp only [observe,pp,List.cons_append,List.nil_append] at run
  rw [←bytes0] at bank0 view0
  refine ⟨t,run,⟨⟨fr,valid,?_,?_,?_,p.live,?_,?_,index⟩,
    ⟨bank0,view0,c.state,c.conn,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩
  · change u46.pc + (-6312) = _
    rw [p46.pc];exact target4 e
  · change u46.pc + 4 = a.b.resume os.profile 4
    rw [p46.pc,resume4,BitVec.add_assoc];rfl
  · rw [←frame_eq _ os];exact c.sp
  · change s.sp + 112 = _
    exact addr
  · change s.sp + 120 = _
    rw [c.sp,pnOutputAddr]

end Quic.OnLossTimer.ARM64
