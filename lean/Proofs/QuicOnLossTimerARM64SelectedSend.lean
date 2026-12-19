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

def selectedSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 384, 4, []⟩,
   ⟨p.entry + 388, 4, [(.write, frameBase p + 112,8)]⟩,
   ⟨p.entry + 392, 4, []⟩,
   ⟨p.entry + 396, 4, []⟩,
   ⟨p.entry + 400, 4, []⟩]

theorem selectedSendScope (e : Loaded load a) :
    Scoped os.profile a.b (selectedSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 384) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 388) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 112,8) from .inr (frameStore e 112 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 392) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 396) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 400) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem selectedSend (e : Loaded load a)
    (c : Ready a s 384) (value : reg s 22 = x)
    (valid : Space.Registered.validIndex x) :
    ∃ t, Runs a (selectedSendLog a.b) s t ∧ Depart a .selected x s t := by
  have lo := e.geometry.pnInput
  have bank : Saved a (bytes s.mem) := c.bank
  have p := c.here
  let u97 := opaa1603e1 s
  have r96 := site96 e p
  have p97 : At a u97 388 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr : s.sp + 112 = a.b.pnInput os.profile := by rw [c.sp,pnInputAddr]
  let u98 := opf9003be1 u97
  have r97 := site97 e p97 (aligned_sp e (s := u97) c.sp)
    (by change s.mem.canWrite (s.sp + 112) 8 = true;rw [addr];exact p.frame.write e _ _ (.inr lo.write))
  have writtenInput : u98.mem = s.mem.write64 (a.b.pnInput os.profile) x := by
    change s.mem.write64 (s.sp + 112) (reg s 22) = _
    rw [addr,value]
  obtain ⟨fr,bytes0⟩ := store_at e p.frame (.inr lo.write) writtenInput
  have p98 : At a u98 392 := by
    refine ⟨?_,p.live,fr⟩
    change u97.pc + 4 = _
    rw [p97.pc,BitVec.add_assoc];rfl
  have bank0 := bank.store e (localInput e) x
  have view0 := c.view.stack e.geometry lo.read x
  let u99 := op9101c3e0 u98
  have r98 := site98 e p98
  have p99 : At a u99 396 := by
    refine ⟨?_,p98.live,p98.frame⟩
    change u98.pc + 4 = _
    rw [p98.pc,BitVec.add_assoc]
    rfl
  let u100 := op9101e3e1 u99
  have r99 := site99 e p99
  have p100 : At a u100 400 := by
    refine ⟨?_,p99.live,p99.frame⟩
    change u99.pc + 4 = _
    rw [p99.pc,BitVec.add_assoc]
    rfl
  let t := op97fff9a0 u100
  have r100 := site100 e p100
  have index : t.mem.read64 (a.b.pnInput os.profile) = x := by
    change u98.mem.read64 _ = _
    rw [read_word _ _ lo.fit,bytes0,wordWritten]
  have run := r96.append (r97.append (r98.append (r99.append (r100))))
  have pp : u97.sp = frameBase a.b := c.sp
  simp only [observe,pp,List.cons_append,List.nil_append] at run
  rw [←bytes0] at bank0 view0
  refine ⟨t,run,⟨⟨fr,valid,?_,?_,?_,p.live,?_,?_,index⟩,
    ⟨bank0,view0,c.state,c.conn,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩
  · change u100.pc + (-6528) = _
    rw [p100.pc];exact target7 e
  · change u100.pc + 4 = a.b.resume os.profile 7
    rw [p100.pc,resume7,BitVec.add_assoc];rfl
  · rw [←frame_eq _ os];exact c.sp
  · change s.sp + 112 = _
    exact addr
  · change s.sp + 120 = _
    rw [c.sp,pnOutputAddr]

end Quic.OnLossTimer.ARM64
