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

def lossSendLog (p : Buffers) : List Event :=
  [⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 44, 4, [(.write, frameBase p + 112,8)]⟩,
   ⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, []⟩]

theorem lossSendScope (e : Loaded load a) :
    Scoped os.profile a.b (lossSendLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 40) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 44) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write, frameBase a.b + 112,8) from .inr (frameStore e 112 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 48) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 52) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 56) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossSend (e : Loaded load a)
    (c : Ready a s 40) (value : reg s 20 = x)
    (valid : Space.Registered.validIndex x) :
    ∃ t, Runs a (lossSendLog a.b) s t ∧ Depart a .loss x s t := by
  have lo := e.geometry.pnInput
  have bank : Saved a (bytes s.mem) := c.bank
  have p := c.here
  let u11 := opaa1403e1 s
  have r10 := site10 e p
  have p11 : At a u11 44 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr : s.sp + 112 = a.b.pnInput os.profile := by rw [c.sp,pnInputAddr]
  let u12 := opf9003be1 u11
  have r11 := site11 e p11 (aligned_sp e (s := u11) c.sp)
    (by change s.mem.canWrite (s.sp + 112) 8 = true;rw [addr];exact p.frame.write e _ _ (.inr lo.write))
  have writtenInput : u12.mem = s.mem.write64 (a.b.pnInput os.profile) x := by
    change s.mem.write64 (s.sp + 112) (reg s 20) = _
    rw [addr,value]
  obtain ⟨fr,bytes0⟩ := store_at e p.frame (.inr lo.write) writtenInput
  have p12 : At a u12 48 := by
    refine ⟨?_,p.live,fr⟩
    change u11.pc + 4 = _
    rw [p11.pc,BitVec.add_assoc];rfl
  have bank0 := bank.store e (localInput e) x
  have view0 := c.view.stack e.geometry lo.read x
  let u13 := op9101c3e0 u12
  have r12 := site12 e p12
  have p13 : At a u13 52 := by
    refine ⟨?_,p12.live,p12.frame⟩
    change u12.pc + 4 = _
    rw [p12.pc,BitVec.add_assoc]
    rfl
  let u14 := op9101e3e1 u13
  have r13 := site13 e p13
  have p14 : At a u14 56 := by
    refine ⟨?_,p13.live,p13.frame⟩
    change u13.pc + 4 = _
    rw [p13.pc,BitVec.add_assoc]
    rfl
  let t := op97fff9f6 u14
  have r14 := site14 e p14
  have index : t.mem.read64 (a.b.pnInput os.profile) = x := by
    change u12.mem.read64 _ = _
    rw [read_word _ _ lo.fit,bytes0,wordWritten]
  have run := r10.append (r11.append (r12.append (r13.append (r14))))
  have pp : u11.sp = frameBase a.b := c.sp
  simp only [observe,pp,List.cons_append,List.nil_append] at run
  rw [←bytes0] at bank0 view0
  refine ⟨t,run,⟨⟨fr,valid,?_,?_,?_,p.live,?_,?_,index⟩,
    ⟨bank0,view0,c.state,c.conn,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,⟨rfl,rfl,rfl,rfl⟩⟩⟩
  · change u14.pc + (-6184) = _
    rw [p14.pc];exact target0 e
  · change u14.pc + 4 = a.b.resume os.profile 0
    rw [p14.pc,resume0,BitVec.add_assoc];rfl
  · rw [←frame_eq _ os];exact c.sp
  · change s.sp + 112 = _
    exact addr
  · change s.sp + 120 = _
    rw [c.sp,pnOutputAddr]

end Quic.OnLossTimer.ARM64
