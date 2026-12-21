import Proofs.QuicOnAckX86SamplePath
import Proofs.QuicOnAckX86DetectionSites

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def detectGateLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+651,9,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+660,6,[]⟩]

theorem detectGateScope (e : Loaded l a) : Scoped os.profile a.b (detectGateLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 651)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8)) (.inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) (g.frameWord (off := 16) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 660)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem detectGate (e : Loaded l a) (h : Sweep a q k m u z s 651) :
    ∃ t, Path engine os.profile a.b (detectGateLog os.profile a.b) s t ∧
      Sweep a q k m u z t (if z.flags &&& 1 = 0 then 912 else 666) := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+651 := act.pc
  have r0 := at_inst651 (s := u0) e act.frame act.live p0
  let u1 := inst651 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,9,[(.read,u0.regs.rsp+16,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+660 := by
    change u0.rip+9 = _
    rw [p0,BitVec.add_assoc];rfl
  have test : Cc.e.eval u1.flags = decide (z.flags &&& 1 = 0) := by
    change Cc.e.eval (Flags.logic .q (s.mem.readSize .q (s.regs.rsp+16) &&& 1)
      s.undefBit.1 s.flags) = _
    rw [flagRead e h,testBit]
  have r1 := at_inst660 (s := u1) e act.frame act.live p1
  simp only [inst660,test,decide_eq_true_eq] at r1
  by_cases take : z.flags &&& 1 = 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+912) = true :=
      (e.executable _ (e.geometry.site (d := 912) (by rw [size os];decide))).2
    have tgt : u1.rip+6+246 = a.b.entry+912 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+912}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+6 = a.b.entry+666 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+666}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩

end Quic.OnAck.X86_64
