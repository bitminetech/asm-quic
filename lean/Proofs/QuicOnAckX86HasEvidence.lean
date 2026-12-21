import Proofs.QuicOnAckX86Scans
import Proofs.QuicOnAckX86SampleSites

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
open Quic.StreamFree.Registered (subvalid subinside)

variable {s : Cpu}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def anyEvidenceLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+559,6,[(.read,cell p b 16,8)]⟩,
   ⟨b.entry+565,6,[]⟩]

theorem anyEvidenceScope (e : Loaded l a) : Scoped os.profile a.b (anyEvidenceLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 559)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 16,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 16) (by cases os <;> decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 565)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty


theorem anyEvidence (e : Loaded l a) (h : Sweep a q k m u z s 559) :
    ∃ t, Path engine os.profile a.b (anyEvidenceLog os.profile a.b) s t ∧
      Sweep a q k m u z t (if z.flags = 0 then 927 else 571) := by
  have act := h.active
  have p0 : s.rip = a.b.entry+559 := act.pc
  have r0 := at_inst559 e act.frame act.live p0
  let u1 := inst559 s
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨s.rip,6,[(.read,s.regs.rsp+16,8)]⟩] s u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+565 := by
    change s.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have tst : Cc.e.eval u1.flags = decide (z.flags = 0) := by
    change Cc.e.eval (Flags.sub .q (s.mem.readSize .q (s.regs.rsp+16)) 0 s.flags) = _
    rw [flagRead e h,sameValue]
  have r1 := at_inst565 (s := u1) e act.frame act.live p1
  simp only [inst565,tst,decide_eq_true_eq] at r1
  by_cases take : z.flags = 0
  · rw [if_pos take] at r1 ⊢
    have canon : canonical (a.b.entry+927) = true :=
      (e.executable _ (e.geometry.site (d := 927) (by rw [size os];decide))).2
    have tgt : u1.rip+6+356 = a.b.entry+927 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
    let t := {u1 with rip := a.b.entry+927}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.rip+6 = a.b.entry+571 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with rip := a.b.entry+571}
    change Path engine os.profile a.b [⟨u1.rip,6,[]⟩] u1 t at r1
    rw [p1] at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩

end Quic.OnAck.X86_64
