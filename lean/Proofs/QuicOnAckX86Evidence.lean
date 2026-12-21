import Proofs.QuicOnAckX86Advance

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

open Quic.StreamFree.Registered (subinside)
def evidenceLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+149,6,[(.read,cell p b 16,8),(.write,cell p b 16,8)]⟩,⟨b.entry+155,2,[]⟩]

theorem evidenceScope (e : Loaded l a) : Scoped os.profile a.b (evidenceLog os.profile a.b) := by
  have g := e.geometry
  have hit := g.frameWord (off := 16) (w := 8) (by cases os <;> decide) (by decide)
  refine Scoped.cons (g.observed (d := 149) (by rw [size os];decide) (by decide)
    (pairAccess (x := (.read,cell os.profile a.b 16,8)) (y := (.write,cell os.profile a.b 16,8))
      (.inr (.inr (.inr (subinside (Geometry.scratchStack os.profile a.b) hit)))) (.inr hit))) ?_
  exact Scoped.cons (g.observed (d := 155) (by rw [size os];decide) (by decide) noAccess) .empty

theorem markEvidence (e : Loaded l a) (h : Comparing a q k m s 149) :
    ∃ t, Path engine os.profile a.b (evidenceLog os.profile a.b) s t ∧
      Staged a q k m m 8 t 162 := by
  have act := h.active
  let u0 := s
  have g := e.geometry
  have p0 : u0.rip = a.b.entry+149 := act.pc
  have r0 := at_inst149 e act.frame act.live p0
  let u1 := inst149 s
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,6,[(.read,s.regs.rsp+16,8),(.write,s.regs.rsp+16,8)]⟩] s u1 at r0
  rw [p0,act.sp] at r0
  have hit := g.frameWord (off := 16) (w := 8) (by cases os <;> decide) (by decide)
  have prev : s.mem.readSize .q (s.regs.rsp+16) = 0 := by
    erw [act.sp,read_word _ _ (subvalid g.scratch hit)]
    exact h.stage.bank.value _ _ List.mem_cons_self
  obtain ⟨frame,mem⟩ := store_at e act.frame (t := u1) (x := cell os.profile a.b 16)
    (w := 8) (.inr hit) (by
      change s.mem.writeSize .q (s.regs.rsp+16) ((s.mem.readSize .q (s.regs.rsp+16)) ||| 8) = _
      rw [prev,act.sp];rfl)
  have bank := h.stage.bank.drop.push g (i := 16) (w := 8)
    (by cases os <;> decide) (by decide) (by simp [saved]) mem
  have p1 : u1.rip = a.b.entry+155 := by
    change u0.rip+6 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst155 e frame act.live p1
  have canon : canonical (a.b.entry+162) = true :=
    (e.executable _ (g.site (d := 162) (by rw [size os];decide))).2
  have tgt : u1.rip+2+5 = a.b.entry+162 := by
    rw [p1];simp only [BitVec.add_assoc];rfl
  unfold inst155 at r1
  erw [tgt,Cpu.setRipChecked,if_pos canon] at r1
  let t := {u1 with rip := a.b.entry+162}
  change Path engine os.profile a.b [⟨u1.rip,2,[]⟩] u1 t at r1
  rw [p1] at r1
  exact ⟨t,r0.append r1,⟨frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
    act.connection,act.live,act.direction,act.ambient⟩,bank,h.ptr,h.high⟩

end Quic.OnAck.X86_64
