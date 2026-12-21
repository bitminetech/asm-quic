import Proofs.QuicOnAckX86PlaceLatest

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

def delayBranchLog (b : Buffers) : List Event :=
  [⟨b.entry+609,2,[]⟩,
   ⟨b.entry+611,4,[]⟩,
   ⟨b.entry+615,2,[]⟩]

theorem delayBranchScope (e : Loaded l a) : Scoped os.profile a.b (delayBranchLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 609)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 611)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 615)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def includeDelayLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+617,4,[(.read,b.fp p,8)]⟩]

theorem includeDelayScope (e : Loaded l a) : Scoped os.profile a.b (includeDelayLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 617)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.fp os.profile,8)) (by simpa [cell] using (show reads os.profile a.b (cell os.profile a.b 0) 8 from .inr (.inr (.inr (Quic.StreamFree.Registered.subinside (Geometry.scratchStack _ _) (g.frameWord (off := 0) (by cases os <;> decide) (by decide))))))))) ?_
  exact .empty


theorem delayBranch (e : Loaded l a) (h : Sampled a q k m u z v s 609) :
    ∃ t, Path engine os.profile a.b (delayBranchLog a.b) s t ∧
      Sampled a q k m u z v t (if q.space ≠ 2 then 621 else 617) ∧ t.regs.rax = 0 := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+609 := act.pc
  have r0 := at_inst609 (s := u0) e act.frame act.live p0
  let u1 := inst609 u0
  change Path engine os.profile a.b [⟨u0.rip,2,[]⟩] u0 u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+611 := by
    change u0.rip+2 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst611 (s := u1) e act.frame act.live p1
  let u2 := inst611 u1
  change Path engine os.profile a.b [⟨u1.rip,4,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+615 := by
    change u1.rip+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have check : Cc.ne.eval u2.flags = decide (q.space ≠ 2) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rbp 2 u1.flags) = _
    rw [act.space,cmpNE]
  have r2 := at_inst615 (s := u2) e act.frame act.live p2
  simp only [inst615,check,decide_eq_true_eq] at r2
  by_cases take : q.space ≠ 2
  · rw [if_pos take] at r2 ⊢
    have canon : canonical (a.b.entry+621) = true :=
      (e.executable _ (e.geometry.site (d := 621) (by rw [size os];decide))).2
    have tgt : u2.rip+2+4 = a.b.entry+621 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    erw [tgt,Cpu.setRipChecked,if_pos canon] at r2
    let t := {u2 with rip := a.b.entry+621}
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append r2),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,rfl⟩
  · rw [if_neg take] at r2 ⊢
    have tgt : u2.rip+2 = a.b.entry+617 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with rip := a.b.entry+617}
    change Path engine os.profile a.b [⟨u2.rip,2,[]⟩] u2 t at r2
    rw [p2] at r2
    exact ⟨t,r0.append (r1.append r2),⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,rfl⟩

theorem includeDelay (e : Loaded l a) (h : Sampled a q k m u z v s 617) :
    ∃ t, Path engine os.profile a.b (includeDelayLog os.profile a.b) s t ∧
      Sampled a q k m u z v t 621 ∧ t.regs.rax = q.delay := by
  have act := h.active
  let u0 := s
  have p0 : u0.rip = a.b.entry+617 := act.pc
  have r0 := at_inst617 (s := u0) e act.frame act.live p0
  let u1 := inst617 u0
  simp [observe,Ea.addr,Ea.offset,Regs.get] at r0
  change Path engine os.profile a.b [⟨u0.rip,4,[(.read,u0.regs.rsp,8)]⟩] u0 u1 at r0
  rw [p0,act.sp] at r0
  have p1 : u1.rip = a.b.entry+621 := by
    change u0.rip+4 = _
    rw [p0,BitVec.add_assoc];rfl
  refine ⟨u1,r0,⟨⟨act.frame,p1,act.sp,act.arena,act.ranges,act.space,act.count,
      act.connection,act.live,act.direction,act.ambient⟩,h.bank⟩,?_⟩
  change s.mem.readSize .q s.regs.rsp = _
  have mem : (0,q.delay) ∈ (48,v)::localSlots a q k m z := by
    unfold localSlots;split <;> simp [stageSlots]
  have slot := (h.bank.aligned _ _ mem).1
  have val := h.bank.value _ _ mem
  simp [cell] at slot val
  erw [act.sp,read_word _ _ (subvalid e.geometry.scratch slot)]
  exact val

def delayLog (a : Invocation os) (q : Request) :=
  delayBranchLog a.b ++ if q.space ≠ 2 then [] else includeDelayLog os.profile a.b

theorem chooseDelay (e : Loaded l a) (h : Sampled a q k m u z v s 609) :
    ∃ t, Path engine os.profile a.b (delayLog a q) s t ∧
      Sampled a q k m u z v t 621 ∧ t.regs.rax = (ackDelay q) := by
  obtain ⟨t,run,ready,zero⟩ := delayBranch e h
  unfold delayLog ackDelay
  by_cases key : q.space ≠ 2
  · rw [if_pos key] at ready
    rw [if_pos key,if_pos key,List.append_nil]
    exact ⟨t,run,ready,zero⟩
  rw [if_neg key] at ready
  rw [if_neg key,if_neg key]
  obtain ⟨w,read,done⟩ := includeDelay e ready
  exact ⟨w,run.append read,done⟩

theorem delayScope (e : Loaded l a) (q : Request) : Scoped os.profile a.b (delayLog a q) := by
  apply Scoped.append (delayBranchScope e)
  split
  · exact .empty
  · exact includeDelayScope e

end Quic.OnAck.X86_64
