import Proofs.QuicOnAckARM64Indexed

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

open Quic.StreamFree.Registered (subinside)

def retireGuardLog (b : Buffers) : List Event :=
  [⟨b.entry+324,4,[(.read,b.connection+2216,8)]⟩,
   ⟨b.entry+328,4,[]⟩,
   ⟨b.entry+332,4,[]⟩]

theorem retireGuardScope (e : Loaded l a) : Scoped os.profile a.b (retireGuardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 324)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2216,8)) (.inl (g.connHit (d := 2216) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 328)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retireGuard (e : Loaded l a) (h : Indexed a q k m u z n s 324)
    (count : wordAt u (a.b.connection+2216) = v) :
    ∃ t, Path engine os.profile a.b (retireGuardLog a.b) s t ∧
      if v.toNat ≤ n.toNat then Sweep a q k m u z t 536
      else Indexed a q k m u z n t 336 := by
  have g := e.geometry
  have hit := g.connHit (d := 2216) (n := 8) (by decide) (by decide)
  have val := (h.sweep.bank.field g (d := 2216) (by decide)).trans count
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+324 := act.pc
  have r0 := at_inst324 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [act.connection];exact .inl hit))
  let u1 := inst324 u0
  change Path engine os.profile a.b [⟨a.b.entry+324,4,[(.read,reg u0 19+2216,8)]⟩] u0 u1 at r0
  rw [act.connection] at r0
  have p1 : u1.pc = a.b.entry+328 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst328 (s := u1) e act.frame act.live p1
  let u2 := inst328 u1
  change Path engine os.profile a.b [⟨a.b.entry+328,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+332 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have len : reg u1 9 = v := by
    change u0.mem.read64 (reg u0 19+2216) = _
    rw [act.connection]
    exact (read_word _ _ (subvalid g.state hit)).trans val
  have test : ConditionHolds .CS u2.pstate = decide (v.toNat ≤ n.toNat) := by
    change ConditionHolds .CS (AddWithCarry64 (reg u1 24) (~~~(reg u1 9)) true).2 = _
    rw [unsignedCarry,show reg u1 24 = n from h.index,len]
  have r2 := at_inst332 (s := u2) e act.frame act.live p2
  simp only [inst332,test,decide_eq_true_eq] at r2
  by_cases take : v.toNat ≤ n.toNat
  · rw [if_pos take] at r2
    have tgt : u2.pc+(204) = a.b.entry+536 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+536}
    change Path engine os.profile a.b [⟨a.b.entry+332,4,[]⟩] u2 t at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_pos take]
    exact ⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩
  · rw [if_neg take] at r2
    have tgt : u2.pc+(4) = a.b.entry+336 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+336}
    change Path engine os.profile a.b [⟨a.b.entry+332,4,[]⟩] u2 t at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_neg take]
    exact ⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.index⟩

def growthGuardLog (b : Buffers) : List Event :=
  [⟨b.entry+644,4,[(.read,b.connection+2216,8)]⟩,
   ⟨b.entry+648,4,[]⟩,
   ⟨b.entry+652,4,[]⟩]

theorem growthGuardScope (e : Loaded l a) : Scoped os.profile a.b (growthGuardLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 644)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+2216,8)) (.inl (g.connHit (d := 2216) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 648)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 652)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem growthGuard (e : Loaded l a) (h : Indexed a q k m u z n s 644)
    (count : wordAt u (a.b.connection+2216) = v) :
    ∃ t, Path engine os.profile a.b (growthGuardLog a.b) s t ∧
      if v.toNat ≤ n.toNat then Sweep a q k m u z t 748
      else Indexed a q k m u z n t 656 := by
  have g := e.geometry
  have hit := g.connHit (d := 2216) (n := 8) (by decide) (by decide)
  have val := (h.sweep.bank.field g (d := 2216) (by decide)).trans count
  have act := h.sweep.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+644 := act.pc
  have r0 := at_inst644 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [act.connection];exact .inl hit))
  let u1 := inst644 u0
  change Path engine os.profile a.b [⟨a.b.entry+644,4,[(.read,reg u0 19+2216,8)]⟩] u0 u1 at r0
  rw [act.connection] at r0
  have p1 : u1.pc = a.b.entry+648 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst648 (s := u1) e act.frame act.live p1
  let u2 := inst648 u1
  change Path engine os.profile a.b [⟨a.b.entry+648,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+652 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have len : reg u1 9 = v := by
    change u0.mem.read64 (reg u0 19+2216) = _
    rw [act.connection]
    exact (read_word _ _ (subvalid g.state hit)).trans val
  have test : ConditionHolds .CS u2.pstate = decide (v.toNat ≤ n.toNat) := by
    change ConditionHolds .CS (AddWithCarry64 (reg u1 24) (~~~(reg u1 9)) true).2 = _
    rw [unsignedCarry,show reg u1 24 = n from h.index,len]
  have r2 := at_inst652 (s := u2) e act.frame act.live p2
  simp only [inst652,test,decide_eq_true_eq] at r2
  by_cases take : v.toNat ≤ n.toNat
  · rw [if_pos take] at r2
    have tgt : u2.pc+(96) = a.b.entry+748 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+748}
    change Path engine os.profile a.b [⟨a.b.entry+652,4,[]⟩] u2 t at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_pos take]
    exact ⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩
  · rw [if_neg take] at r2
    have tgt : u2.pc+(4) = a.b.entry+656 := by
      rw [p2];simp only [BitVec.add_assoc];rfl
    rw [tgt] at r2
    let t := {u2 with pc := a.b.entry+656}
    change Path engine os.profile a.b [⟨a.b.entry+652,4,[]⟩] u2 t at r2
    refine ⟨t,r0.append (r1.append r2),?_⟩
    rw [if_neg take]
    exact ⟨⟨⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.sweep.bank,h.sweep.batch,h.sweep.selected⟩,h.index⟩

end Quic.OnAck.ARM64
