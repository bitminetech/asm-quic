import Proofs.QuicOnAckARM64Tests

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

private theorem confirmation_mask (flags : Address) : (flags &&& 8#64) = 0#64 ↔ flags.getLsbD 3 = false := by
  have mask (i : Nat) (h : i < 64) : (8#64).getLsbD i = decide (3 = i) := by
    rw [BitVec.getLsbD_ofNat]
    change (decide (i < 64) && (2^3 : Nat).testBit i) = _
    rw [Nat.testBit_two_pow]
    simp [h]
  constructor
  · intro clear
    have bit := congrArg (fun v : Address => v.getLsbD 3) clear
    simpa using bit
  · intro clear
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, mask i hi]
    by_cases h : 3 = i
    · subst i
      simpa using clear
    · simp [h]


private theorem bit3 (v : Address) : v.getLsbD 3 = decide (v &&& 8 ≠ 0) := by
  have mask : v &&& 8 = 0 ↔ v.getLsbD 3 = false := confirmation_mask v
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,Ne,mask]
  cases v.getLsbD 3 <;> decide

def sentinelLog (b : Buffers) : List Event :=
  [⟨b.entry+112,4,[]⟩,
   ⟨b.entry+116,4,[]⟩]

theorem sentinelScope (e : Loaded l a) : Scoped os.profile a.b (sentinelLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 112)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 116)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem sentinel (e : Loaded l a) (h : Comparing a q k m s 112) :
    ∃ t, Path engine os.profile a.b (sentinelLog a.b) s t ∧
      Comparing a q k m t (if (prior a.b m k) ≠ -1 then 152 else 120) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+112 := act.pc
  have r0 := at_inst112 (s := u0) e act.frame act.live p0
  let u1 := inst112 u0
  change Path engine os.profile a.b [⟨a.b.entry+112,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+116 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : ConditionHolds .NE u1.pstate = decide ((prior a.b m k) ≠ -1) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 10) 1 false).2 = _
    rw [cmnNE,h.old]
  have r1 := at_inst116 (s := u1) e act.frame act.live p1
  simp only [inst116,check,decide_eq_true_eq] at r1
  by_cases take : (prior a.b m k) ≠ -1
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+36 = a.b.entry+152 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+152}
    change Path engine os.profile a.b [⟨a.b.entry+116,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.ptr,h.high,h.old⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+4 = a.b.entry+120 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+120}
    change Path engine os.profile a.b [⟨a.b.entry+116,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.ptr,h.high,h.old⟩

def peerSpaceLog (b : Buffers) : List Event :=
  [⟨b.entry+120,4,[]⟩,
   ⟨b.entry+124,4,[]⟩]

theorem peerSpaceScope (e : Loaded l a) : Scoped os.profile a.b (peerSpaceLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 120)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 124)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem peerSpace (e : Loaded l a) (h : Comparing a q k m s 120) :
    ∃ t, Path engine os.profile a.b (peerSpaceLog a.b) s t ∧
      Comparing a q k m t (if q.space ≠ 1 then 160 else 128) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+120 := act.pc
  have r0 := at_inst120 (s := u0) e act.frame act.live p0
  let u1 := inst120 u0
  change Path engine os.profile a.b [⟨a.b.entry+120,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+124 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : ConditionHolds .NE u1.pstate = decide (q.space ≠ 1) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 20) (~~~(1#64)) true).2 = _
    rw [cmpNE,act.space];rfl
  have r1 := at_inst124 (s := u1) e act.frame act.live p1
  simp only [inst124,check,decide_eq_true_eq] at r1
  by_cases take : q.space ≠ 1
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+36 = a.b.entry+160 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+160}
    change Path engine os.profile a.b [⟨a.b.entry+124,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.ptr,h.high,h.old⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+4 = a.b.entry+128 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+128}
    change Path engine os.profile a.b [⟨a.b.entry+124,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.ptr,h.high,h.old⟩

def peerRoleLog (b : Buffers) : List Event :=
  [⟨b.entry+128,4,[(.read,b.connection+16,8)]⟩,
   ⟨b.entry+132,4,[]⟩]

theorem peerRoleScope (e : Loaded l a) : Scoped os.profile a.b (peerRoleLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 128)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+16,8)) (.inl (g.connHit (d := 16) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 132)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem peerRole (e : Loaded l a) (h : Comparing a q k m s 128) :
    ∃ t, Path engine os.profile a.b (peerRoleLog a.b) s t ∧
      Comparing a q k m t (if wordAt m (a.b.connection+16) ≠ 0 then 160 else 136) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+128 := act.pc
  have hit := g.connHit (d := 16) (n := 8) (by decide) (by decide)
  have val : s.mem.read64 (reg s 19+16) = wordAt m (a.b.connection+16) := by
    erw [act.connection,read_word _ _ (subvalid g.state hit)]
    exact h.bank.field g (d := 16) (by decide)
  have r0 := at_inst128 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [act.connection];exact .inl hit))
  let u1 := inst128 u0
  change Path engine os.profile a.b [⟨a.b.entry+128,4,[(.read,reg u0 19+16,8)]⟩] u0 u1 at r0
  rw [act.connection] at r0
  have p1 : u1.pc = a.b.entry+132 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : decide (reg u1 11 ≠ 0) = decide (wordAt m (a.b.connection+16) ≠ 0) := by
    change decide (s.mem.read64 (reg s 19+16) ≠ 0) = _
    rw [val]
  have r1 := at_inst132 (s := u1) e act.frame act.live p1
  have equal : reg u1 11 = wordAt m (a.b.connection+16) := val
  simp only [inst132,equal] at r1
  by_cases take : wordAt m (a.b.connection+16) ≠ 0
  · rw [if_pos take]
    rw [if_neg take] at r1
    have tgt : u1.pc+28 = a.b.entry+160 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+160}
    change Path engine os.profile a.b [⟨a.b.entry+132,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.ptr,h.high,h.old⟩
  · rw [if_neg take]
    rw [if_pos (Classical.byContradiction take)] at r1
    have tgt : u1.pc+4 = a.b.entry+136 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+136}
    change Path engine os.profile a.b [⟨a.b.entry+132,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.ptr,h.high,h.old⟩

def confirmedLog (b : Buffers) : List Event :=
  [⟨b.entry+136,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+140,4,[]⟩]

theorem confirmedScope (e : Loaded l a) : Scoped os.profile a.b (confirmedLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 136)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8)) (.inl (g.connHit (d := 72) (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 140)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem confirmed (e : Loaded l a) (h : Comparing a q k m s 136) :
    ∃ t, Path engine os.profile a.b (confirmedLog a.b) s t ∧
      Comparing a q k m t (if wordAt m (a.b.connection+72) &&& 8 ≠ 0 then 160 else 144) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+136 := act.pc
  have hit := g.connHit (d := 72) (n := 8) (by decide) (by decide)
  have val : s.mem.read64 (reg s 19+72) = wordAt m (a.b.connection+72) := by
    erw [act.connection,read_word _ _ (subvalid g.state hit)]
    exact h.bank.field g (d := 72) (by decide)
  have r0 := at_inst136 (s := u0) e act.frame act.live p0 (act.frame.read e _ _ (by rw [act.connection];exact .inl hit))
  let u1 := inst136 u0
  change Path engine os.profile a.b [⟨a.b.entry+136,4,[(.read,reg u0 19+72,8)]⟩] u0 u1 at r0
  rw [act.connection] at r0
  have p1 : u1.pc = a.b.entry+140 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : (reg u1 11).getLsbD 3 = decide (wordAt m (a.b.connection+72) &&& 8 ≠ 0) := by
    change (s.mem.read64 (reg s 19+72)).getLsbD 3 = _
    rw [bit3,val]
  have r1 := at_inst140 (s := u1) e act.frame act.live p1
  simp only [inst140,check,decide_eq_true_eq] at r1
  by_cases take : wordAt m (a.b.connection+72) &&& 8 ≠ 0
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+20 = a.b.entry+160 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+160}
    change Path engine os.profile a.b [⟨a.b.entry+140,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.ptr,h.high,h.old⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+4 = a.b.entry+144 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+144}
    change Path engine os.profile a.b [⟨a.b.entry+140,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.ptr,h.high,h.old⟩

def olderLog (b : Buffers) : List Event :=
  [⟨b.entry+152,4,[]⟩,
   ⟨b.entry+156,4,[]⟩]

theorem olderScope (e : Loaded l a) : Scoped os.profile a.b (olderLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 152)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem older (e : Loaded l a) (h : Comparing a q k m s 152) :
    ∃ t, Path engine os.profile a.b (olderLog a.b) s t ∧
      Comparing a q k m t (if (largest a.b m).toNat ≤ (prior a.b m k).toNat then 164 else 160) := by
  have g := e.geometry
  have act := h.active
  let u0 := s
  have p0 : u0.pc = a.b.entry+152 := act.pc
  have r0 := at_inst152 (s := u0) e act.frame act.live p0
  let u1 := inst152 u0
  change Path engine os.profile a.b [⟨a.b.entry+152,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+156 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have check : ConditionHolds .LS u1.pstate = decide ((largest a.b m).toNat ≤ (prior a.b m k).toNat) := by
    change ConditionHolds .LS (AddWithCarry64 (reg s 9) (~~~(reg s 10)) true).2 = _
    rw [cmpLE,h.high,h.old]
  have r1 := at_inst156 (s := u1) e act.frame act.live p1
  simp only [inst156,check,decide_eq_true_eq] at r1
  by_cases take : (largest a.b m).toNat ≤ (prior a.b m k).toNat
  · rw [if_pos take] at r1 ⊢
    have tgt : u1.pc+8 = a.b.entry+164 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+164}
    change Path engine os.profile a.b [⟨a.b.entry+156,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.ptr,h.high,h.old⟩
  · rw [if_neg take] at r1 ⊢
    have tgt : u1.pc+4 = a.b.entry+160 := by
      rw [p1,BitVec.add_assoc];rfl
    rw [tgt] at r1
    let t := {u1 with pc := a.b.entry+160}
    change Path engine os.profile a.b [⟨a.b.entry+156,4,[]⟩] u1 t at r1
    exact ⟨t,r0.append r1,⟨act.frame,rfl,act.sp,act.arena,act.ranges,act.space,act.count,
      act.delay,act.connection,act.live,act.vectors,act.platform⟩,h.bank,h.batch,h.ptr,h.high,h.old⟩

end Quic.OnAck.ARM64
