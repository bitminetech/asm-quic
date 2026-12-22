import Proofs.QuicMaybeKeyUpdateARM64Ready

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.ExpandLabel.ARM64 (OS)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.NextRxKeys.ARM64 (wordRead)

set_option maxRecDepth 25000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u v x y : State} {os : OS} {k : Nat}

private theorem reject {p : Prop} [Decidable p] (h : p) : decide (¬p) = false :=
  decide_eq_false fun no => no h

def log7 (base conn : Address) : List Event :=
  [⟨base+28,4,[(.read,conn+8,8)]⟩,⟨base+32,4,[]⟩,⟨base+36,4,[]⟩]

theorem guard7 (e : Entry base s) (r : Ready base s t 7) :
    ∃ out, Path base t (log7 base (reg s 19)) out ∧
      Ready base s out (if (control s).state = 2 then 10 else 36) := by
  have code := r.image e
  have pc : t.pc = base+28 := r.pc
  have p := one (s:=t) (k:=7) code (by decide) pc r.live dec7
    (op7_eq _ _ (r.readConn e (i:=8) (by decide)))
  let u := op7 t
  change Path base t [⟨base+28,4,[(.read,reg t 19+8,8)]⟩] u at p
  rw [r.conn] at p
  have value : reg u 9 = (control s).state := by
    change (t.mem.read64 (reg t 19+8)).setWidth 64 = _
    rw [BitVec.setWidth_eq]
    exact r.field e (i:=8) (by decide)
  have ip : u.pc = base+32 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=u) (k:=8) code (by decide) ip r.live dec8 (op8_eq _ _)
  let v := op8 u
  have next : v.pc = base+36 := by change u.pc+4 = _;rw [ip,BitVec.add_assoc];rfl
  have z := one (s:=v) (k:=9) code (by decide) next r.live dec9 (op9_eq _ _)
  have flag : ConditionHolds .NE v.pstate = decide (¬ ((control s).state = 2)) := by
    change (!ConditionHolds .EQ (AddWithCarry64 (reg u 9) (~~~2#64) true).2) = _
    rw [value,equalFlag]
    apply Bool.eq_iff_iff.mpr
    simp
  by_cases yes : (control s).state = 2
  · rw [if_pos yes]
    let out := {v with pc := base+40}
    have eq : op9 v = out := by
      simp only [op9,flag,reject yes,Bool.false_eq_true,if_false,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩⟩
  · rw [if_neg yes]
    let out := {v with pc := base+144}
    have eq : op9 v = out := by
      simp only [op9,flag,decide_eq_true yes,if_true,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩⟩

def log10 (base conn : Address) : List Event :=
  [⟨base+40,4,[(.read,conn+72,8)]⟩,⟨base+44,4,[]⟩,⟨base+48,4,[]⟩]

theorem guard10 (e : Entry base s) (r : Ready base s t 10) :
    ∃ out, Path base t (log10 base (reg s 19)) out ∧
      Ready base s out (if (control s).flags &&& 8 ≠ 0 then 13 else 36) := by
  have code := r.image e
  have pc : t.pc = base+40 := r.pc
  have p := one (s:=t) (k:=10) code (by decide) pc r.live dec10
    (op10_eq _ _ (r.readConn e (i:=72) (by decide)))
  let u := op10 t
  change Path base t [⟨base+40,4,[(.read,reg t 19+72,8)]⟩] u at p
  rw [r.conn] at p
  have value : reg u 9 = (control s).flags := by
    change (t.mem.read64 (reg t 19+72)).setWidth 64 = _
    rw [BitVec.setWidth_eq]
    exact r.field e (i:=72) (by decide)
  have ip : u.pc = base+44 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=u) (k:=11) code (by decide) ip r.live dec11 (op11_eq _ _)
  let v := op11 u
  have next : v.pc = base+48 := by change u.pc+4 = _;rw [ip,BitVec.add_assoc];rfl
  have z := one (s:=v) (k:=12) code (by decide) next r.live dec12 (op12_eq _ _)
  have flag : ConditionHolds .EQ v.pstate = decide (¬ ((control s).flags &&& 8 ≠ 0)) := by
    change ((reg u 9 &&& 8#64) == 0) = _
    rw [value]
    apply Bool.eq_iff_iff.mpr
    simp
  by_cases yes : (control s).flags &&& 8 ≠ 0
  · rw [if_pos yes]
    let out := {v with pc := base+52}
    have eq : op12 v = out := by
      simp only [op12,flag,reject yes,Bool.false_eq_true,if_false,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩⟩
  · rw [if_neg yes]
    let out := {v with pc := base+144}
    have eq : op12 v = out := by
      simp only [op12,flag,decide_eq_true yes,if_true,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩⟩

def log13 (base conn : Address) : List Event :=
  [⟨base+52,4,[(.read,conn+2008,8)]⟩,⟨base+56,4,[]⟩,⟨base+60,4,[]⟩]

theorem guard13 (e : Entry base s) (r : Ready base s t 13) :
    ∃ out, Path base t (log13 base (reg s 19)) out ∧
      Ready base s out (if (control s).previousUntil = -1 then 16 else 36) := by
  have code := r.image e
  have pc : t.pc = base+52 := r.pc
  have p := one (s:=t) (k:=13) code (by decide) pc r.live dec13
    (op13_eq _ _ (r.readConn e (i:=2008) (by decide)))
  let u := op13 t
  change Path base t [⟨base+52,4,[(.read,reg t 19+2008,8)]⟩] u at p
  rw [r.conn] at p
  have value : reg u 9 = (control s).previousUntil := by
    change (t.mem.read64 (reg t 19+2008)).setWidth 64 = _
    rw [BitVec.setWidth_eq]
    exact r.field e (i:=2008) (by decide)
  have ip : u.pc = base+56 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=u) (k:=14) code (by decide) ip r.live dec14 (op14_eq _ _)
  let v := op14 u
  have next : v.pc = base+60 := by change u.pc+4 = _;rw [ip,BitVec.add_assoc];rfl
  have z := one (s:=v) (k:=15) code (by decide) next r.live dec15 (op15_eq _ _)
  have flag : ConditionHolds .NE v.pstate = decide (¬ ((control s).previousUntil = -1)) := by
    change (!ConditionHolds .EQ (AddWithCarry64 (reg u 9) 1 false).2) = _
    rw [value,sentinel]
    apply Bool.eq_iff_iff.mpr
    simp
  by_cases yes : (control s).previousUntil = -1
  · rw [if_pos yes]
    let out := {v with pc := base+64}
    have eq : op15 v = out := by
      simp only [op15,flag,reject yes,Bool.false_eq_true,if_false,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩⟩
  · rw [if_neg yes]
    let out := {v with pc := base+144}
    have eq : op15 v = out := by
      simp only [op15,flag,decide_eq_true yes,if_true,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩⟩

def log23 (base conn : Address) : List Event :=
  [⟨base+92,4,[(.read,conn+2016,8)]⟩,⟨base+96,4,[]⟩,⟨base+100,4,[]⟩]

theorem guard23 (e : Entry base s) (r : Ready base s t 23)
    (arg : reg t 10 = threshold (control s).configured) :
    ∃ out, Path base t (log23 base (reg s 19)) out ∧
      Ready base s out (if (threshold (control s).configured).toNat ≤ (control s).sent.toNat then 26 else 36) := by
  have code := r.image e
  have pc : t.pc = base+92 := r.pc
  have p := one (s:=t) (k:=23) code (by decide) pc r.live dec23
    (op23_eq _ _ (r.readConn e (i:=2016) (by decide)))
  let u := op23 t
  change Path base t [⟨base+92,4,[(.read,reg t 19+2016,8)]⟩] u at p
  rw [r.conn] at p
  have value : reg u 9 = (control s).sent := by
    change (t.mem.read64 (reg t 19+2016)).setWidth 64 = _
    rw [BitVec.setWidth_eq]
    exact r.field e (i:=2016) (by decide)
  have ip : u.pc = base+96 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=u) (k:=24) code (by decide) ip r.live dec24 (op24_eq _ _)
  let v := op24 u
  have next : v.pc = base+100 := by change u.pc+4 = _;rw [ip,BitVec.add_assoc];rfl
  have z := one (s:=v) (k:=25) code (by decide) next r.live dec25 (op25_eq _ _)
  have flag : ConditionHolds .CC v.pstate = decide (¬ ((threshold (control s).configured).toNat ≤ (control s).sent.toNat)) := by
    change ConditionHolds .CC (AddWithCarry64 (reg u 9) (~~~(reg t 10)) true).2 = _
    rw [value,arg,compareCC]
    apply Bool.eq_iff_iff.mpr
    simp
  by_cases yes : (threshold (control s).configured).toNat ≤ (control s).sent.toNat
  · rw [if_pos yes]
    let out := {v with pc := base+104}
    have eq : op25 v = out := by
      simp only [op25,flag,reject yes,Bool.false_eq_true,if_false,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩⟩
  · rw [if_neg yes]
    let out := {v with pc := base+144}
    have eq : op25 v = out := by
      simp only [op25,flag,decide_eq_true yes,if_true,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩⟩

def log26 (base conn : Address) : List Event :=
  [⟨base+104,4,[(.read,conn+1352,8)]⟩,⟨base+108,4,[]⟩,⟨base+112,4,[]⟩]

theorem guard26 (e : Entry base s) (r : Ready base s t 26) :
    ∃ out, Path base t (log26 base (reg s 19)) out ∧
      Ready base s out (if (control s).largest ≠ -1 then 29 else 36) ∧ reg out 9 = (control s).largest := by
  have code := r.image e
  have pc : t.pc = base+104 := r.pc
  have p := one (s:=t) (k:=26) code (by decide) pc r.live dec26
    (op26_eq _ _ (r.readConn e (i:=1352) (by decide)))
  let u := op26 t
  change Path base t [⟨base+104,4,[(.read,reg t 19+1352,8)]⟩] u at p
  rw [r.conn] at p
  have value : reg u 9 = (control s).largest := by
    change (t.mem.read64 (reg t 19+1352)).setWidth 64 = _
    rw [BitVec.setWidth_eq]
    exact r.field e (i:=1352) (by decide)
  have ip : u.pc = base+108 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=u) (k:=27) code (by decide) ip r.live dec27 (op27_eq _ _)
  let v := op27 u
  have next : v.pc = base+112 := by change u.pc+4 = _;rw [ip,BitVec.add_assoc];rfl
  have z := one (s:=v) (k:=28) code (by decide) next r.live dec28 (op28_eq _ _)
  have flag : ConditionHolds .EQ v.pstate = decide (¬ ((control s).largest ≠ -1)) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg u 9) 1 false).2 = _
    rw [value,sentinel]
    apply Bool.eq_iff_iff.mpr
    simp
  by_cases yes : (control s).largest ≠ -1
  · rw [if_pos yes]
    let out := {v with pc := base+116}
    have eq : op28 v = out := by
      simp only [op28,flag,reject yes,Bool.false_eq_true,if_false,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩,value⟩
  · rw [if_neg yes]
    let out := {v with pc := base+144}
    have eq : op28 v = out := by
      simp only [op28,flag,decide_eq_true yes,if_true,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩,value⟩

def log29 (base conn : Address) : List Event :=
  [⟨base+116,4,[(.read,conn+2024,8)]⟩,⟨base+120,4,[]⟩,⟨base+124,4,[]⟩]

theorem guard29 (e : Entry base s) (r : Ready base s t 29)
    (arg : reg t 9 = (control s).largest) :
    ∃ out, Path base t (log29 base (reg s 19)) out ∧
      Ready base s out (if (control s).first.toNat ≤ (control s).largest.toNat then 32 else 36) := by
  have code := r.image e
  have pc : t.pc = base+116 := r.pc
  have p := one (s:=t) (k:=29) code (by decide) pc r.live dec29
    (op29_eq _ _ (r.readConn e (i:=2024) (by decide)))
  let u := op29 t
  change Path base t [⟨base+116,4,[(.read,reg t 19+2024,8)]⟩] u at p
  rw [r.conn] at p
  have value : reg u 10 = (control s).first := by
    change (t.mem.read64 (reg t 19+2024)).setWidth 64 = _
    rw [BitVec.setWidth_eq]
    exact r.field e (i:=2024) (by decide)
  have ip : u.pc = base+120 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=u) (k:=30) code (by decide) ip r.live dec30 (op30_eq _ _)
  let v := op30 u
  have next : v.pc = base+124 := by change u.pc+4 = _;rw [ip,BitVec.add_assoc];rfl
  have z := one (s:=v) (k:=31) code (by decide) next r.live dec31 (op31_eq _ _)
  have flag : ConditionHolds .CC v.pstate = decide (¬ ((control s).first.toNat ≤ (control s).largest.toNat)) := by
    change ConditionHolds .CC (AddWithCarry64 (reg t 9) (~~~(reg u 10)) true).2 = _
    rw [value,arg,compareCC]
    apply Bool.eq_iff_iff.mpr
    simp
  by_cases yes : (control s).first.toNat ≤ (control s).largest.toNat
  · rw [if_pos yes]
    let out := {v with pc := base+128}
    have eq : op31 v = out := by
      simp only [op31,flag,reject yes,Bool.false_eq_true,if_false,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩⟩
  · rw [if_neg yes]
    let out := {v with pc := base+144}
    have eq : op31 v = out := by
      simp only [op31,flag,decide_eq_true yes,if_true,next,BitVec.add_assoc];rfl
    rw [eq] at z
    exact ⟨out,p.trans (q.trans z),⟨rfl,r.live,r.sp,r.conn,r.st,r.mem⟩⟩

end Quic.MaybeKeyUpdate.ARM64
