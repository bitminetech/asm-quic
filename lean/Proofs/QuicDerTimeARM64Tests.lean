import Proofs.QuicDerTimeARM64Header

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Testing (a : Invocation os) (s : State) (off : Nat) : Prop where
  active : Live a s off
  pos : reg s 19 = a.b.cursor
  tag : reg s 23 = BitVec.ofNat 64 a.input.tag.toNat
  len : reg s 10 = BitVec.ofNat 64 a.input.content.length

theorem sameWord (a b : Address) :
    ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2 = decide (a = b) := by
  have h := different a b
  change (!ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2) = _ at h
  cases e : ConditionHolds .EQ (AddWithCarry64 a (~~~b) true).2 <;> simp [e] at h <;> simp [h]

def test23Log (b : Buffers) : List Event :=
  [⟨b.entry + 48,4,[]⟩,
   ⟨b.entry + 52,4,[]⟩]

theorem test23 (e : Loaded load a) (c : Testing a s 48) :
    ∃ t, Runs a (test23Log a.b) s t ∧ Testing a t (if a.input.tag = 23 then 80 else 56) := by
  have z : (BitVec.ofNat 64 a.input.tag.toNat = 23#64) ↔ a.input.tag = 23 := by
    skip
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := a.input.tag.toNat_lt; omega)]
    rw [←UInt8.toNat_inj]
    rfl
  have p := c.active.atPC
  let u := opf1005eff s
  have m : At a u 52 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have r := site12 e p
  have q := site13 e m
  have cond : ConditionHolds .EQ u.pstate = decide (a.input.tag = 23) := by
    unfold u opf1005eff
    dsimp only
    rw [sameWord,c.tag]
    exact decide_eq_decide.mpr z
  let dest := a.b.entry + BitVec.ofNat 64 (if a.input.tag = 23 then 80 else 56)
  let v := {u with pc := dest}
  have jump : op540000e0 u = v := by
    unfold op540000e0 v dest
    rw [cond,m.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r.append q
  exact ⟨v,path,⟨⟨rfl,m.live,m.frame⟩,c.active.stack,c.active.bank,c.active.out,c.active.vector,c.active.thread,c.active.fpsr,c.active.reserved⟩,c.pos,c.tag,c.len⟩

def test24Log (b : Buffers) : List Event :=
  [⟨b.entry + 56,4,[]⟩,
   ⟨b.entry + 60,4,[]⟩]

theorem test24 (e : Loaded load a) (c : Testing a s 56) :
    ∃ t, Runs a (test24Log a.b) s t ∧ Testing a t (if a.input.tag ≠ 24 then 536 else 64) := by
  have z : (BitVec.ofNat 64 a.input.tag.toNat ≠ 24#64) ↔ a.input.tag ≠ 24 := by
    rw [ne_eq,ne_eq]
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := a.input.tag.toNat_lt; omega)]
    rw [←UInt8.toNat_inj]
    rfl
  have p := c.active.atPC
  let u := opf10062ff s
  have m : At a u 60 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have r := site14 e p
  have q := site15 e m
  have cond : ConditionHolds .NE u.pstate = decide (a.input.tag ≠ 24) := by
    unfold u opf10062ff
    dsimp only
    rw [different,c.tag]
    exact decide_eq_decide.mpr z
  let dest := a.b.entry + BitVec.ofNat 64 (if a.input.tag ≠ 24 then 536 else 64)
  let v := {u with pc := dest}
  have jump : op54000ee1 u = v := by
    unfold op54000ee1 v dest
    rw [cond,m.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r.append q
  exact ⟨v,path,⟨⟨rfl,m.live,m.frame⟩,c.active.stack,c.active.bank,c.active.out,c.active.vector,c.active.thread,c.active.fpsr,c.active.reserved⟩,c.pos,c.tag,c.len⟩

def test15Log (b : Buffers) : List Event :=
  [⟨b.entry + 64,4,[]⟩,
   ⟨b.entry + 68,4,[]⟩]

theorem test15 (e : Loaded load a) (c : Testing a s 64) :
    ∃ t, Runs a (test15Log a.b) s t ∧ Testing a t (if a.input.content.length ≠ 15 then 536 else 72) := by
  have z : (BitVec.ofNat 64 a.input.content.length ≠ 15#64) ↔ a.input.content.length ≠ 15 := by
    rw [ne_eq,ne_eq]
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := e.source.stopFits; omega)]
    skip
    rfl
  have p := c.active.atPC
  let u := opf1003d5f s
  have m : At a u 68 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have r := site16 e p
  have q := site17 e m
  have cond : ConditionHolds .NE u.pstate = decide (a.input.content.length ≠ 15) := by
    unfold u opf1003d5f
    dsimp only
    rw [different,c.len]
    exact decide_eq_decide.mpr z
  let dest := a.b.entry + BitVec.ofNat 64 (if a.input.content.length ≠ 15 then 536 else 72)
  let v := {u with pc := dest}
  have jump : op54000ea1 u = v := by
    unfold op54000ea1 v dest
    rw [cond,m.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r.append q
  exact ⟨v,path,⟨⟨rfl,m.live,m.frame⟩,c.active.stack,c.active.bank,c.active.out,c.active.vector,c.active.thread,c.active.fpsr,c.active.reserved⟩,c.pos,c.tag,c.len⟩

def test13Log (b : Buffers) : List Event :=
  [⟨b.entry + 80,4,[]⟩,
   ⟨b.entry + 84,4,[]⟩]

theorem test13 (e : Loaded load a) (c : Testing a s 80) :
    ∃ t, Runs a (test13Log a.b) s t ∧ Testing a t (if a.input.content.length ≠ 13 then 536 else 88) := by
  have z : (BitVec.ofNat 64 a.input.content.length ≠ 13#64) ↔ a.input.content.length ≠ 13 := by
    rw [ne_eq,ne_eq]
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := e.source.stopFits; omega)]
    skip
    rfl
  have p := c.active.atPC
  let u := opf100355f s
  have m : At a u 84 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have r := site20 e p
  have q := site21 e m
  have cond : ConditionHolds .NE u.pstate = decide (a.input.content.length ≠ 13) := by
    unfold u opf100355f
    dsimp only
    rw [different,c.len]
    exact decide_eq_decide.mpr z
  let dest := a.b.entry + BitVec.ofNat 64 (if a.input.content.length ≠ 13 then 536 else 88)
  let v := {u with pc := dest}
  have jump : op54000e21 u = v := by
    unfold op54000e21 v dest
    rw [cond,m.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r.append q
  exact ⟨v,path,⟨⟨rfl,m.live,m.frame⟩,c.active.stack,c.active.bank,c.active.out,c.active.vector,c.active.thread,c.active.fpsr,c.active.reserved⟩,c.pos,c.tag,c.len⟩


end Quic.DerTime.ARM64
