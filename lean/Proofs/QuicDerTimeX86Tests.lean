import Proofs.QuicDerTimeX86Header

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Testing (a : Invocation os) (s : Cpu) (off : Nat) : Prop where
  active : Live a s off
  pos : s.regs.rbx = a.b.cursor
  tag : s.regs.r13 = BitVec.ofNat 64 a.input.tag.toNat
  len : s.regs.rdx = BitVec.ofNat 64 a.input.content.length

theorem sameWord (a b : Address) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := by
  have h := different a b f
  change (!Cc.e.eval (Flags.sub .q a b f)) = _ at h
  cases e : Cc.e.eval (Flags.sub .q a b f) <;> simp [e] at h <;> simp [h]

def test23Log (b : Buffers) : List Event :=
  [⟨b.entry + 37,4,[]⟩,
   ⟨b.entry + 41,2,[]⟩]

theorem test23 (e : Loaded load a) (c : Testing a s 37) :
    ∃ t, Runs a (test23Log a.b) s t ∧ Testing a t (if a.input.tag = 23 then 70 else 43) := by
  have z : (BitVec.ofNat 64 a.input.tag.toNat = 23#64) ↔ a.input.tag = 23 := by
    skip
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := a.input.tag.toNat_lt; omega)]
    rw [←UInt8.toNat_inj]
    rfl
  have p := c.active.atPC
  let u := op4983fd17 s
  have m : At a u 41 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have r := site13 e p
  have q := site14 e m
  have cond : Cc.e.eval u.flags = decide (a.input.tag = 23) := by
    unfold u op4983fd17
    dsimp only
    rw [sameWord,c.tag]
    exact decide_eq_decide.mpr z
  let dest := a.b.entry + BitVec.ofNat 64 (if a.input.tag = 23 then 70 else 43)
  let v := {u with rip := dest}
  have jump : op741b u = v := by
    unfold op741b v dest
    rw [cond,m.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 41#64 + 2 + 27 = a.b.entry + BitVec.ofNat 64 70 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 70 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r.append q
  simp only [observe,p.pc,m.pc,List.cons_append,List.nil_append] at path
  exact ⟨v,path,⟨⟨rfl,m.live,m.frame⟩,c.active.stack,c.active.bank,c.active.ambient⟩,c.pos,c.tag,c.len⟩

def test24Log (b : Buffers) : List Event :=
  [⟨b.entry + 43,4,[]⟩,
   ⟨b.entry + 47,6,[]⟩]

theorem test24 (e : Loaded load a) (c : Testing a s 43) :
    ∃ t, Runs a (test24Log a.b) s t ∧ Testing a t (if a.input.tag ≠ 24 then 523 else 53) := by
  have z : (BitVec.ofNat 64 a.input.tag.toNat ≠ 24#64) ↔ a.input.tag ≠ 24 := by
    rw [ne_eq,ne_eq]
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := a.input.tag.toNat_lt; omega)]
    rw [←UInt8.toNat_inj]
    rfl
  have p := c.active.atPC
  let u := op4983fd18 s
  have m : At a u 47 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have r := site15 e p
  have q := site16 e m
  have cond : Cc.ne.eval u.flags = decide (a.input.tag ≠ 24) := by
    unfold u op4983fd18
    dsimp only
    rw [different,c.tag]
    exact decide_eq_decide.mpr z
  let dest := a.b.entry + BitVec.ofNat 64 (if a.input.tag ≠ 24 then 523 else 53)
  let v := {u with rip := dest}
  have jump : op0f85d6010000 u = v := by
    unfold op0f85d6010000 v dest
    rw [cond,m.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 47#64 + 6 + 470 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r.append q
  simp only [observe,p.pc,m.pc,List.cons_append,List.nil_append] at path
  exact ⟨v,path,⟨⟨rfl,m.live,m.frame⟩,c.active.stack,c.active.bank,c.active.ambient⟩,c.pos,c.tag,c.len⟩

def test15Log (b : Buffers) : List Event :=
  [⟨b.entry + 53,4,[]⟩,
   ⟨b.entry + 57,6,[]⟩]

theorem test15 (e : Loaded load a) (c : Testing a s 53) :
    ∃ t, Runs a (test15Log a.b) s t ∧ Testing a t (if a.input.content.length ≠ 15 then 523 else 63) := by
  have z : (BitVec.ofNat 64 a.input.content.length ≠ 15#64) ↔ a.input.content.length ≠ 15 := by
    rw [ne_eq,ne_eq]
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := e.source.stopFits; omega)]
    skip
    rfl
  have p := c.active.atPC
  let u := op4883fa0f s
  have m : At a u 57 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have r := site17 e p
  have q := site18 e m
  have cond : Cc.ne.eval u.flags = decide (a.input.content.length ≠ 15) := by
    unfold u op4883fa0f
    dsimp only
    rw [different,c.len]
    exact decide_eq_decide.mpr z
  let dest := a.b.entry + BitVec.ofNat 64 (if a.input.content.length ≠ 15 then 523 else 63)
  let v := {u with rip := dest}
  have jump : op0f85cc010000 u = v := by
    unfold op0f85cc010000 v dest
    rw [cond,m.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 57#64 + 6 + 460 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r.append q
  simp only [observe,p.pc,m.pc,List.cons_append,List.nil_append] at path
  exact ⟨v,path,⟨⟨rfl,m.live,m.frame⟩,c.active.stack,c.active.bank,c.active.ambient⟩,c.pos,c.tag,c.len⟩

def test13Log (b : Buffers) : List Event :=
  [⟨b.entry + 70,4,[]⟩,
   ⟨b.entry + 74,6,[]⟩]

theorem test13 (e : Loaded load a) (c : Testing a s 70) :
    ∃ t, Runs a (test13Log a.b) s t ∧ Testing a t (if a.input.content.length ≠ 13 then 523 else 80) := by
  have z : (BitVec.ofNat 64 a.input.content.length ≠ 13#64) ↔ a.input.content.length ≠ 13 := by
    rw [ne_eq,ne_eq]
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := e.source.stopFits; omega)]
    skip
    rfl
  have p := c.active.atPC
  let u := op4883fa0d s
  have m : At a u 74 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have r := site21 e p
  have q := site22 e m
  have cond : Cc.ne.eval u.flags = decide (a.input.content.length ≠ 13) := by
    unfold u op4883fa0d
    dsimp only
    rw [different,c.len]
    exact decide_eq_decide.mpr z
  let dest := a.b.entry + BitVec.ofNat 64 (if a.input.content.length ≠ 13 then 523 else 80)
  let v := {u with rip := dest}
  have jump : op0f85bb010000 u = v := by
    unfold op0f85bb010000 v dest
    rw [cond,m.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 74#64 + 6 + 443 = a.b.entry + BitVec.ofNat 64 523 := by
        bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 523 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r.append q
  simp only [observe,p.pc,m.pc,List.cons_append,List.nil_append] at path
  exact ⟨v,path,⟨⟨rfl,m.live,m.frame⟩,c.active.stack,c.active.bank,c.active.ambient⟩,c.pos,c.tag,c.len⟩


end Quic.DerTime.X86_64
