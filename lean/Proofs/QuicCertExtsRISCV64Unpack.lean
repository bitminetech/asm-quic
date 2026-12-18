import Proofs.QuicCertExtsRISCV64Gate

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def unpackOffset : Site → Nat → Nat
  | .wrapper, n => match n with
    | 0 => 76
    | 1 => 78
    | 2 => 80
    | 3 => 82
    | 4 => 84
    | _ => 86
  | .item, n => match n with
    | 0 => 126
    | 1 => 128
    | 2 => 130
    | 3 => 132
    | 4 => 134
    | _ => 136
  | .oid, n => match n with
    | 0 => 170
    | 1 => 172
    | 2 => 174
    | 3 => 176
    | 4 => 178
    | _ => 180
  | .field, n => match n with
    | 0 => 324
    | 1 => 326
    | 2 => 328
    | 3 => 330
    | 4 => 332
    | _ => 334
  | .octets, n => match n with
    | 0 => 388
    | 1 => 390
    | 2 => 392
    | 3 => 394
    | 4 => 396
    | _ => 398

theorem toFields (j : Site) : fieldOffset j = unpackOffset j 0 := by cases j <;> rfl

def unpackLog (b : Buffers) : Site → List Event
  | .wrapper => [⟨b.entry + 76,4,[(.read,b.slot .linuxRV 16,8)]⟩,
   ⟨b.entry + 78,2,[(.read,b.slot .linuxRV 24,8)]⟩,
   ⟨b.entry + 80,4,[(.read,b.slot .linuxRV 32,8)]⟩,
   ⟨b.entry + 82,2,[]⟩,
   ⟨b.entry + 84,4,[]⟩]
  | .item => [⟨b.entry + 126,2,[(.read,b.slot .linuxRV 16,8)]⟩,
   ⟨b.entry + 128,4,[(.read,b.slot .linuxRV 24,8)]⟩,
   ⟨b.entry + 130,2,[(.read,b.slot .linuxRV 32,8)]⟩,
   ⟨b.entry + 132,4,[]⟩,
   ⟨b.entry + 134,2,[]⟩]
  | .oid => [⟨b.entry + 170,2,[(.read,b.slot .linuxRV 16,8)]⟩,
   ⟨b.entry + 172,4,[(.read,b.slot .linuxRV 24,8)]⟩,
   ⟨b.entry + 174,2,[(.read,b.slot .linuxRV 32,8)]⟩,
   ⟨b.entry + 176,4,[]⟩,
   ⟨b.entry + 178,2,[]⟩]
  | .field => [⟨b.entry + 324,4,[(.read,b.slot .linuxRV 16,8)]⟩,
   ⟨b.entry + 326,2,[(.read,b.slot .linuxRV 24,8)]⟩,
   ⟨b.entry + 328,4,[(.read,b.slot .linuxRV 32,8)]⟩,
   ⟨b.entry + 330,2,[]⟩,
   ⟨b.entry + 332,4,[]⟩]
  | .octets => [⟨b.entry + 388,4,[(.read,b.slot .linuxRV 16,8)]⟩,
   ⟨b.entry + 390,2,[(.read,b.slot .linuxRV 24,8)]⟩,
   ⟨b.entry + 392,4,[(.read,b.slot .linuxRV 32,8)]⟩,
   ⟨b.entry + 394,2,[]⟩,
   ⟨b.entry + 396,4,[]⟩]

theorem unpackScope (e : Loaded load a) (j : Site) :
    Scoped .linuxRV a.b (unpackLog a.b j) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  cases j
  · refine Scoped.cons (g.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 16,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 78) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 24,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 82) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 126) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 16,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 24,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 130) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 134) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 170) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 16,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 24,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 174) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 178) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 324) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 16,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 326) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 24,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 328) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 330) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 332) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 388) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 16,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 390) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 24,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 392) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 394) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 396) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty

structure Values (s : RAMMachine) (tag first last : Nat) : Prop where
  tagWord : HasWord s 13 (BitVec.ofNat 64 tag)
  firstWord : HasWord s 14 (BitVec.ofNat 64 first)
  lastWord : HasWord s 15 (BitVec.ofNat 64 last)

theorem unpack (e : Loaded load a) (j : Site) {i n : Nat} {v : DerNext.Content}
    (c : Ready a s (fieldOffset j) i n) (fields : Parsed .linuxRV a.b (bytes a s) v) :
    ∃ t, Runs a (unpackLog a.b j) s t ∧ Ready a t (unpackOffset j 5) i n ∧
      Values t v.tag.toNat (i+v.start) (i+v.stop) ∧ Kept s t ∧ bytes a t = bytes a s := by
  have g := e.geometry
  have h := c.active
  rw [toFields] at h
  have slot0 := (g.slotInside (off := 16) (n := 8) (by decide) (by decide)).2
  have slot1 := (g.slotInside (off := 24) (n := 8) (by decide) (by decide)).2
  have slot2 := (g.slotInside (off := 32) (n := 8) (by decide) (by decide)).2
  have p0 : At (a := a) load s (unpackOffset j 0) := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have sp0 : HasWord s 2 (frameBase a.b) := h.stack
  have ptr0 : frameBase a.b + 128 = a.b.slot .linuxRV 16 := slotAt a.b 16
  have align0 : (a.b.slot .linuxRV 16).toNat % 8 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have val0 : mappedBytes (mapping a s) (a.b.slot .linuxRV 16) 8 =
      BitVec.ofNat 64 v.tag.toNat :=
    (mappedWord (m := bytes a s) (subvalid g.stack slot0) rfl).trans fields.tag
  obtain ⟨r0,z0⟩ := one_load8 e p0 (by cases j <;> decide) (src := 2) (dst := 13)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp0 128 (by cases j <;> rfl)
    _ ptr0 ⟨.inr (.inr (.inr rfl)),align0,.inr (.inr slot0)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at r0 z0
  let u1 := regStep load.actualEntry (unpackOffset j 0) s 13 (BitVec.ofNat 64 v.tag.toNat)
  have p1 : At (a := a) load u1 (unpackOffset j 1) := by cases j <;> exact z0
  have see0 : reg s .x2 = frameBase a.b := by
    have word : s.regs.get? .x2 = some (frameBase a.b) := sp0
    simp [reg,word]
  have sp1 : HasWord u1 2 (frameBase a.b) := (h.stack).regKeep (by decide)
  have ptr1 : frameBase a.b + 136 = a.b.slot .linuxRV 24 := slotAt a.b 24
  have align1 : (a.b.slot .linuxRV 24).toNat % 8 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have val1 : mappedBytes (mapping a u1) (a.b.slot .linuxRV 24) 8 =
      BitVec.ofNat 64 v.start :=
    (mappedWord (m := bytes a s) (subvalid g.stack slot1) rfl).trans fields.first
  obtain ⟨r1,z1⟩ := one_load8 e p1 (by cases j <;> decide) (src := 2) (dst := 14)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp1 136 (by cases j <;> rfl)
    _ ptr1 ⟨.inr (.inr (.inr rfl)),align1,.inr (.inr slot1)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at r1 z1
  let u2 := regStep load.actualEntry (unpackOffset j 1) u1 14 (BitVec.ofNat 64 v.start)
  have p2 : At (a := a) load u2 (unpackOffset j 2) := by cases j <;> exact z1
  have see1 : reg u1 .x2 = frameBase a.b := by
    have word : u1.regs.get? .x2 = some (frameBase a.b) := sp1
    simp [reg,word]
  have sp2 : HasWord u2 2 (frameBase a.b) := ((h.stack).regKeep (by decide)).regKeep (by decide)
  have ptr2 : frameBase a.b + 144 = a.b.slot .linuxRV 32 := slotAt a.b 32
  have align2 : (a.b.slot .linuxRV 32).toNat % 8 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have val2 : mappedBytes (mapping a u2) (a.b.slot .linuxRV 32) 8 =
      BitVec.ofNat 64 v.stop :=
    (mappedWord (m := bytes a s) (subvalid g.stack slot2) rfl).trans fields.last
  obtain ⟨r2,z2⟩ := one_load8 e p2 (by cases j <;> decide) (src := 2) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp2 144 (by cases j <;> rfl)
    _ ptr2 ⟨.inr (.inr (.inr rfl)),align2,.inr (.inr slot2)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val2] at r2 z2
  let u3 := regStep load.actualEntry (unpackOffset j 2) u2 15 (BitVec.ofNat 64 v.stop)
  have p3 : At (a := a) load u3 (unpackOffset j 3) := by cases j <;> exact z2
  have see2 : reg u2 .x2 = frameBase a.b := by
    have word : u2.regs.get? .x2 = some (frameBase a.b) := sp2
    simp [reg,word]
  have pos3 : HasWord u3 18 (BitVec.ofNat 64 i) := (((c.pos).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have data3 : HasWord u3 14 (BitVec.ofNat 64 v.start) := (word_set (n := 14) (validReg _ (by decide)) _).regKeep (by decide)
  obtain ⟨r3,z3⟩ := one_add e p3 (by cases j <;> decide) (lhs := 14) (rhs := 18) (dst := 14)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ data3 pos3 (by cases j <;> rfl)
  have eq3 : BitVec.ofNat 64 v.start + BitVec.ofNat 64 i = BitVec.ofNat 64 (i+v.start) := by
    rw [BitVec.ofNat_add,BitVec.add_comm]
  rw [eq3] at r3 z3
  let u4 := regStep load.actualEntry (unpackOffset j 3) u3 14 (BitVec.ofNat 64 (i+v.start))
  have p4 : At (a := a) load u4 (unpackOffset j 4) := by cases j <;> exact z3
  have pos4 : HasWord u4 18 (BitVec.ofNat 64 i) := ((((c.pos).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have data4 : HasWord u4 15 (BitVec.ofNat 64 v.stop) := (word_set (n := 15) (validReg _ (by decide)) _).regKeep (by decide)
  obtain ⟨r4,z4⟩ := one_add e p4 (by cases j <;> decide) (lhs := 15) (rhs := 18) (dst := 15)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ data4 pos4 (by cases j <;> rfl)
  have eq4 : BitVec.ofNat 64 v.stop + BitVec.ofNat 64 i = BitVec.ofNat 64 (i+v.stop) := by
    rw [BitVec.ofNat_add,BitVec.add_comm]
  rw [eq4] at r4 z4
  let u5 := regStep load.actualEntry (unpackOffset j 4) u4 15 (BitVec.ofNat 64 (i+v.stop))
  have p5 : At (a := a) load u5 (unpackOffset j 5) := by cases j <;> exact z4
  have keepAll {k : Nat} {v : Address} (x : HasWord s k v) (a1 : xreg k ≠ .x13)
      (a2 : xreg k ≠ .x14) (a3 : xreg k ≠ .x15) : HasWord u5 k v :=
    ((((x.regKeep (dst := 13) a1).regKeep (dst := 14) a2).regKeep (dst := 15) a3).regKeep
      (dst := 14) a2).regKeep (dst := 15) a3
  have kept : Kept s u5 := by
    constructor <;> intro z hz <;> exact keepAll hz (by decide) (by decide) (by decide)
  have pc : u5.regs.get? .PC = some (address a.b.entry (unpackOffset j 5)) := by
    rw [e.link.current];exact p5.pc
  refine ⟨u5,?_,kept.ready c (kept.live h pc (h.frame.mem p5.frame rfl) h.bank),
    ⟨?_,?_,word_set (validReg _ (by decide)) _⟩,kept,rfl⟩
  · have path := r0.append (r1.append (r2.append (r3.append r4)))
    cases j <;> simp only [observe,e.width,List.cons_append,List.nil_append,unpackOffset,
      see0,see1,see2,ptr0,ptr1,ptr2] at path <;> unfold unpackLog <;> rw [e.link.current] <;> exact path
  · exact ((((word_set (n := 13) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 14) (validReg _ (by decide)) _).regKeep (by decide)

end Quic.CertExts.RISCV64
