import Proofs.QuicCertExtsARM64Gate

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


def unpackOffset : Site → Nat → Nat
  | .wrapper, n => match n with
    | 0 => 88
    | 1 => 92
    | 2 => 96
    | 3 => 100
    | _ => 104
  | .item, n => match n with
    | 0 => 160
    | 1 => 164
    | 2 => 168
    | 3 => 172
    | _ => 176
  | .oid, n => match n with
    | 0 => 220
    | 1 => 224
    | 2 => 228
    | 3 => 232
    | _ => 236
  | .field, n => match n with
    | 0 => 424
    | 1 => 428
    | 2 => 432
    | 3 => 436
    | _ => 440
  | .octets, n => match n with
    | 0 => 508
    | 1 => 512
    | 2 => 516
    | 3 => 520
    | _ => 524

theorem toFields (j : Site) : fieldOffset j = unpackOffset j 0 := by cases j <;> rfl

def unpackLog (b : Buffers) (os : OS) : Site → List Event
  | .wrapper => [⟨b.entry + 88,4,[(.read,b.slot os.profile 16,16)]⟩,
   ⟨b.entry + 92,4,[(.read,b.slot os.profile 32,8)]⟩,
   ⟨b.entry + 96,4,[]⟩,
   ⟨b.entry + 100,4,[]⟩]
  | .item => [⟨b.entry + 160,4,[(.read,b.slot os.profile 16,16)]⟩,
   ⟨b.entry + 164,4,[(.read,b.slot os.profile 32,8)]⟩,
   ⟨b.entry + 168,4,[]⟩,
   ⟨b.entry + 172,4,[]⟩]
  | .oid => [⟨b.entry + 220,4,[(.read,b.slot os.profile 16,16)]⟩,
   ⟨b.entry + 224,4,[(.read,b.slot os.profile 32,8)]⟩,
   ⟨b.entry + 228,4,[]⟩,
   ⟨b.entry + 232,4,[]⟩]
  | .field => [⟨b.entry + 424,4,[(.read,b.slot os.profile 16,16)]⟩,
   ⟨b.entry + 428,4,[(.read,b.slot os.profile 32,8)]⟩,
   ⟨b.entry + 432,4,[]⟩,
   ⟨b.entry + 436,4,[]⟩]
  | .octets => [⟨b.entry + 508,4,[(.read,b.slot os.profile 16,16)]⟩,
   ⟨b.entry + 512,4,[(.read,b.slot os.profile 32,8)]⟩,
   ⟨b.entry + 516,4,[]⟩,
   ⟨b.entry + 520,4,[]⟩]

theorem unpackScope (e : Loaded load a) (j : Site) :
    Scoped os.profile a.b (unpackLog a.b os j) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  cases j
  · refine Scoped.cons (g.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 16,16) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 16,16) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 220) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 16,16) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 224) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 228) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 232) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 424) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 16,16) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 428) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 432) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 436) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 508) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 16,16) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 512) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 516) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 520) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty

structure Values (s : State) (tag first last : Nat) : Prop where
  tagWord : reg s 3 = BitVec.ofNat 64 tag
  firstWord : reg s 4 = BitVec.ofNat 64 first
  lastWord : reg s 5 = BitVec.ofNat 64 last

theorem unpackStep0 (e : Loaded load a) (j : Site) (p : At a s (unpackOffset j 0))
    (al : s.spAligned = true) (left : s.mem.canRead (s.sp+16) 8 = true)
    (right : s.mem.canRead (s.sp+16+8) 8 = true) :
    Runs a [⟨a.b.entry + BitVec.ofNat 64 (unpackOffset j 0),4,[(.read,s.sp+16,16)]⟩] s (opa94113e3 s) := by
  cases j
  · exact site22 e p al left right
  · exact site40 e p al left right
  · exact site55 e p al left right
  · exact site106 e p al left right
  · exact site127 e p al left right

theorem unpackStep1 (e : Loaded load a) (j : Site) (p : At a s (unpackOffset j 1))
    (al : s.spAligned = true) (left : s.mem.canRead (s.sp+32) 8 = true) :
    Runs a [⟨a.b.entry + BitVec.ofNat 64 (unpackOffset j 1),4,[(.read,s.sp+32,8)]⟩] s (opf94013e5 s) := by
  cases j
  · exact site23 e p al left
  · exact site41 e p al left
  · exact site56 e p al left
  · exact site107 e p al left
  · exact site128 e p al left

theorem unpackStep2 (e : Loaded load a) (j : Site) (p : At a s (unpackOffset j 2)) :
    Runs a [⟨a.b.entry + BitVec.ofNat 64 (unpackOffset j 2),4,[]⟩] s (op8b040284 s) := by
  cases j
  · exact site24 e p
  · exact site42 e p
  · exact site57 e p
  · exact site108 e p
  · exact site129 e p

theorem unpackStep3 (e : Loaded load a) (j : Site) (p : At a s (unpackOffset j 3)) :
    Runs a [⟨a.b.entry + BitVec.ofNat 64 (unpackOffset j 3),4,[]⟩] s (op8b050285 s) := by
  cases j
  · exact site25 e p
  · exact site43 e p
  · exact site58 e p
  · exact site109 e p
  · exact site130 e p

theorem unpack (e : Loaded load a) (j : Site) {i n : Nat} {v : DerNext.Content}
    (c : Ready a s (fieldOffset j) i n) (fields : Parsed os.profile a.b (bytes s.mem) v) :
    ∃ t, Runs a (unpackLog a.b os j) s t ∧ Ready a t (unpackOffset j 4) i n ∧
      Values t v.tag.toNat (i+v.start) (i+v.stop) ∧ Kept s t ∧ bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have h := c.active
  rw [toFields] at h
  have slot0 := (g.slotInside (off := 16) (n := 8) (by decide) (by decide)).2
  have ptr0 : s.sp+16 = a.b.slot os.profile 16 := by
    rw [h.stack]
    exact slotAt a.b os 16
  have val0 : s.mem.read64 (s.sp+16) =
      BitVec.ofNat 64 v.tag.toNat := by
    rw [ptr0,read_word _ _ (subvalid g.stack slot0),fields.tag]
  have slot1 := (g.slotInside (off := 24) (n := 8) (by decide) (by decide)).2
  have ptr1 : s.sp+16+8 = a.b.slot os.profile 24 := by
    rw [h.stack,BitVec.add_assoc]
    exact slotAt a.b os 24
  have val1 : s.mem.read64 (s.sp+16+8) =
      BitVec.ofNat 64 v.start := by
    rw [ptr1,read_word _ _ (subvalid g.stack slot1),fields.first]
  have slot2 := (g.slotInside (off := 32) (n := 8) (by decide) (by decide)).2
  have ptr2 : s.sp+32 = a.b.slot os.profile 32 := by
    rw [h.stack]
    exact slotAt a.b os 32
  have val2 : s.mem.read64 (s.sp+32) =
      BitVec.ofNat 64 v.stop := by
    rw [ptr2,read_word _ _ (subvalid g.stack slot2),fields.last]
  have p0 := h.atPC
  let u1 := opa94113e3 s
  have r0 := unpackStep0 e j p0 (aligned_sp e h.stack)
    (Framed.read e p0.frame _ _ (.inr (.inr (ptr0.symm ▸ slot0))))
    (Framed.read e p0.frame _ _ (.inr (.inr (ptr1.symm ▸ slot1))))
  have p1 : At a u1 (unpackOffset j 1) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc];cases j <;> rfl
  let u2 := opf94013e5 u1
  have r1 := unpackStep1 e j p1 (aligned_sp e h.stack)
    (Framed.read e p0.frame _ _ (.inr (.inr (ptr2.symm ▸ slot2))))
  have p2 : At a u2 (unpackOffset j 2) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc];cases j <;> rfl
  let u3 := op8b040284 u2
  have r2 := unpackStep2 e j p2
  have p3 : At a u3 (unpackOffset j 3) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc];cases j <;> rfl
  let u4 := op8b050285 u3
  have r3 := unpackStep3 e j p3
  have p4 : At a u4 (unpackOffset j 4) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u3.pc + 4 = _
    rw [p3.pc,BitVec.add_assoc];cases j <;> rfl
  have ptr1' : u1.sp+32 = a.b.slot os.profile 32 := ptr2
  have path := r0.append (r1.append (r2.append (r3)))
  simp only [List.cons_append,List.nil_append,ptr0,ptr1'] at path
  have kept : Kept s u4 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨u4,?_,kept.ready c (kept.live h p4 h.stack h.bank),⟨val0,?_,?_⟩,kept,rfl⟩
  · cases j <;> exact path
  · change reg s 20 + s.mem.read64 (s.sp+16+8) = _
    rw [val1,c.pos,BitVec.ofNat_add]
  · change reg s 20 + s.mem.read64 (s.sp+32) = _
    rw [val2,c.pos,BitVec.ofNat_add]

end Quic.CertExts.ARM64
