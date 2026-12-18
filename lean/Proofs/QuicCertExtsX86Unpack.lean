import Proofs.QuicCertExtsX86Gate

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


def unpackOffset : Site → Nat → Nat
  | .wrapper, n => match n with
    | 0 => 107
    | 1 => 112
    | 2 => 117
    | 3 => 122
    | 4 => 125
    | _ => 128
  | .item, n => match n with
    | 0 => 202
    | 1 => 207
    | 2 => 212
    | 3 => 217
    | 4 => 220
    | _ => 223
  | .oid, n => match n with
    | 0 => 282
    | 1 => 287
    | 2 => 292
    | 3 => 297
    | 4 => 300
    | _ => 303
  | .field, n => match n with
    | 0 => 522
    | 1 => 527
    | 2 => 532
    | 3 => 537
    | 4 => 540
    | _ => 543
  | .octets, n => match n with
    | 0 => 631
    | 1 => 636
    | 2 => 641
    | 3 => 646
    | 4 => 649
    | _ => 652

theorem toFields (j : Site) : fieldOffset j = unpackOffset j 0 := by cases j <;> rfl

def unpackLog (b : Buffers) (os : OS) : Site → List Event
  | .wrapper => [⟨b.entry + 107,5,[(.read,b.slot os.profile 16,8)]⟩,
   ⟨b.entry + 112,5,[(.read,b.slot os.profile 24,8)]⟩,
   ⟨b.entry + 117,5,[(.read,b.slot os.profile 32,8)]⟩,
   ⟨b.entry + 122,3,[]⟩,
   ⟨b.entry + 125,3,[]⟩]
  | .item => [⟨b.entry + 202,5,[(.read,b.slot os.profile 16,8)]⟩,
   ⟨b.entry + 207,5,[(.read,b.slot os.profile 24,8)]⟩,
   ⟨b.entry + 212,5,[(.read,b.slot os.profile 32,8)]⟩,
   ⟨b.entry + 217,3,[]⟩,
   ⟨b.entry + 220,3,[]⟩]
  | .oid => [⟨b.entry + 282,5,[(.read,b.slot os.profile 16,8)]⟩,
   ⟨b.entry + 287,5,[(.read,b.slot os.profile 24,8)]⟩,
   ⟨b.entry + 292,5,[(.read,b.slot os.profile 32,8)]⟩,
   ⟨b.entry + 297,3,[]⟩,
   ⟨b.entry + 300,3,[]⟩]
  | .field => [⟨b.entry + 522,5,[(.read,b.slot os.profile 16,8)]⟩,
   ⟨b.entry + 527,5,[(.read,b.slot os.profile 24,8)]⟩,
   ⟨b.entry + 532,5,[(.read,b.slot os.profile 32,8)]⟩,
   ⟨b.entry + 537,3,[]⟩,
   ⟨b.entry + 540,3,[]⟩]
  | .octets => [⟨b.entry + 631,5,[(.read,b.slot os.profile 16,8)]⟩,
   ⟨b.entry + 636,5,[(.read,b.slot os.profile 24,8)]⟩,
   ⟨b.entry + 641,5,[(.read,b.slot os.profile 32,8)]⟩,
   ⟨b.entry + 646,3,[]⟩,
   ⟨b.entry + 649,3,[]⟩]

theorem unpackScope (e : Loaded load a) (j : Site) :
    Scoped os.profile a.b (unpackLog a.b os j) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  cases j
  · refine Scoped.cons (g.observed (d := 107) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 16,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 112) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 24,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 117) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 122) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 125) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 202) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 16,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 207) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 24,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 212) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 217) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 220) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 282) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 16,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 287) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 24,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 292) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 297) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 300) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 522) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 16,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 527) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 24,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 532) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 537) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 540) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 631) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 16,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 636) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 24,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 641) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.slot os.profile 32,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
    refine Scoped.cons (g.observed (d := 646) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 649) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty

structure Values (s : Cpu) (tag first last : Nat) : Prop where
  tagWord : s.regs.rcx = BitVec.ofNat 64 tag
  firstWord : s.regs.r8 = BitVec.ofNat 64 first
  lastWord : s.regs.r9 = BitVec.ofNat 64 last

theorem unpackStep0 (e : Loaded load a) (j : Site) (p : At a s (unpackOffset j 0)) :
    Runs a [⟨s.rip,5,[(.read,s.regs.rsp+48,8)]⟩] s (op488b4c2430 s) := by
  cases j
  · have run := site26 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site48 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site67 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site126 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site151 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run

theorem unpackStep1 (e : Loaded load a) (j : Site) (p : At a s (unpackOffset j 1)) :
    Runs a [⟨s.rip,5,[(.read,s.regs.rsp+56,8)]⟩] s (op4c8b442438 s) := by
  cases j
  · have run := site27 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site49 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site68 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site127 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site152 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run

theorem unpackStep2 (e : Loaded load a) (j : Site) (p : At a s (unpackOffset j 2)) :
    Runs a [⟨s.rip,5,[(.read,s.regs.rsp+64,8)]⟩] s (op4c8b4c2440 s) := by
  cases j
  · have run := site28 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site50 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site69 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site128 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site153 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run

theorem unpackStep3 (e : Loaded load a) (j : Site) (p : At a s (unpackOffset j 3)) :
    Runs a [⟨s.rip,3,[]⟩] s (op4901e8 s) := by
  cases j
  · exact site29 e p
  · exact site51 e p
  · exact site70 e p
  · exact site129 e p
  · exact site154 e p

theorem unpackStep4 (e : Loaded load a) (j : Site) (p : At a s (unpackOffset j 4)) :
    Runs a [⟨s.rip,3,[]⟩] s (op4901e9 s) := by
  cases j
  · exact site30 e p
  · exact site52 e p
  · exact site71 e p
  · exact site130 e p
  · exact site155 e p

theorem unpack (e : Loaded load a) (j : Site) {i n : Nat} {v : DerNext.Content}
    (c : Ready a s (fieldOffset j) i n) (fields : Parsed os.profile a.b (bytes s.mem) v) :
    ∃ t, Runs a (unpackLog a.b os j) s t ∧ Ready a t (unpackOffset j 5) i n ∧
      Values t v.tag.toNat (i+v.start) (i+v.stop) ∧ Kept s t ∧ bytes t.mem = bytes s.mem := by
  have g := e.geometry
  have h := c.active
  rw [toFields] at h
  have slot0 := (g.slotInside (off := 16) (n := 8) (by decide) (by decide)).2
  have ptr0 : s.regs.rsp+48 = a.b.slot os.profile 16 := by
    rw [h.stack]
    exact slotAt a.b os 16
  have val0 : s.mem.readSize .q (s.regs.rsp+48) =
      BitVec.ofNat 64 v.tag.toNat := by
    rw [ptr0,read_word _ _ (subvalid g.stack slot0),fields.tag]
  have slot1 := (g.slotInside (off := 24) (n := 8) (by decide) (by decide)).2
  have ptr1 : s.regs.rsp+56 = a.b.slot os.profile 24 := by
    rw [h.stack]
    exact slotAt a.b os 24
  have val1 : s.mem.readSize .q (s.regs.rsp+56) =
      BitVec.ofNat 64 v.start := by
    rw [ptr1,read_word _ _ (subvalid g.stack slot1),fields.first]
  have slot2 := (g.slotInside (off := 32) (n := 8) (by decide) (by decide)).2
  have ptr2 : s.regs.rsp+64 = a.b.slot os.profile 32 := by
    rw [h.stack]
    exact slotAt a.b os 32
  have val2 : s.mem.readSize .q (s.regs.rsp+64) =
      BitVec.ofNat 64 v.stop := by
    rw [ptr2,read_word _ _ (subvalid g.stack slot2),fields.last]
  have p0 := h.atPC
  let u1 := op488b4c2430 s
  have r0 := unpackStep0 e j p0
  have p1 : At a u1 (unpackOffset j 1) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.rip + 5 = _
    rw [p0.pc,BitVec.add_assoc];cases j <;> rfl
  let u2 := op4c8b442438 u1
  have r1 := unpackStep1 e j p1
  have p2 : At a u2 (unpackOffset j 2) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.rip + 5 = _
    rw [p1.pc,BitVec.add_assoc];cases j <;> rfl
  let u3 := op4c8b4c2440 u2
  have r2 := unpackStep2 e j p2
  have p3 : At a u3 (unpackOffset j 3) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u2.rip + 5 = _
    rw [p2.pc,BitVec.add_assoc];cases j <;> rfl
  let u4 := op4901e8 u3
  have r3 := unpackStep3 e j p3
  have p4 : At a u4 (unpackOffset j 4) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u3.rip + 3 = _
    rw [p3.pc,BitVec.add_assoc];cases j <;> rfl
  let u5 := op4901e9 u4
  have r4 := unpackStep4 e j p4
  have p5 : At a u5 (unpackOffset j 5) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u4.rip + 3 = _
    rw [p4.pc,BitVec.add_assoc];cases j <;> rfl
  have ptr1' : u1.regs.rsp+56 = a.b.slot os.profile 24 := ptr1
  have ptr2' : u2.regs.rsp+64 = a.b.slot os.profile 32 := ptr2
  have path := r0.append (r1.append (r2.append (r3.append (r4))))
  simp only [List.cons_append,List.nil_append,ptr0,ptr1',ptr2',p0.pc,p1.pc,p2.pc,p3.pc,p4.pc] at path
  have kept : Kept s u5 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨u5,?_,kept.ready c (kept.live h p5 h.stack h.bank),⟨val0,?_,?_⟩,kept,rfl⟩
  · cases j <;> exact path
  · change s.mem.readSize .q (s.regs.rsp+56) + s.regs.rbp = _
    rw [val1,c.pos,BitVec.ofNat_add,BitVec.add_comm]
  · change s.mem.readSize .q (s.regs.rsp+64) + s.regs.rbp = _
    rw [val2,c.pos,BitVec.ofNat_add,BitVec.add_comm]

end Quic.CertExts.X86_64
