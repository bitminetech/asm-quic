import Proofs.QuicCertExtsX86Held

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


def prepOffset : Site → Nat → Nat
  | .wrapper, n => match n with
    | 0 => 64
    | 1 => 67
    | 2 => 70
    | 3 => 75
    | _ => 80
  | .item, n => match n with
    | 0 => 159
    | 1 => 162
    | 2 => 165
    | 3 => 170
    | _ => 175
  | .oid, n => match n with
    | 0 => 239
    | 1 => 242
    | 2 => 245
    | 3 => 250
    | _ => 255
  | .field, n => match n with
    | 0 => 479
    | 1 => 482
    | 2 => 485
    | 3 => 490
    | _ => 495
  | .octets, n => match n with
    | 0 => 588
    | 1 => 591
    | 2 => 594
    | 3 => 599
    | _ => 604

def limitReg : Site → GPR
  | .wrapper => .r12
  | .item => .r12
  | .oid => .r13
  | .field => .r13
  | .octets => .r13

def prepLog (b : Buffers) (os : OS) : Site → List Event
  | .wrapper => [⟨b.entry + 64,3,[]⟩,
   ⟨b.entry + 67,3,[]⟩,
   ⟨b.entry + 70,5,[(.write,b.stage os.profile,8)]⟩,
   ⟨b.entry + 75,5,[(.write,b.slot os.profile 8,8)]⟩]
  | .item => [⟨b.entry + 159,3,[]⟩,
   ⟨b.entry + 162,3,[]⟩,
   ⟨b.entry + 165,5,[(.write,b.stage os.profile,8)]⟩,
   ⟨b.entry + 170,5,[(.write,b.slot os.profile 8,8)]⟩]
  | .oid => [⟨b.entry + 239,3,[]⟩,
   ⟨b.entry + 242,3,[]⟩,
   ⟨b.entry + 245,5,[(.write,b.stage os.profile,8)]⟩,
   ⟨b.entry + 250,5,[(.write,b.slot os.profile 8,8)]⟩]
  | .field => [⟨b.entry + 479,3,[]⟩,
   ⟨b.entry + 482,3,[]⟩,
   ⟨b.entry + 485,5,[(.write,b.stage os.profile,8)]⟩,
   ⟨b.entry + 490,5,[(.write,b.slot os.profile 8,8)]⟩]
  | .octets => [⟨b.entry + 588,3,[]⟩,
   ⟨b.entry + 591,3,[]⟩,
   ⟨b.entry + 594,5,[(.write,b.stage os.profile,8)]⟩,
   ⟨b.entry + 599,5,[(.write,b.slot os.profile 8,8)]⟩]

theorem prepScope (e : Loaded load a) (j : Site) :
    Scoped os.profile a.b (prepLog a.b os j) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  have first := (g.slotInside (off := 0) (n := 8) (by decide) (by decide)).1
  simp [Buffers.slot] at first
  cases j
  · refine Scoped.cons (g.observed (d := 64) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 67) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 70) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.stage os.profile,8) from .inr first))) ?_
    refine Scoped.cons (g.observed (d := 75) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 8,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 159) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 162) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 165) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.stage os.profile,8) from .inr first))) ?_
    refine Scoped.cons (g.observed (d := 170) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 8,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 239) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 242) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 245) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.stage os.profile,8) from .inr first))) ?_
    refine Scoped.cons (g.observed (d := 250) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 8,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 479) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 482) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 485) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.stage os.profile,8) from .inr first))) ?_
    refine Scoped.cons (g.observed (d := 490) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 8,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 588) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 591) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 594) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.stage os.profile,8) from .inr first))) ?_
    refine Scoped.cons (g.observed (d := 599) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 8,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
    exact Scoped.empty

def prepFirst (j : Site) (s : Cpu) :=
  {s with regs := {s.regs with rax := s.regs.get (limitReg j)}, rip := s.rip+3}

theorem prepStep0 (e : Loaded load a) (j : Site) (p : At a s (prepOffset j 0)) :
    Runs a [⟨s.rip,3,[]⟩] s (prepFirst j s) := by
  cases j
  · exact site16 e p
  · exact site38 e p
  · exact site57 e p
  · exact site116 e p
  · exact site141 e p

theorem prepStep1 (e : Loaded load a) (j : Site) (p : At a s (prepOffset j 1)) :
    Runs a [⟨s.rip,3,[]⟩] s (op4829e8 s) := by
  cases j
  · exact site17 e p
  · exact site39 e p
  · exact site58 e p
  · exact site117 e p
  · exact site142 e p

theorem prepStep2 (e : Loaded load a) (j : Site) (p : At a s (prepOffset j 2)) :
    Runs a [⟨s.rip,5,[(.write,s.regs.rsp+32,8)]⟩] s (op4889442420 s) := by
  cases j
  · have run := site18 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site40 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site59 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site118 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site143 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run

theorem prepStep3 (e : Loaded load a) (j : Site) (p : At a s (prepOffset j 3)) :
    Runs a [⟨s.rip,5,[(.write,s.regs.rsp+40,8)]⟩] s (op48896c2428 s) := by
  cases j
  · have run := site19 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site41 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site60 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site119 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run
  · have run := site144 e p
    simp only [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
      show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _] at run
    exact run


theorem prepare (e : Loaded load a) (j : Site) {i n : Nat} {x : Input}
    (c : Ready a s (prepOffset j 0) i n) (limit : s.regs.get (limitReg j) = BitVec.ofNat 64 (i+x.size)) :
    ∃ t, Runs a (prepLog a.b os j) s t ∧ Prepared a s t (prepOffset j 4) i x.size := by
  have g := e.geometry
  have h := c.active
  have b0 := (g.slotInside (off := 0) (n := 8) (by decide) (by decide)).1
  simp [Buffers.slot] at b0
  have b1 := (g.slotInside (off := 8) (n := 8) (by decide) (by decide)).1
  have p := h.atPC
  let u1 := prepFirst j s
  have r0 := prepStep0 e j p
  have p1 : At a u1 (prepOffset j 1) := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc];cases j <;> rfl
  let u2 := op4829e8 u1
  have r1 := prepStep1 e j p1
  have p2 : At a u2 (prepOffset j 2) := by
    refine ⟨?_,p.live,p.frame⟩
    change u1.rip + 3 = _
    rw [p1.pc,BitVec.add_assoc];cases j <;> rfl
  let u3 := op4889442420 u2
  have r2 := prepStep2 e j p2
  have ptr : u2.regs.rsp + 32 = a.b.stage os.profile := by
    have z := slotAt a.b os 0
    have z' : frameBase a.b + 32 = a.b.stage os.profile := by simpa [Buffers.slot] using z
    change s.regs.rsp+32 = _
    rw [h.stack,z']
  have val : u2.regs.rax = BitVec.ofNat 64 x.size := by
    change s.regs.get (limitReg j) - s.regs.rbp = _
    rw [limit,c.pos,spanSubtract]
  obtain ⟨f1,m1⟩ := store_at e p2.frame (t := u3) (w := BitVec.ofNat 64 x.size) (.inr b0)
    (by unfold u3 op4889442420;rw [ptr,val])
  have p3 : At a u3 (prepOffset j 3) := by
    refine ⟨?_,p.live,f1⟩
    change u2.rip + 5 = _
    rw [p2.pc,BitVec.add_assoc];cases j <;> rfl
  let u4 := op48896c2428 u3
  have r3 := prepStep3 e j p3
  have ptr8 : u3.regs.rsp+40 = a.b.slot os.profile 8 := by
    change s.regs.rsp+40 = _
    rw [h.stack];exact slotAt a.b os 8
  have cursor : u3.regs.rbp = BitVec.ofNat 64 i := c.pos
  obtain ⟨f2,m2⟩ := store_at e p3.frame (t := u4) (w := BitVec.ofNat 64 i) (.inr b1)
    (by unfold u4 op48896c2428;rw [ptr8,cursor])
  have p4 : At a u4 (prepOffset j 4) := by
    refine ⟨?_,p.live,f2⟩
    change u3.rip + 5 = _
    rw [p3.pc,BitVec.add_assoc];cases j <;> rfl
  have path := r0.append (r1.append (r2.append (r3)))
  simp only [List.cons_append,List.nil_append,ptr,ptr8,p.pc,p1.pc,p2.pc,p3.pc] at path
  have eq : bytes u4.mem = descriptor os.profile a.b (bytes s.mem) i x.size := by
    rw [m2,m1];rfl
  obtain ⟨work,args⟩ := descriptorOk g (bytes s.mem) i x.size
  rw [←eq] at work args
  have kept : Kept s u4 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨u4,?_,kept.live h p4 h.stack (bank_update e h.bank work.localChange),kept,args,eq⟩
  cases j <;> exact path

end Quic.CertExts.X86_64
