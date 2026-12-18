import Proofs.QuicCertExtsARM64Held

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


def prepOffset : Site → Nat → Nat
  | .wrapper, n => match n with
    | 0 => 60
    | 1 => 64
    | _ => 68
  | .item, n => match n with
    | 0 => 132
    | 1 => 136
    | _ => 140
  | .oid, n => match n with
    | 0 => 192
    | 1 => 196
    | _ => 200
  | .field, n => match n with
    | 0 => 396
    | 1 => 400
    | _ => 404
  | .octets, n => match n with
    | 0 => 480
    | 1 => 484
    | _ => 488

def limitReg : Site → BitVec 5
  | .wrapper => 21
  | .item => 21
  | .oid => 22
  | .field => 22
  | .octets => 22

def prepLog (b : Buffers) (os : OS) : Site → List Event
  | .wrapper => [⟨b.entry + 60,4,[]⟩,
   ⟨b.entry + 64,4,[(.write,b.stage os.profile,16)]⟩]
  | .item => [⟨b.entry + 132,4,[]⟩,
   ⟨b.entry + 136,4,[(.write,b.stage os.profile,16)]⟩]
  | .oid => [⟨b.entry + 192,4,[]⟩,
   ⟨b.entry + 196,4,[(.write,b.stage os.profile,16)]⟩]
  | .field => [⟨b.entry + 396,4,[]⟩,
   ⟨b.entry + 400,4,[(.write,b.stage os.profile,16)]⟩]
  | .octets => [⟨b.entry + 480,4,[]⟩,
   ⟨b.entry + 484,4,[(.write,b.stage os.profile,16)]⟩]

theorem prepScope (e : Loaded load a) (j : Site) :
    Scoped os.profile a.b (prepLog a.b os j) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  have first := (g.slotInside (off := 0) (n := 16) (by decide) (by decide)).1
  simp [Buffers.slot] at first
  cases j
  · refine Scoped.cons (g.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.stage os.profile,16) from .inr first))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.stage os.profile,16) from .inr first))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 196) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.stage os.profile,16) from .inr first))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 396) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 400) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.stage os.profile,16) from .inr first))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 480) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 484) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.stage os.profile,16) from .inr first))) ?_
    exact Scoped.empty

def prepFirst (j : Site) (s : State) :=
  {s with regs := s.regs.write 9 (reg s (limitReg j) - reg s 20), pc := s.pc+4}

theorem prepStep0 (e : Loaded load a) (j : Site) (p : At a s (prepOffset j 0)) :
    Runs a [⟨a.b.entry + BitVec.ofNat 64 (prepOffset j 0),4,[]⟩] s (prepFirst j s) := by
  cases j
  · exact site15 e p
  · exact site33 e p
  · exact site48 e p
  · exact site99 e p
  · exact site120 e p

theorem prepStep1 (e : Loaded load a) (j : Site) (p : At a s (prepOffset j 1))
    (aligned : s.spAligned = true) (a0 : s.mem.canWrite s.sp 8 = true)
    (a1 : s.mem.canWrite (s.sp+8) 8 = true) :
    Runs a [⟨a.b.entry + BitVec.ofNat 64 (prepOffset j 1),4,[(.write,s.sp,16)]⟩] s (opa90053e9 s) := by
  cases j
  · exact site16 e p aligned a0 a1
  · exact site34 e p aligned a0 a1
  · exact site49 e p aligned a0 a1
  · exact site100 e p aligned a0 a1
  · exact site121 e p aligned a0 a1


theorem prepare (e : Loaded load a) (j : Site) {i n : Nat} {x : Input}
    (c : Ready a s (prepOffset j 0) i n) (limit : reg s (limitReg j) = BitVec.ofNat 64 (i+x.size)) :
    ∃ t, Runs a (prepLog a.b os j) s t ∧ Prepared a s t (prepOffset j 2) i x.size := by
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
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];cases j <;> rfl
  let u2 := opa90053e9 u1
  have ptr : u1.sp = a.b.stage os.profile := by
    change s.sp = _
    rw [h.stack];cases os <;> exact (BitVec.add_zero _).symm
  have ptr8 : u1.sp+8 = a.b.slot os.profile 8 := by rw [ptr];rfl
  have r1 := prepStep1 e j p1 (aligned_sp e h.stack) (Framed.write e p1.frame _ _ (.inr (ptr.symm ▸ b0)))
    (Framed.write e p1.frame _ _ (.inr (ptr8.symm ▸ b1)))
  have val : reg u1 9 = BitVec.ofNat 64 x.size := by
    change reg s (limitReg j) - reg s 20 = _
    rw [limit,c.pos,spanSubtract]
  let mid := {u1 with mem := u1.mem.write64 (a.b.stage os.profile) (BitVec.ofNat 64 x.size)}
  obtain ⟨f1,m1⟩ := store_at e p1.frame (t := mid) (w := BitVec.ofNat 64 x.size) (.inr b0) rfl
  have cursor : reg u1 20 = BitVec.ofNat 64 i := c.pos
  obtain ⟨f2,m2⟩ := store_at e f1 (t := u2) (w := BitVec.ofNat 64 i) (.inr b1)
    (by unfold u2 opa90053e9 mid;rw [ptr8,ptr,val,cursor])
  have p2 : At a u2 (prepOffset j 2) := by
    refine ⟨?_,p.live,f2⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc];cases j <;> rfl
  have path := r0.append (r1)
  simp only [List.cons_append,List.nil_append,ptr,ptr8] at path
  have eq : bytes u2.mem = descriptor os.profile a.b (bytes s.mem) i x.size := by
    rw [m2,m1];rfl
  obtain ⟨work,args⟩ := descriptorOk g (bytes s.mem) i x.size
  rw [←eq] at work args
  have kept : Kept s u2 := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨u2,?_,kept.live h p2 h.stack (bank_update e h.bank work.localChange),kept,args,eq⟩
  cases j <;> exact path

end Quic.CertExts.ARM64
