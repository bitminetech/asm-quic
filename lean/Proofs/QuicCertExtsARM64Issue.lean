import Proofs.QuicCertExtsARM64Prepare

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


def issueOffset : Site → Nat → Nat
  | .wrapper, n => match n with
    | 0 => 68
    | 1 => 72
    | 2 => 76
    | _ => 80
  | .item, n => match n with
    | 0 => 140
    | 1 => 144
    | 2 => 148
    | _ => 152
  | .oid, n => match n with
    | 0 => 200
    | 1 => 204
    | 2 => 208
    | _ => 212
  | .field, n => match n with
    | 0 => 404
    | 1 => 408
    | 2 => 412
    | _ => 416
  | .octets, n => match n with
    | 0 => 488
    | 1 => 492
    | 2 => 496
    | _ => 500

def issueLog (b : Buffers) (os : OS) : Site → List Event
  | .wrapper => [⟨b.entry + 68,4,[]⟩,
   ⟨b.entry + 72,4,[]⟩,
   ⟨b.entry + 76,4,[]⟩,
   ⟨b.entry + 80,4,[]⟩]
  | .item => [⟨b.entry + 140,4,[]⟩,
   ⟨b.entry + 144,4,[]⟩,
   ⟨b.entry + 148,4,[]⟩,
   ⟨b.entry + 152,4,[]⟩]
  | .oid => [⟨b.entry + 200,4,[]⟩,
   ⟨b.entry + 204,4,[]⟩,
   ⟨b.entry + 208,4,[]⟩,
   ⟨b.entry + 212,4,[]⟩]
  | .field => [⟨b.entry + 404,4,[]⟩,
   ⟨b.entry + 408,4,[]⟩,
   ⟨b.entry + 412,4,[]⟩,
   ⟨b.entry + 416,4,[]⟩]
  | .octets => [⟨b.entry + 488,4,[]⟩,
   ⟨b.entry + 492,4,[]⟩,
   ⟨b.entry + 496,4,[]⟩,
   ⟨b.entry + 500,4,[]⟩]

theorem issueScope (e : Loaded load a) (j : Site) :
    Scoped os.profile a.b (issueLog a.b os j) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  cases j
  · refine Scoped.cons (g.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 200) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 204) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 208) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 212) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 404) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 408) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 412) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 416) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 488) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 492) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 496) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 500) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty

theorem toIssue (j : Site) : prepOffset j 2 = issueOffset j 0 := by cases j <;> rfl

structure Issued (a : Invocation os) (s t : State) (j : Site) (i : Nat) (x : Input) : Prop where
  frame : Framed a t
  bank : Bank a (bytes t.mem)
  kept : Kept s t
  staged : Staged a t j i x.data.toList
  delta : ChangedWithin (workStart os.profile a.b) (workStart os.profile a.b+0) (bytes s.mem) (bytes t.mem)

theorem issueStep0 (e : Loaded load a) (j : Site) (p : At a s (issueOffset j 0)) :
    Runs a [⟨a.b.entry + BitVec.ofNat 64 (issueOffset j 0),4,[]⟩] s (opaa1303e0 s) := by
  cases j
  · exact site17 e p
  · exact site35 e p
  · exact site50 e p
  · exact site101 e p
  · exact site122 e p

theorem issueStep1 (e : Loaded load a) (j : Site) (p : At a s (issueOffset j 1)) :
    Runs a [⟨a.b.entry + BitVec.ofNat 64 (issueOffset j 1),4,[]⟩] s (op910003e1 s) := by
  cases j
  · exact site18 e p
  · exact site36 e p
  · exact site51 e p
  · exact site102 e p
  · exact site123 e p

theorem issueStep2 (e : Loaded load a) (j : Site) (p : At a s (issueOffset j 2)) :
    Runs a [⟨a.b.entry + BitVec.ofNat 64 (issueOffset j 2),4,[]⟩] s (op910043e2 s) := by
  cases j
  · exact site19 e p
  · exact site37 e p
  · exact site52 e p
  · exact site103 e p
  · exact site124 e p

def branchDelta : Site → Address
  | .wrapper => -3152
  | .item => -3224
  | .oid => -3284
  | .field => -3488
  | .octets => -3572

def branchToDer (j : Site) (s : State) :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+branchDelta j}

theorem issueCall (e : Loaded load a) (j : Site) (p : At a s (issueOffset j 3)) :
    Runs a [⟨a.b.entry + BitVec.ofNat 64 (issueOffset j 3),4,[]⟩] s (branchToDer j s) ∧
      s.pc+branchDelta j = a.b.derEntry ∧ s.pc+4 = a.b.resume os.profile j := by
  have link : (buffers a).entry = a.b.derEntry + 3072 := by cases os <;> exact e.link.target.symm
  have jump : s.pc+branchDelta j = a.b.derEntry := by
    rw [p.pc,link]
    cases j <;> simp only [issueOffset,branchDelta,BitVec.add_assoc] <;> exact BitVec.add_zero _
  have ret : s.pc+4 = a.b.resume os.profile j := by
    rw [p.pc,BitVec.add_assoc]
    cases os <;> cases j <;> rfl
  refine ⟨?_,jump,ret⟩
  cases j
  · exact site20 e p
  · exact site38 e p
  · exact site53 e p
  · exact site104 e p
  · exact site125 e p

theorem issue (e : Loaded load a) (j : Site) {i n : Nat} {x : Input}
    (h : Ready a s (issueOffset j 0) i n) (args : Arguments os.profile a.b (bytes s.mem) i x.size)
    (w : Window a.b (original a) i x) :
    ∃ t, Runs a (issueLog a.b os j) s t ∧ Issued a s t j i x := by
  have g := e.geometry
  have c := h.active
  have p0 := c.atPC
  let u1 := opaa1303e0 s
  have r0 := issueStep0 e j p0
  have p1 : At a u1 (issueOffset j 1) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc];cases j <;> rfl
  let u2 := op910003e1 u1
  have r1 := issueStep1 e j p1
  have p2 : At a u2 (issueOffset j 2) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc];cases j <;> rfl
  let u3 := op910043e2 u2
  have r2 := issueStep2 e j p2
  have p3 : At a u3 (issueOffset j 3) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u2.pc + 4 = _
    rw [p2.pc,BitVec.add_assoc];cases j <;> rfl
  obtain ⟨r3,jump,ret⟩ := issueCall e j p3
  let t := branchToDer j u3
  have path := r0.append (r1.append (r2.append r3))
  have kept : Kept s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have ptr : s.sp = a.b.stage os.profile := by
    rw [c.stack];cases os <;> exact (BitVec.add_zero _).symm
  have stack : s.sp = a.b.childSP os.profile := by
    rw [c.stack,frame_eq _ os];cases os <;> simp [Buffers.childSP,Quic.DerNext.ARM64.OS.profile,Profile.stack]
  have f : Framed a t := p0.frame
  obtain ⟨off,sz,content⟩ := descRead e w c.bank args
  refine ⟨t,?_,f,c.bank,kept,⟨jump,stack,ret,p0.live,h.base,ptr,congrArg (· + 16) ptr,
    ?_,sz,content,f.text e,fun v n ok => Framed.read e f _ _ (.inr (.inr ok)),
    fun v n ok => Framed.read e f _ _ (.inr (.inl ok)),fun v n ok => Framed.write e f _ _ (.inr ok)⟩,
    ChangedWithin.refl _ _ _⟩
  · simp only [List.cons_append,List.nil_append] at path
    cases j <;> exact path
  · change s.mem.read64 (s.sp+8) = _
    rw [ptr];exact off

end Quic.CertExts.ARM64
