import Proofs.QuicCertExtsX86Prepare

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


def issueOffset : Site → Nat → Nat
  | .wrapper, n => match n with
    | 0 => 80
    | 1 => 83
    | 2 => 88
    | _ => 93
  | .item, n => match n with
    | 0 => 175
    | 1 => 178
    | 2 => 183
    | _ => 188
  | .oid, n => match n with
    | 0 => 255
    | 1 => 258
    | 2 => 263
    | _ => 268
  | .field, n => match n with
    | 0 => 495
    | 1 => 498
    | 2 => 503
    | _ => 508
  | .octets, n => match n with
    | 0 => 604
    | 1 => 607
    | 2 => 612
    | _ => 617

def issueLog (b : Buffers) (os : OS) : Site → List Event
  | .wrapper => [⟨b.entry + 80,3,[]⟩,
   ⟨b.entry + 83,5,[]⟩,
   ⟨b.entry + 88,5,[]⟩,
   ⟨b.entry + 93,5,[(.write,frameBase b - 8,8)]⟩]
  | .item => [⟨b.entry + 175,3,[]⟩,
   ⟨b.entry + 178,5,[]⟩,
   ⟨b.entry + 183,5,[]⟩,
   ⟨b.entry + 188,5,[(.write,frameBase b - 8,8)]⟩]
  | .oid => [⟨b.entry + 255,3,[]⟩,
   ⟨b.entry + 258,5,[]⟩,
   ⟨b.entry + 263,5,[]⟩,
   ⟨b.entry + 268,5,[(.write,frameBase b - 8,8)]⟩]
  | .field => [⟨b.entry + 495,3,[]⟩,
   ⟨b.entry + 498,5,[]⟩,
   ⟨b.entry + 503,5,[]⟩,
   ⟨b.entry + 508,5,[(.write,frameBase b - 8,8)]⟩]
  | .octets => [⟨b.entry + 604,3,[]⟩,
   ⟨b.entry + 607,5,[]⟩,
   ⟨b.entry + 612,5,[]⟩,
   ⟨b.entry + 617,5,[(.write,frameBase b - 8,8)]⟩]

theorem issueScope (e : Loaded load a) (j : Site) :
    Scoped os.profile a.b (issueLog a.b os j) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  have slot := (returnCell (a := a) g).1
  cases j
  · refine Scoped.cons (g.observed (d := 80) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 83) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 88) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 93) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b - 8,8) from .inr slot))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 175) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 178) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 183) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 188) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b - 8,8) from .inr slot))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 255) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 258) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 263) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 268) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b - 8,8) from .inr slot))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 495) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 498) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 503) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 508) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b - 8,8) from .inr slot))) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 604) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 607) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 612) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 617) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b - 8,8) from .inr slot))) ?_
    exact Scoped.empty

theorem toIssue (j : Site) : prepOffset j 4 = issueOffset j 0 := by cases j <;> rfl

structure Issued (a : Invocation os) (s t : Cpu) (j : Site) (i : Nat) (x : Input) : Prop where
  frame : Framed a t
  bank : Bank a (bytes t.mem)
  kept : Kept s t
  staged : Staged a t j i x.data.toList
  delta : ChangedWithin (workStart os.profile a.b) (workStart os.profile a.b+8) (bytes s.mem) (bytes t.mem)

theorem issueStep0 (e : Loaded load a) (j : Site) (p : At a s (issueOffset j 0)) :
    Runs a [⟨s.rip,3,[]⟩] s (op4889df s) := by
  cases j
  · exact site20 e p
  · exact site42 e p
  · exact site61 e p
  · exact site120 e p
  · exact site145 e p

theorem issueStep1 (e : Loaded load a) (j : Site) (p : At a s (issueOffset j 1)) :
    Runs a [⟨s.rip,5,[]⟩] s (op488d742420 s) := by
  cases j
  · exact site21 e p
  · exact site43 e p
  · exact site62 e p
  · exact site121 e p
  · exact site146 e p

theorem issueStep2 (e : Loaded load a) (j : Site) (p : At a s (issueOffset j 2)) :
    Runs a [⟨s.rip,5,[]⟩] s (op488d542430 s) := by
  cases j
  · exact site22 e p
  · exact site44 e p
  · exact site63 e p
  · exact site122 e p
  · exact site147 e p

def branchDelta : Site → Address
  | .wrapper => -3170
  | .item => -3265
  | .oid => -3345
  | .field => -3585
  | .octets => -3694

def branchToDer (j : Site) (s : Cpu) :=
  {s with regs := {s.regs with rsp := s.regs.rsp-8}, mem := s.mem.writeSize .q (s.regs.rsp-8) (s.rip+5),rip := s.rip+5+branchDelta j}

theorem issueCall (e : Loaded load a) (j : Site) (p : At a s (issueOffset j 3)) :
    Runs a [⟨s.rip,5,[(.write,s.regs.rsp-8,8)]⟩] s (branchToDer j s) ∧
      s.rip+5+branchDelta j = a.b.derEntry ∧ s.rip+5 = a.b.resume os.profile j := by
  have link : (buffers a).entry = a.b.derEntry + 3072 := by cases os <;> exact e.link.target.symm
  have jump : s.rip+5+branchDelta j = a.b.derEntry := by
    rw [p.pc,link]
    cases j <;> simp only [issueOffset,branchDelta,BitVec.add_assoc] <;> exact BitVec.add_zero _
  have ret : s.rip+5 = a.b.resume os.profile j := by
    rw [p.pc,BitVec.add_assoc]
    cases os <;> cases j <;> rfl
  refine ⟨?_,jump,ret⟩
  have canon : canonical a.b.derEntry = true := by
    have z := parserCanonical e 0 (by decide)
    simpa [DerNext.address] using z
  have canon' : canonical (s.rip+5+branchDelta j) = true := by rw [jump];exact canon
  cases j
  · exact site23 e p canon'
  · exact site45 e p canon'
  · exact site64 e p canon'
  · exact site123 e p canon'
  · exact site148 e p canon'

theorem issue (e : Loaded load a) (j : Site) {i n : Nat} {x : Input}
    (h : Ready a s (issueOffset j 0) i n) (args : Arguments os.profile a.b (bytes s.mem) i x.size)
    (w : Window a.b (original a) i x) :
    ∃ t, Runs a (issueLog a.b os j) s t ∧ Issued a s t j i x := by
  have g := e.geometry
  have c := h.active
  have p0 := c.atPC
  let u1 := op4889df s
  have r0 := issueStep0 e j p0
  have p1 : At a u1 (issueOffset j 1) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.rip + 3 = _
    rw [p0.pc,BitVec.add_assoc];cases j <;> rfl
  let u2 := op488d742420 u1
  have r1 := issueStep1 e j p1
  have p2 : At a u2 (issueOffset j 2) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.rip + 5 = _
    rw [p1.pc,BitVec.add_assoc];cases j <;> rfl
  let u3 := op488d542430 u2
  have r2 := issueStep2 e j p2
  have p3 : At a u3 (issueOffset j 3) := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u2.rip + 5 = _
    rw [p2.pc,BitVec.add_assoc];cases j <;> rfl
  obtain ⟨r3,jump,ret⟩ := issueCall e j p3
  let t := branchToDer j u3
  have path := r0.append (r1.append (r2.append r3))
  have kept : Kept s t := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have sp : u3.regs.rsp = frameBase a.b := c.stack
  obtain ⟨slot,atStart,before⟩ := returnCell (a := a) g
  have mem : t.mem = s.mem.writeSize .q (frameBase a.b - 8) (a.b.resume os.profile j) := by
    change u3.mem.writeSize .q (u3.regs.rsp-8) (u3.rip+5) = _
    rw [sp,ret]
    rfl
  obtain ⟨f,eq⟩ := store_at e p0.frame (.inr slot) mem
  have delta : ChangedWithin (workStart os.profile a.b) (workStart os.profile a.b+8)
      (bytes s.mem) (bytes t.mem) := by
    rw [eq]
    exact ChangedWithin.store _ _ (Nat.le_of_eq atStart.symm) (by omega)
  have change : Work os.profile a.b (bytes s.mem) (bytes t.mem) := by
    intro k diff
    have := delta k diff
    omega
  have bank := bank_update e c.bank change.localChange
  have after : Arguments os.profile a.b (bytes t.mem) i x.size := by
    have at8 := g.stageOffset (off := 8) (by decide)
    exact ⟨(delta.word (.inr (by omega))).trans args.size,(delta.word (.inr (by omega))).trans args.offset⟩
  obtain ⟨off,sz,content⟩ := descRead e w bank after
  have base : s.regs.rsp + 32 = a.b.stage os.profile := by
    rw [c.stack];cases os <;> rfl
  have dest : s.regs.rsp + 48 = a.b.slot os.profile 16 := by
    rw [c.stack];exact slotAt a.b os 16
  refine ⟨t,?_,f,bank,kept,⟨jump,?_,?_,p3.live,h.base,base,dest,?_,sz,content,f.text e⟩,delta⟩
  · simp only [List.cons_append,List.nil_append,p0.pc,p1.pc,p2.pc,p3.pc,sp] at path
    cases j <;> exact path
  · change u3.regs.rsp - 8 = _
    rw [sp,frame_eq _ os];cases os <;> rfl
  · change t.mem.readSize .q (u3.regs.rsp - 8) = _
    rw [sp,read_word _ _ (subvalid g.scratch slot),eq,wordWritten]
  · change t.mem.readSize .q (s.regs.rsp+32+8) = _
    rw [base];exact off

end Quic.CertExts.X86_64
