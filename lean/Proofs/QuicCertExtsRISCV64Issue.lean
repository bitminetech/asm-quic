import Proofs.QuicCertExtsRISCV64Prepare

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


def issueOffset : Site → Nat → Nat
  | .wrapper, n => match n with
    | 0 => 62
    | 1 => 64
    | 2 => 66
    | _ => 68
  | .item, n => match n with
    | 0 => 112
    | 1 => 114
    | 2 => 116
    | _ => 118
  | .oid, n => match n with
    | 0 => 156
    | 1 => 158
    | 2 => 160
    | _ => 162
  | .field, n => match n with
    | 0 => 312
    | 1 => 314
    | 2 => 316
    | _ => 318
  | .octets, n => match n with
    | 0 => 376
    | 1 => 378
    | 2 => 380
    | _ => 382

def issueLog (b : Buffers) : Site → List Event
  | .wrapper => [⟨b.entry + 62,2,[]⟩,
   ⟨b.entry + 64,4,[]⟩,
   ⟨b.entry + 66,2,[]⟩,
   ⟨b.entry + 68,4,[]⟩]
  | .item => [⟨b.entry + 112,4,[]⟩,
   ⟨b.entry + 114,2,[]⟩,
   ⟨b.entry + 116,4,[]⟩,
   ⟨b.entry + 118,4,[]⟩]
  | .oid => [⟨b.entry + 156,4,[]⟩,
   ⟨b.entry + 158,2,[]⟩,
   ⟨b.entry + 160,4,[]⟩,
   ⟨b.entry + 162,4,[]⟩]
  | .field => [⟨b.entry + 312,4,[]⟩,
   ⟨b.entry + 314,2,[]⟩,
   ⟨b.entry + 316,4,[]⟩,
   ⟨b.entry + 318,4,[]⟩]
  | .octets => [⟨b.entry + 376,4,[]⟩,
   ⟨b.entry + 378,2,[]⟩,
   ⟨b.entry + 380,4,[]⟩,
   ⟨b.entry + 382,4,[]⟩]

theorem issueScope (e : Loaded load a) (j : Site) :
    Scoped .linuxRV a.b (issueLog a.b j) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  cases j
  · refine Scoped.cons (g.observed (d := 62) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 66) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 114) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 118) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 158) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 162) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 312) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 314) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 316) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 318) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  · refine Scoped.cons (g.observed (d := 376) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 378) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 380) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (d := 382) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
    exact Scoped.empty

theorem toIssue (j : Site) : prepOffset j 3 = issueOffset j 0 := by cases j <;> rfl

structure Issued (a : Invocation) (s t : RAMMachine) (j : Site) (i : Nat) (x : Input) : Prop where
  frame : Framed a t
  bank : Bank a (bytes a t)
  kept : Kept s t
  staged : Staged a t j i x.data.toList
  delta : ChangedWithin (workStart .linuxRV a.b) (workStart .linuxRV a.b+0) (bytes a s) (bytes a t)

def branchDelta : Site → BitVec 21
  | .wrapper => -2724
  | .item => -2774
  | .oid => -2818
  | .field => -2974
  | .octets => -3038


theorem issue (e : Loaded load a) (j : Site) {i n : Nat} {x : Input}
    (h : Ready a s (issueOffset j 0) i n) (args : Arguments .linuxRV a.b (bytes a s) i x.size)
    (w : Window a.b (original a) i x) :
    ∃ t, Runs a (issueLog a.b j) s t ∧ Issued a s t j i x := by
  have g := e.geometry
  have c := h.active
  have p0 : At (a := a) load s (issueOffset j 0) := ⟨by rw [←e.entry];exact c.pc,c.frame.1⟩
  obtain ⟨r0,p⟩ := one_add e p0 (by cases j <;> decide) (lhs := 0) (rhs := 9) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl h.base (by cases j <;> rfl)
  rw [BitVec.zero_add] at r0 p
  let u := regStep load.actualEntry (issueOffset j 0) s 10 a.b.base
  have p1 : At (a := a) load u (issueOffset j 1) := by cases j <;> exact p
  have sp1 : HasWord u 2 (frameBase a.b) := c.stack.regKeep (by decide)
  obtain ⟨r1,q⟩ := one_addi e p1 (by cases j <;> decide) (src := 2) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp1 112 (by cases j <;> rfl)
  let v := regStep load.actualEntry (issueOffset j 1) u 11 (a.b.stage .linuxRV)
  have p2 : At (a := a) load v (issueOffset j 2) := by cases j <;> exact q
  have sp2 : HasWord v 2 (frameBase a.b) := sp1.regKeep (by decide)
  obtain ⟨r2,z⟩ := one_addi e p2 (by cases j <;> decide) (src := 2) (dst := 12)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ sp2 128 (by cases j <;> rfl)
  have dest : frameBase a.b + sign_extend (m := 64) (128 : BitVec 12) = a.b.slot .linuxRV 16 :=
    slotAt a.b 16
  rw [dest] at r2 z
  let y := regStep load.actualEntry (issueOffset j 2) v 12 (a.b.slot .linuxRV 16)
  have p3 : At (a := a) load y (issueOffset j 3) := by cases j <;> exact z
  have target : (buffers a).entry + BitVec.ofNat 64 (issueOffset j 3) +
      sign_extend (m := 64) (branchDelta j) = a.b.derEntry := by
    have link : (buffers a).entry = a.b.derEntry + 2656 := e.link.target.symm
    rw [link,BitVec.add_assoc,BitVec.add_assoc]
    cases j <;> exact BitVec.add_zero _
  obtain ⟨r3,pc,frame,link⟩ := one_call e p3 (by cases j <;> decide) (by cases j <;> rfl)
    (branchDelta j) (by cases j <;> rfl) _ target (e.aligned (a.b.parser .linuxRV) (by simp [Buffers.images]))
  let t := callStep load.actualEntry (issueOffset j 3) a.b.derEntry y
  have after : Framed a t := c.frame.mem frame rfl
  have kept : Kept s t := by
    constructor <;> intro value hz <;> exact
      (((hz.regKeep (dst := 10) (by decide)).regKeep (dst := 11) (by decide)).regKeep
        (dst := 12) (by decide)).callKeep (by decide)
  have first : HasWord u 10 a.b.base := word_set (validReg _ (by decide)) _
  have second : HasWord v 11 (a.b.stage .linuxRV) := word_set (validReg _ (by decide)) _
  have third : HasWord y 12 (a.b.slot .linuxRV 16) := word_set (validReg _ (by decide)) _
  have span : HasWord t 10 a.b.base :=
    ((first.regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  have cnt : HasWord t 11 (a.b.stage .linuxRV) := (second.regKeep (by decide)).callKeep (by decide)
  have dst : HasWord t 12 (a.b.slot .linuxRV 16) := third.callKeep (by decide)
  obtain ⟨off,sz,content⟩ := descRead e w c.bank args
  refine ⟨t,?_,after,c.bank,kept,⟨pc,?_,?_,frame.platform,span,cnt,dst,off,sz,content⟩,ChangedWithin.refl _ _ _⟩
  · have path := r0.append (r1.append (r2.append r3))
    cases j <;> simp only [observe,e.width,List.cons_append,List.nil_append,issueOffset] at path <;>
      unfold issueLog <;> rw [e.link.current] <;> exact path
  · have eq : a.b.childSP .linuxRV = frameBase a.b := by
      simp [Buffers.childSP,Quic.Put24.Contract.Profile.stack,frame_eq]
    rw [eq];exact kept.sp _ c.stack
  · cases j <;> exact link

end Quic.CertExts.RISCV64
