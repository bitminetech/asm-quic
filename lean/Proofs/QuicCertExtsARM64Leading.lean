import Proofs.QuicCertExtsARM64Identify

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



variable {d : Target} {i start : Nat} {critical : Bool}

theorem byteOffset (b : Buffers) (i j : Nat) :
    inputAt b i + BitVec.ofNat 64 j = inputAt b (i+j) := by
  unfold inputAt;rw [BitVec.ofNat_add,BitVec.add_assoc]

def firstHostLog (b : Buffers) (d : Target) : List Event :=
  [⟨b.entry + 584,4,[]⟩,
   ⟨b.entry + 588,4,[(.read,inputAt b d.pos,1)]⟩,
   ⟨b.entry + 592,4,[]⟩,
   ⟨b.entry + 596,4,[]⟩]

theorem firstHostScope (e : Loaded load a) {d : Target} (fit : d.pos < a.b.extent) :
    Scoped os.profile a.b (firstHostLog a.b d) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 584) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 588) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b d.pos,1) from .inr (.inl (g.windowRead fit))))) ?_
  refine Scoped.cons (g.observed (d := 592) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 596) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem firstHost (e : Loaded load a) {x : UInt8} (c : Posted a s 584 d i start critical)
    (data : Sample a.b (original a) d.pos x) :
    ∃ t, Runs a (firstHostLog a.b d) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if x ≠ 43 then 632 else 600) d i start critical ∧
      reg t 9 = inputAt a.b d.pos := by
  have h := c.ready.active
  have cmp : (x.toBitVec.setWidth 64 ≠ 43#64) ↔ x ≠ 43 := by
    exact (show ∀ v : BitVec 8, (v.setWidth 64 ≠ 43#64) ↔ UInt8.ofBitVec v ≠ 43 by decide +kernel) _
  have p := h.atPC
  let u147 := op8b190269 s
  have r146 := site146 e p
  have p147 : At a u147 588 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have ptr : reg u147 9 = inputAt a.b d.pos := by
    change reg s 19 + reg s 25 = _
    rw [c.ready.base,c.first];rfl
  let u148 := op3940012a u147
  have r147 := site147 e p147 (by rw [ptr];exact Framed.read e p147.frame _ _ (.inr (.inl (e.geometry.windowRead data.fits))))
  have p148 : At a u148 592 := by
    refine ⟨?_,p147.live,p147.frame⟩
    change u147.pc + 4 = _
    rw [p147.pc,BitVec.add_assoc]
    rfl
  let u149 := opf100ad5f u148
  have r148 := site148 e p148
  have p149 : At a u149 596 := by
    refine ⟨?_,p148.live,p148.frame⟩
    change u148.pc + 4 = _
    rw [p148.pc,BitVec.add_assoc]
    rfl
  have q := site149 e p149
  have flag : ConditionHolds .NE u149.pstate = decide (x ≠ 43) := by
    unfold u149 opf100ad5f
    dsimp only
    rw [different]
    change decide ((u147.mem.read8 (reg u147 9)).setWidth 64 ≠ 43#64) = _
    rw [ptr,sourceByte (s := u147) e data h.bank]
    exact decide_eq_decide.mpr cmp
  let dest := a.b.entry + BitVec.ofNat 64 (if x ≠ 43 then 632 else 600)
  let u := {u149 with pc := dest}
  have jump : op54000121 u149 = u := by
    unfold op54000121 u dest
    rw [flag,p149.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r146.append (r147.append (r148.append (q)))
  simp only [observe,ptr] at path
  have live : Live a u (if x ≠ 43 then 632 else 600) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩,ptr⟩

def secondHostLog (b : Buffers) (d : Target) : List Event :=
  [⟨b.entry + 600,4,[(.read,inputAt b (d.pos+1),1)]⟩,
   ⟨b.entry + 604,4,[]⟩,
   ⟨b.entry + 608,4,[]⟩]

theorem secondHostScope (e : Loaded load a) {d : Target} (fit : (d.pos+1) < a.b.extent) :
    Scoped os.profile a.b (secondHostLog a.b d) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 600) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (d.pos+1),1) from .inr (.inl (g.windowRead fit))))) ?_
  refine Scoped.cons (g.observed (d := 604) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 608) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem secondHost (e : Loaded load a) {x : UInt8} (c : Posted a s 600 d i start critical)
    (data : Sample a.b (original a) (d.pos+1) x) (ptr : reg s 9 = inputAt a.b d.pos) :
    ∃ t, Runs a (secondHostLog a.b d) s t ∧ bytes t.mem = bytes s.mem ∧
      Posted a t (if x ≠ 6 then 632 else 612) d i start critical := by
  have h := c.ready.active
  have cmp : (x.toBitVec.setWidth 64 ≠ 6#64) ↔ x ≠ 6 := by
    exact (show ∀ v : BitVec 8, (v.setWidth 64 ≠ 6#64) ↔ UInt8.ofBitVec v ≠ 6 by decide +kernel) _
  have p := h.atPC
  have off : inputAt a.b d.pos + 1 = inputAt a.b (d.pos+1) := byteOffset _ _ 1
  let u151 := op3940052a s
  have r150 := site150 e p (by rw [ptr,off];exact Framed.read e p.frame _ _ (.inr (.inl (e.geometry.windowRead data.fits))))
  have p151 : At a u151 604 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u152 := opf100195f u151
  have r151 := site151 e p151
  have p152 : At a u152 608 := by
    refine ⟨?_,p151.live,p151.frame⟩
    change u151.pc + 4 = _
    rw [p151.pc,BitVec.add_assoc]
    rfl
  have q := site152 e p152
  have flag : ConditionHolds .NE u152.pstate = decide (x ≠ 6) := by
    unfold u152 opf100195f
    dsimp only
    rw [different]
    change decide ((s.mem.read8 (reg s 9+1)).setWidth 64 ≠ 6#64) = _
    rw [ptr,off,sourceByte (s := s) e data h.bank]
    exact decide_eq_decide.mpr cmp
  let dest := a.b.entry + BitVec.ofNat 64 (if x ≠ 6 then 632 else 612)
  let u := {u152 with pc := dest}
  have jump : op540000c1 u152 = u := by
    unfold op540000c1 u dest
    rw [flag,p152.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r150.append (r151.append (q))
  simp only [observe,ptr,off] at path
  have live : Live a u (if x ≠ 6 then 632 else 612) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u,path,rfl,⟨⟨live,c.ready.base,c.ready.pos,c.ready.stop,c.ready.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord,c.lo,c.hi⟩⟩

end Quic.CertExts.ARM64
