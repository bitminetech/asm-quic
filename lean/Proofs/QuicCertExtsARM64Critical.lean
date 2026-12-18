import Proofs.QuicCertExtsARM64SetFlag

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



open EthLib.Serialization

variable {d : Target} {i tag first last : Nat} {critical : Bool}

def checkSizeLog (b : Buffers) : List Event :=
  [⟨b.entry + 448,4,[]⟩,
   ⟨b.entry + 452,4,[]⟩,
   ⟨b.entry + 456,4,[]⟩]

theorem checkSizeScope (e : Loaded load a) :
    Scoped os.profile a.b (checkSizeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 448) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 452) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 456) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkSize (e : Loaded load a) {n : Nat}
    (c : Pending a s 448 d i false) (vals : Values s tag first (first+n))
    (small : n ≤ 2048) :
    ∃ t, Runs a (checkSizeLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Pending a t (if n ≠ 1 then 728 else 460) d i false ∧ Values t tag first (first+n) := by
  have b := c.ready
  have h := b.active
  have compare : (BitVec.ofNat 64 n ≠ 1#64) ↔ n ≠ 1 :=
    not_congr (natWord (j := 1) (by omega) (by decide))
  have p := h.atPC
  let u113 := opcb0400a9 s
  have r112 := site112 e p
  have p113 : At a u113 452 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u114 := opf100053f u113
  have r113 := site113 e p113
  have p114 : At a u114 456 := by
    refine ⟨?_,p113.live,p113.frame⟩
    change u113.pc + 4 = _
    rw [p113.pc,BitVec.add_assoc]
    rfl
  have q := site114 e p114
  have flag : ConditionHolds .NE u114.pstate = decide (n ≠ 1) := by
    unfold u114 opf100053f
    dsimp only
    rw [different]
    change decide (reg s 5 - reg s 4 ≠ 1#64) = _
    rw [vals.lastWord,vals.firstWord,spanSubtract]
    exact decide_eq_decide.mpr compare
  let dest := a.b.entry + BitVec.ofNat 64 (if n ≠ 1 then 728 else 460)
  let u := {u114 with pc := dest}
  have jump : op54000881 u114 = u := by
    unfold op54000881 u dest
    rw [flag,p114.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r112.append (r113.append (q))
  have live : Live a u (if n ≠ 1 then 728 else 460) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u,path,rfl,⟨⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord⟩,vals.tagWord,vals.firstWord,vals.lastWord⟩

def checkFFLog (b : Buffers) (first : Nat) : List Event :=
  [⟨b.entry + 460,4,[(.read,inputAt b first,1)]⟩,
   ⟨b.entry + 464,4,[]⟩,
   ⟨b.entry + 468,4,[]⟩]

theorem checkFFScope (e : Loaded load a) {first : Nat} (fit : first < a.b.extent) :
    Scoped os.profile a.b (checkFFLog a.b first) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 460) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b first,1) from .inr (.inl (g.windowRead fit))))) ?_
  refine Scoped.cons (g.observed (d := 464) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 468) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkFF (e : Loaded load a) {v : UInt8}
    (c : Pending a s 460 d i false) (vals : Values s tag first last)
    (sample : Sample a.b (original a) first v) :
    ∃ t, Runs a (checkFFLog a.b first) s t ∧ bytes t.mem = bytes s.mem ∧
      Pending a t (if v ≠ 255 then 728 else 472) d i false ∧ Values t tag first last := by
  have b := c.ready
  have h := b.active
  have compare : (v.toBitVec.setWidth 64 ≠ 255#64) ↔ v ≠ 255 := by
    exact (show ∀ x : BitVec 8, (x.setWidth 64 ≠ 255#64) ↔ UInt8.ofBitVec x ≠ 255 by decide +kernel) _
  have p := h.atPC
  have ptr : reg s 19+reg s 4 = inputAt a.b first := by
    rw [b.base,vals.firstWord];rfl
  let u116 := op38646a69 s
  have r115 := site115 e p (by rw [ptr];exact Framed.read e p.frame _ _ (.inr (.inl (e.geometry.windowRead sample.fits))))
  have p116 : At a u116 464 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u117 := opf103fd3f u116
  have r116 := site116 e p116
  have p117 : At a u117 468 := by
    refine ⟨?_,p116.live,p116.frame⟩
    change u116.pc + 4 = _
    rw [p116.pc,BitVec.add_assoc]
    rfl
  have q := site117 e p117
  have flag : ConditionHolds .NE u117.pstate = decide (v ≠ 255) := by
    unfold u117 opf103fd3f
    dsimp only
    rw [different]
    change decide ((s.mem.read8 (reg s 19+reg s 4)).setWidth 64 ≠ 255#64) = _
    rw [ptr,sourceByte e sample h.bank]
    exact decide_eq_decide.mpr compare
  let dest := a.b.entry + BitVec.ofNat 64 (if v ≠ 255 then 728 else 472)
  let u := {u117 with pc := dest}
  have jump : op54000821 u117 = u := by
    unfold op54000821 u dest
    rw [flag,p117.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r115.append (r116.append (q))
  simp only [observe,ptr] at path
  have live : Live a u (if v ≠ 255 then 728 else 472) := ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u,path,rfl,⟨⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit,c.first,c.widthWord,c.packedWord,c.criticalWord⟩,vals.tagWord,vals.firstWord,vals.lastWord⟩

end Quic.CertExts.ARM64
