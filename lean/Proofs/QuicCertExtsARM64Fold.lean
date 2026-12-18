import Proofs.QuicCertExtsARM64Bits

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


private theorem comparisonCarry (a b : Address) :
    (AddWithCarry64 a (~~~b) true).2.c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem lessWord (a b : Address) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  change (!(AddWithCarry64 a (~~~b) true).2.c) = _
  rw [comparisonCarry]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq];omega

variable {pos width stop n cursor : Nat} {prev v : UInt8} {acc : Address}

def foldLog (b : Buffers) : List Event :=
  [⟨b.entry + 288,4,[]⟩,
   ⟨b.entry + 292,4,[]⟩,
   ⟨b.entry + 296,4,[]⟩,
   ⟨b.entry + 300,4,[]⟩,
   ⟨b.entry + 304,4,[]⟩,
   ⟨b.entry + 308,4,[]⟩]

theorem foldScope (e : Loaded load a) :
    Scoped os.profile a.b (foldLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 288) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 292) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 296) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 300) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 304) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 308) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem foldByte (e : Loaded load a) (c : Fetched a s 288 pos width stop n cursor prev acc v)
    (room : cursor < pos+width) (fit : pos+width < 2^64) :
    ∃ t, Runs a (foldLog a.b) s t ∧ bytes t.mem = bytes s.mem ∧
      Folding a t (if cursor+1 < pos+width then 272 else 312)
        pos width stop n (cursor+1) v (pushByte acc v) := by
  have d := c.folding
  have h := d.measured.ready.active
  have cond : decide ((BitVec.ofNat 64 (cursor+1)).toNat < (BitVec.ofNat 64 (pos+width)).toNat) =
      decide (cursor+1 < pos+width) := by
    rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit,
      Nat.mod_eq_of_lt (by omega : cursor+1 < 2^64)]
  have p := h.atPC
  let u73 := opd378df9c s
  have r72 := site72 e p
  have p73 : At a u73 292 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u74 := opaa0b039c u73
  have r73 := site73 e p73
  have p74 : At a u74 296 := by
    refine ⟨?_,p73.live,p73.frame⟩
    change u73.pc + 4 = _
    rw [p73.pc,BitVec.add_assoc]
    rfl
  let u75 := opaa0b03ea u74
  have r74 := site74 e p74
  have p75 : At a u75 300 := by
    refine ⟨?_,p74.live,p74.frame⟩
    change u74.pc + 4 = _
    rw [p74.pc,BitVec.add_assoc]
    rfl
  let u76 := op91000529 u75
  have r75 := site75 e p75
  have p76 : At a u76 304 := by
    refine ⟨?_,p75.live,p75.frame⟩
    change u75.pc + 4 = _
    rw [p75.pc,BitVec.add_assoc]
    rfl
  let u77 := opeb14013f u76
  have r76 := site76 e p76
  have p77 : At a u77 308 := by
    refine ⟨?_,p76.live,p76.frame⟩
    change u76.pc + 4 = _
    rw [p76.pc,BitVec.add_assoc]
    rfl
  have q := site77 e p77
  have idx : reg s 9 + 1 = BitVec.ofNat 64 (cursor+1) := by
    rw [d.index,BitVec.ofNat_add];rfl
  have flag : ConditionHolds .CC u77.pstate = decide (cursor+1 < pos+width) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 9+1) (~~~(reg s 20)) true).2 = _
    rw [lessWord,idx,d.measured.ready.pos];exact cond
  let dest := a.b.entry + BitVec.ofNat 64 (if cursor+1 < pos+width then 272 else 312)
  let u := {u77 with pc := dest}
  have jump : op54fffee3 u77 = u := by
    unfold op54fffee3 u dest
    rw [flag,p77.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r72.append (r73.append (r74.append (r75.append (r76.append (q)))))
  have live : Live a u (if cursor+1 < pos+width then 272 else 312) :=
    ⟨⟨rfl,p.live,p.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  refine ⟨u,path,rfl,⟨⟨live,d.measured.ready.base,d.measured.ready.pos,d.measured.ready.stop,d.measured.ready.table⟩,d.measured.limit,d.measured.first,d.measured.widthWord⟩,idx,c.octet,?_⟩
  change (reg s 28 <<< 8 ||| reg s 11) = _
  rw [d.packedWord,c.octet];rfl

end Quic.CertExts.ARM64
