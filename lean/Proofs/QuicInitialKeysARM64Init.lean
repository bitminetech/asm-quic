import Proofs.QuicInitialKeysARM64Local

namespace Quic.InitialKeys.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


theorem compareCC (a b : BitVec 64) :
    ConditionHolds .CC (AddWithCarry64 a (~~~b) true).2 = decide (a.toNat < b.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change (!sum.msb) = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega

theorem cmpNE (x y : Address) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  have h : ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
    have := x.isLt
    have := y.isLt
    omega
  change (!ConditionHolds .EQ _) = _
  rw [h]
  by_cases eq : x = y <;> simp [eq]

theorem cmpLS (x y : Address) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have lt := compareCC x y
  have ne := cmpNE x y
  have hi : ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 =
      ((!ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2) &&
      ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2) := by
    simp [ConditionHolds]
  change (!ConditionHolds .HI _) = _
  rw [hi,lt,ne]
  have eq : x ≠ y ↔ x.toNat ≠ y.toNat := not_congr BitVec.toNat_inj.symm
  simp only [eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', Bool.and_eq_true, decide_eq_false_iff_not, decide_eq_true_eq,
    Bool.and_eq_false_iff,Bool.not_eq_false']
  omega

def initLog (base : Address) (s : State) :=
  prefixLog base s.sp ++
  [⟨base+28,4,[]⟩,⟨base+32,4,[]⟩,⟨base+36,4,[(.read,reg s 0,8)]⟩,
   ⟨base+40,4,[]⟩,⟨base+44,4,[]⟩,⟨base+48,4,[]⟩]

structure Tested (base : Address) (s t : State) : Prop where
  pc : t.pc = base + (if count s ≤ 20 then 52 else 68)
  live : t.status = .Running
  sp : t.sp = stack s
  cid : reg t 19 = reg s 0
  dst : reg t 20 = reg s 1
  status : reg t 0 = 2
  mem : t.mem = saves s 6

theorem test (e : Entry os base s) :
    ∃ t, Path (win os) base s (initLog base s) t ∧ Tested base s t := by
  let z7 := saving base s 6
  have f := initial e
  have p7 := one (s:=z7) (k:=7) (f.code e) (by decide) rfl e.live (dec7 (win os)) (op7_eq _ _)
  let z8 := op7 z7
  have c8 : z8.pc = base+32 := by change base+28+4 = _;rw [BitVec.add_assoc];rfl
  have p8 := one (s:=z8) (k:=8) (f.code e) (by decide) c8 e.live (dec8 (win os)) (op8_eq _ _)
  let z9 := op8 z8
  have c9 : z9.pc = base+36 := by change z8.pc+4 = _;rw [c8,BitVec.add_assoc];rfl
  have addr : reg z9 19 = reg s 0 := rfl
  have grant : z9.mem.canRead (reg z9 19) 8 = true := by
    rw [addr]
    apply f.stable.keep.readable
    simpa [offset] using e.cidRead 0 8 (by decide)
  have len : z9.mem.read64 (reg z9 19) = s.mem.read64 (reg s 0) := by
    rw [addr]
    apply read64_agrees
    intro j hj
    exact f.unchanged _ (e.off.mpr (e.buffers.cid.away (show j < 32 by omega)))
  have p9 := one (s:=z9) (k:=9) (f.code e) (by decide) c9 e.live (dec9 (win os)) (op9_eq _ _ grant)
  let z10 := op9 z9
  have c10 : z10.pc = base+40 := by change z9.pc+4 = _;rw [c9,BitVec.add_assoc];rfl
  have p10 := one (s:=z10) (k:=10) (f.code e) (by decide) c10 e.live (dec10 (win os)) (op10_eq _ _)
  let z11 := op10 z10
  have c11 : z11.pc = base+44 := by change z10.pc+4 = _;rw [c10,BitVec.add_assoc];rfl
  have p11 := one (s:=z11) (k:=11) (f.code e) (by decide) c11 e.live (dec11 (win os)) (op11_eq _ _)
  let z12 := op11 z11
  have c12 : z12.pc = base+48 := by change z11.pc+4 = _;rw [c11,BitVec.add_assoc];rfl
  have p12 := one (s:=z12) (k:=12) (f.code e) (by decide) c12 e.live (dec12 (win os)) (op12_eq _ _)
  have cond : (!ConditionHolds .HI z12.pstate) = decide (count s ≤ 20) := by
    have h := cmpLS (z9.mem.read64 (reg z9 19)) 20
    rw [len] at h
    change (!ConditionHolds .HI (AddWithCarry64 (z9.mem.read64 (reg z9 19)) (~~~(20)) true).2) = _
    rw [len]
    exact h
  refine ⟨_,(prefixPath e).trans (p7.trans (p8.trans (p9.trans (p10.trans (p11.trans p12))))),?_⟩
  unfold op12
  rw [c12]
  by_cases ok : count s ≤ 20
  · rw [decide_eq_true ok] at cond
    rw [if_neg (by simpa using cond)]
    exact ⟨by rw [if_pos ok]; exact (BitVec.add_assoc _ _ _),e.live,rfl,rfl,rfl,rfl,rfl⟩
  · rw [decide_eq_false ok] at cond
    rw [if_pos (by simpa using cond)]
    exact ⟨by rw [if_neg ok]; exact (BitVec.add_assoc _ _ _),e.live,rfl,rfl,rfl,rfl,rfl⟩

#print axioms test
end Quic.InitialKeys.ARM64
