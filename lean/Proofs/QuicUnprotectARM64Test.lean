import Proofs.QuicUnprotectARM64Local

namespace Quic.Unprotect.ARM64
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

theorem equalFlag (x y : Address) :
    ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
  apply Bool.eq_iff_iff.mpr
  simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
  have := x.isLt
  have := y.isLt
  omega

theorem compareHI (x y : Address) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  have eq := equalFlag x y
  have cc := compareCC x y
  generalize (AddWithCarry64 x (~~~y) true).2 = flags at *
  simp [ConditionHolds] at eq cc ⊢
  apply Bool.eq_iff_iff.mpr
  simp [eq,← BitVec.toNat_inj]
  cases b : flags.c <;> simp [b] at * <;> omega

structure Tested (base : Address) (s t : State) : Prop where
  pc : t.pc = base+56
  live : t.status = .Running
  sp : t.sp = stack s
  key : reg t 19 = reg s 0
  buf : reg t 20 = reg s 1
  pn : reg t 21 = reg s 2
  len : reg t 22 = reg s 3
  work : reg t 24 = reg s 4
  room : reg t 9 = reg s 3-20
  status : reg t 0 = 3
  short : ConditionHolds .CC t.pstate = decide ((reg s 3).toNat < 20)
  fixed : Local s t.mem

def testLog (base : Address) (s : State) :=
  prefixLog base s.sp ++ [⟨base+28,4,[]⟩,⟨base+32,4,[]⟩,⟨base+36,4,[]⟩,⟨base+40,4,[]⟩,⟨base+44,4,[]⟩,⟨base+48,4,[]⟩,⟨base+52,4,[]⟩]

theorem testPath (e : Entry os base s) :
    ∃ t, Path (win os) base s (testLog base s) t ∧ Tested base s t := by
  let v7 := saving base s 6
  have c7 : v7.pc = base+28 := rfl
  have f := initial e
  have p7 := one (s:=v7) (k:=7) (f.code e) (by decide) c7 e.live (dec7 (win os)) (op7_eq _ _)
  let v8 := op7 v7
  have c8 : v8.pc = base+32 := by
    change v7.pc+4 = _
    rw [c7,BitVec.add_assoc];rfl
  have p8 := one (s:=v8) (k:=8) (f.code e) (by decide) c8 e.live (dec8 (win os)) (op8_eq _ _)
  let v9 := op8 v8
  have c9 : v9.pc = base+36 := by
    change v8.pc+4 = _
    rw [c8,BitVec.add_assoc];rfl
  have p9 := one (s:=v9) (k:=9) (f.code e) (by decide) c9 e.live (dec9 (win os)) (op9_eq _ _)
  let v10 := op9 v9
  have c10 : v10.pc = base+40 := by
    change v9.pc+4 = _
    rw [c9,BitVec.add_assoc];rfl
  have p10 := one (s:=v10) (k:=10) (f.code e) (by decide) c10 e.live (dec10 (win os)) (op10_eq _ _)
  let v11 := op10 v10
  have c11 : v11.pc = base+44 := by
    change v10.pc+4 = _
    rw [c10,BitVec.add_assoc];rfl
  have p11 := one (s:=v11) (k:=11) (f.code e) (by decide) c11 e.live (dec11 (win os)) (op11_eq _ _)
  let v12 := op11 v11
  have c12 : v12.pc = base+48 := by
    change v11.pc+4 = _
    rw [c11,BitVec.add_assoc];rfl
  have p12 := one (s:=v12) (k:=12) (f.code e) (by decide) c12 e.live (dec12 (win os)) (op12_eq _ _)
  let v13 := op12 v12
  have c13 : v13.pc = base+52 := by
    change v12.pc+4 = _
    rw [c12,BitVec.add_assoc];rfl
  have p13 := one (s:=v13) (k:=13) (f.code e) (by decide) c13 e.live (dec13 (win os)) (op13_eq _ _)
  let v14 := op13 v13
  have c14 : v14.pc = base+56 := by
    change v13.pc+4 = _
    rw [c13,BitVec.add_assoc];rfl
  refine ⟨v14,(prefixPath e).trans (p7.trans (p8.trans (p9.trans (p10.trans (p11.trans (p12.trans p13)))))),c14,e.live,rfl,
    rfl,rfl,rfl,rfl,rfl,?_,rfl,compareCC (reg s 3) 20,f⟩
  change (AddWithCarry64 (reg s 3) (~~~20) true).1 = _
  simp [AddWithCarry64]
  <;> bv_omega

end Quic.Unprotect.ARM64
