import Proofs.QuicPeerIDOkARM64Prefix
namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}



private theorem compareZero (a b : Address) :
    (AddWithCarry64 a (~~~b) true).2.z = (a == b) := by
  have left := a.isLt
  have right := b.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [AddWithCarry64, beq_iff_eq, if_true]
  simp only [← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_zero, BitVec.toNat_add,
    BitVec.toNat_ofNat, BitVec.toNat_not,
    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 64 ∣ 2 ^ 65)]
  have upper : 2 ^ 65 = 36893488147419103232 := rfl
  have lower : 2 ^ 64 = 18446744073709551616 := rfl
  rw [upper, lower] at *
  omega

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

private theorem unsignedHi (left right : Address) :
    ConditionHolds .HI (AddWithCarry64 left (~~~right) true).2 =
      decide (right.toNat < left.toNat) := by
  change ((AddWithCarry64 left (~~~right) true).2.c &&
    !(AddWithCarry64 left (~~~right) true).2.z) = _
  rw [comparisonCarry, compareZero]
  have equiv : (left == right) = decide (left.toNat = right.toNat) := by
    apply Bool.eq_iff_iff.mpr
    simp [BitVec.toNat_inj]
  rw [equiv]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  omega


theorem Stable.tlsCell {m : Memory} (h : Stable s m) (e : Entry base delta s)
    (i : Nat) (hi : i < 704) : m.cells (offset (tls s) i) = s.mem.cells (offset (tls s) i) := by
  apply h.clearRead e
  apply e.tlsFree
  have last := e.tlsEnd
  unfold Native.inside
  rw [offsetNat _ _ (by omega)]
  omega

theorem Stable.tlsWord {m : Memory} (h : Stable s m) (e : Entry base delta s)
    (i : Nat) (hi : i+8 ≤ 704) : m.read64 (offset (tls s) i) = s.mem.read64 (offset (tls s) i) := by
  apply read64_agrees
  intro j hj
  rw [show offset (tls s) i + BitVec.ofNat 64 j = offset (tls s) (i+j) from plus _ _ _]
  exact h.tlsCell e _ (by omega)

structure Chosen (base : Address) (s t : State) : Prop where
  pc : t.pc = base + (if size s ≤ 42 then 44 else 160)
  live : t.status = .Running
  sp : t.sp = buf s
  bp : reg t 20 = tls s
  length : reg t 21 = BitVec.ofNat 64 (size s)
  stable : Stable s t.mem

def pre (base : Address) (s : State) :=
  prefixLog base s.sp ++ [⟨base+32,4,[(.read,tls s+312,8)]⟩,⟨base+36,4,[]⟩,⟨base+40,4,[]⟩]

theorem Chosen.branch {w : State} (pc10 : w.pc = offset base (4*10))
    (test : ConditionHolds .HI w.pstate = decide (42 < size s))
    (live : w.status = .Running) (sp : w.sp = buf s) (bp' : reg w 20 = tls s)
    (length : reg w 21 = BitVec.ofNat 64 (size s)) (stable : Stable s w.mem) :
    Chosen base s (op10 w) := by
  unfold op10
  rw [test]
  by_cases hs : size s ≤ 42
  · rw [if_neg (by simp;omega)]
    refine ⟨?_,live,sp,bp',length,stable⟩
    change w.pc+4 = _
    rw [if_pos hs,pc10,offset,BitVec.add_assoc];rfl
  · rw [if_pos (by simp;omega)]
    refine ⟨?_,live,sp,bp',length,stable⟩
    change w.pc+120 = _
    rw [if_neg hs,pc10,offset,BitVec.add_assoc];rfl

theorem choose (e : Entry base delta s) :
    ∃ t, Path base delta s (pre base s) t ∧ Chosen base s t := by
  let v := start base s
  have path := prefixPath e
  have stable : Stable s v.mem := ⟨path.keeps,fun _ _ => rfl⟩
  have code := stable.code e
  have bp : reg v 20 = tls s := by
    simp [v,start,op7,saving,reg,tls,Quic.HeapFree.ARM64.reg,State.readReg64,RegFile.read,RegFile.write]
  have sp : v.sp = buf s := by
    change s.sp-144-208 = s.sp-352
    bv_omega
  have pc : v.pc = offset base (4*8) := by
    change base+28+4 = _
    rw [BitVec.add_assoc];rfl
  have grant : v.mem.canRead (reg v 20+312) 8 = true := by
    rw [bp]
    apply stable.keep.readable
    exact e.tlsRead 312 8 (by decide)
  have a := one (s:=v) (k:=8) code (by decide) pc e.live (dec8 e) (op8_eq _ _ grant)
  have pc9 : (op8 v).pc = offset base (4*9) := by
    change v.pc+4 = _
    rw [pc,offset,BitVec.add_assoc];rfl
  have b := one (s:=op8 v) (k:=9) code (by decide) pc9 e.live (dec9 e) (op9_eq _ _)
  let w := op9 (op8 v)
  have pc10 : w.pc = offset base (4*10) := by
    change (op8 v).pc+4 = _
    rw [pc9,offset,BitVec.add_assoc];rfl
  have c := one (s:=w) (k:=10) code (by decide) pc10 e.live (dec10 e) (op10_eq _ _)
  have len : reg (op8 v) 21 = s.mem.read64 (tls s+312) := by
    have r : reg (op8 v) 21 = v.mem.read64 (reg v 20+312) := by
      simp [op8,reg,Quic.HeapFree.ARM64.reg,State.readReg64,RegFile.read,RegFile.write]
    rw [r,bp]
    exact stable.tlsWord e 312 (by decide)
  have test : ConditionHolds .HI w.pstate = decide (42 < size s) := by
    change ConditionHolds .HI (AddWithCarry64 (reg (op8 v) 21) (~~~42#64) true).2 = _
    rw [unsignedHi,len];rfl
  have bp' : reg w 20 = tls s := by
    change reg (op8 v) 20 = _
    rw [← bp]
    simp [op8,reg,Quic.HeapFree.ARM64.reg,State.readReg64,RegFile.read,RegFile.write]
  have length : reg w 21 = BitVec.ofNat 64 (size s) := by rw [size,BitVec.ofNat_toNat];exact len
  have more := a.trans (b.trans c)
  change Path _ _ _ [⟨_,_,[(.read,reg v 20+312,8)]⟩,_,_] _ at more
  rw [bp] at more
  have liveW : w.status = .Running := e.live
  have spW : w.sp = buf s := sp
  have stableW : Stable s w.mem := stable
  exact ⟨_,path.trans more,Chosen.branch pc10 test liveW spW bp' length stableW⟩

end Quic.PeerIDOk.ARM64
