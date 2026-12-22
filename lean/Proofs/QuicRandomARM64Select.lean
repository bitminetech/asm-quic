import Proofs.QuicRandomARM64Moved
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {z v : State} {m l : Memory} {off n k i j : Nat} {x : Address}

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

theorem minimum (small : n < 2^64) :
    (if ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 n) (~~~32#64) true).2
      then BitVec.ofNat 64 n else 32) = BitVec.ofNat 64 (min 32 n) := by
  rw [compareCC,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  change (if decide (n < 32) then _ else _) = _
  by_cases h : n < 32
  · simp [h,Nat.min_eq_right (Nat.le_of_lt h)]
  · simp [h,Nat.min_eq_left (by omega : 32 ≤ n)]

theorem subtract {a b : Nat} (fit : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a-b) := by
  have eq := congrArg (BitVec.ofNat 64) (Nat.sub_add_cancel fit)
  rw [BitVec.ofNat_add] at eq
  rw [← eq,BitVec.add_sub_cancel]

theorem slotCount (s : State) : buf s+192 = slotAddr (stack s) 12 := by
  simp only [slotAddr,offset,buf,stack,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl

theorem slotEnd (s : State) : buf s+200 = slotAddr (stack s) 13 := by
  simp only [slotAddr,offset,buf,stack,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl

def slow (s : State) (off : Nat) := !(((cursor s off ||| digestPtr s) &&& 7#64) == 0)

structure Selected (base : Address) (s z t : State) (off n : Nat) : Prop where
  pc : t.pc = base+156
  live : t.status = .Running
  sp : t.sp = buf s
  keyEq : key t = key s
  count : reg t 21 = BitVec.ofNat 64 (n-min 32 n)
  src : reg t 1 = digestPtr s
  dest : reg t 0 = cursor s off
  amount : t.mem.read64 (buf s+192) = BitVec.ofNat 64 (min 32 n)
  last : t.mem.read64 (buf s+200) = offset (cursor s off) (min 32 n)
  branch : ConditionHolds .NE t.pstate = slow s off
  source : Source s z t.mem

theorem scratchRead (m : Memory) (s : State) (x y : Address) :
    ((m.write64 (buf s+192) x).write64 (buf s+200) y).read64 (buf s+192) = x := by
  refine Eq.trans ?_ (word_roundtrip m (buf s+192) x)
  apply read64_agrees
  intro i hi
  apply write64_outside
  intro j hj eq
  change offset (buf s) 192 + BitVec.ofNat 64 i = offset (buf s) 200 + BitVec.ofNat 64 j at eq
  rw [show offset (buf s) 192 + BitVec.ofNat 64 i = offset (buf s) (192+i) from plus _ _ _,
    show offset (buf s) 200 + BitVec.ofNat 64 j = offset (buf s) (200+j) from plus _ _ _] at eq
  unfold offset at eq
  have k := congrArg BitVec.toNat ((BitVec.add_right_inj (buf s)).mp eq)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at k
  omega

def selectLog (base : Address) (s : State) : List Event :=
  [⟨base+112,4,[]⟩,⟨base+116,4,[]⟩,⟨base+120,4,[]⟩,⟨base+124,4,[]⟩,⟨base+128,4,[]⟩,
   ⟨base+132,4,[]⟩,⟨base+136,4,[(.write,buf s+192,8)]⟩,⟨base+140,4,[]⟩,
   ⟨base+144,4,[(.write,buf s+200,8)]⟩,⟨base+148,4,[]⟩,⟨base+152,4,[]⟩]

theorem finalPtr (a : State) : reg (op35 (op34 a)) 2 = reg a 0+reg a 2 := rfl

theorem chooseBranch (a : State) :
    ConditionHolds .NE (op38 (op37 (op36 (op35 (op34 a))))).pstate =
      (!(((reg a 0 ||| reg a 1) &&& 7#64) == 0)) := rfl

theorem selectChunk (e : Entry base delta s) (start : Head base s off n z) (h : Hashed base s z t) :
    ∃ u, Path base delta t (selectLog base s) u ∧ Selected base s z u off n := by
  let v28 := t
  have pc28 := h.pc
  have code := h.data.stable.code e
  have p28 := one (s:=v28) (k:=28) code (by decide) pc28 h.live (dec28 e) (op28_eq _ _)
  let v29 := op28 v28
  have pc29 : v29.pc = base+116 := by change v28.pc+4 = _;rw [pc28,BitVec.add_assoc];rfl
  have p29 := one (s:=v29) (k:=29) code (by decide) pc29 h.live (dec29 e) (op29_eq _ _)
  let v30 := op29 v29
  have pc30 : v30.pc = base+120 := by change v29.pc+4 = _;rw [pc29,BitVec.add_assoc];rfl
  have p30 := one (s:=v30) (k:=30) code (by decide) pc30 h.live (dec30 e) (op30_eq _ _)
  let v31 := op30 v30
  have pc31 : v31.pc = base+124 := by change v30.pc+4 = _;rw [pc30,BitVec.add_assoc];rfl
  have p31 := one (s:=v31) (k:=31) code (by decide) pc31 h.live (dec31 e) (op31_eq _ _)
  let v32 := op31 v31
  have pc32 : v32.pc = base+128 := by change v31.pc+4 = _;rw [pc31,BitVec.add_assoc];rfl
  have p32 := one (s:=v32) (k:=32) code (by decide) pc32 h.live (dec32 e) (op32_eq _ _)
  let v33 := op32 v32
  have pc33 : v33.pc = base+132 := by change v32.pc+4 = _;rw [pc32,BitVec.add_assoc];rfl
  have p33 := one (s:=v33) (k:=33) code (by decide) pc33 h.live (dec33 e) (op33_eq _ _)
  let v34 := op33 v33
  have pc34 : v34.pc = base+136 := by change v33.pc+4 = _;rw [pc33,BitVec.add_assoc];rfl
  have small : n < 2^64 := by have := start.extent;unfold size at *;omega
  have amount : reg v34 2 = BitVec.ofNat 64 (min 32 n) := by
    change (if ConditionHolds .CC (AddWithCarry64 (reg t 21) (~~~32#64) true).2 then reg t 21 else 32) = _
    rw [h.remaining,start.count,minimum small]
  have src : reg v34 1 = digestPtr s := congrArg (· + 64) h.sp
  have dest : reg v34 0 = cursor s off := h.cursor.trans start.cursor
  have a : v34.sp = buf s := h.sp
  have grant : v34.mem.canWrite (v34.sp+192) 8 = true := by
    rw [a,slotCount]
    exact (writable h.data.stable.keep _ _).trans (e.writeStack 12 (by decide))
  have p34 := one (s:=v34) (k:=34) code (by decide) pc34 h.live (dec34 e) (op34_eq _ _ (bufAlign e a) grant)
  let v35 := op34 v34
  have pc35 : v35.pc = base+140 := by change v34.pc+4 = _;rw [pc34,BitVec.add_assoc];rfl
  have d : Source s z v35.mem := by
    change Source s z (v34.mem.write64 (v34.sp+192) (reg v34 2))
    rw [a]
    exact Source.save (i:=192) ⟨h.data,h.hash⟩ e (by decide) _
  have code' := d.data.stable.code e
  simp only [observe,a] at p34
  have p35 := one (s:=v35) (k:=35) code' (by decide) pc35 h.live (dec35 e) (op35_eq _ _)
  let v36 := op35 v35
  have pc36 : v36.pc = base+144 := by change v35.pc+4 = _;rw [pc35,BitVec.add_assoc];rfl
  have b : v36.sp = buf s := h.sp
  have grant' : v36.mem.canWrite (v36.sp+200) 8 = true := by
    rw [b,slotEnd]
    exact (writable d.data.stable.keep _ _).trans (e.writeStack 13 (by decide))
  have p36 := one (s:=v36) (k:=36) code' (by decide) pc36 h.live (dec36 e) (op36_eq _ _ (bufAlign e b) grant')
  let v37 := op36 v36
  have pc37 : v37.pc = base+148 := by change v36.pc+4 = _;rw [pc36,BitVec.add_assoc];rfl
  have g : Source s z v37.mem := by
    change Source s z (v36.mem.write64 (v36.sp+200) (reg v36 2))
    rw [b]
    exact d.save (i:=200) e (by decide) _
  have code'' := g.data.stable.code e
  simp only [observe,b] at p36
  have p37 := one (s:=v37) (k:=37) code'' (by decide) pc37 h.live (dec37 e) (op37_eq _ _)
  let v38 := op37 v37
  have pc38 : v38.pc = base+152 := by change v37.pc+4 = _;rw [pc37,BitVec.add_assoc];rfl
  have p38 := one (s:=v38) (k:=38) code'' (by decide) pc38 h.live (dec38 e) (op38_eq _ _)
  let v39 := op38 v38
  have pc39 : v39.pc = base+156 := by change v38.pc+4 = _;rw [pc38,BitVec.add_assoc];rfl
  refine ⟨_,p28.trans (p29.trans (p30.trans (p31.trans (p32.trans (p33.trans (p34.trans (p35.trans (p36.trans (p37.trans (p38)))))))))),pc39,h.live,h.sp,h.keyEq,?_,src,dest,?_,?_,?_,g⟩
  · change reg t 21 - reg v34 2 = _
    rw [amount,h.remaining,start.count,subtract (by omega)]
  · change ((v34.mem.write64 (v34.sp+192) (reg v34 2)).write64 (v36.sp+200) (reg v36 2)).read64 _ = _
    rw [a,b,scratchRead,amount]
  · change (v36.mem.write64 (v36.sp+200) (reg v36 2)).read64 _ = _
    rw [b,word_roundtrip]
    have eq := finalPtr v34
    rw [dest,amount] at eq
    exact eq
  · have eq := chooseBranch v34
    rw [dest,src] at eq
    exact eq

#print axioms selectChunk
end Quic.Random.ARM64
