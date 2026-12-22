import Proofs.QuicRandomARM64Copy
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


structure Moving (base : Address) (s z t : State) (m : Memory) (off n k pos : Nat) : Prop where
  pc : t.pc = offset base pos
  live : t.status = .Running
  sp : t.sp = buf s
  keyEq : key t = key s
  count : reg t 21 = BitVec.ofNat 64 (n-min 32 n)
  src : reg t 1 = offset (digestPtr s) k
  dest : reg t 0 = offset (cursor s off) k
  left : reg t 2 = BitVec.ofNat 64 (min 32 n-k)
  before : Source s z m
  moved : Moved s off k m t.mem

theorem Moving.stable {pos} (h : Moving base s z t m off n k pos) : Stable s t.mem :=
  h.moved.stable h.before.data.stable

def slowLog (base : Address) (s : State) : List Event :=
  [⟨base+156,4,[]⟩,⟨base+176,4,[(.read,buf s+192,8)]⟩]

theorem slowStart (e : Entry base delta s) (h : Selected base s z t off n) (slowly : slow s off = true) :
    ∃ u, Path base delta t (slowLog base s) u ∧ Moving base s z u t.mem off n 0 180 := by
  have code := h.source.data.stable.code e
  have p := one (s:=t) (k:=39) code (by decide) h.pc h.live (dec39 e) (op39_eq _ _)
  let a := {t with pc := t.pc+20}
  have branch : op39 t = a := by simp [op39,h.branch,slowly,a]
  rw [branch] at p
  have pc : a.pc = base+176 := by change t.pc+20 = _;rw [h.pc,BitVec.add_assoc];rfl
  have sp : a.sp = buf s := h.sp
  have grant : a.mem.canRead (a.sp+192) 8 = true := by
    rw [sp,slotCount];exact h.source.data.stable.keep.readable _ _ (e.readStack _ (by decide))
  have q := one (s:=a) (k:=44) code (by decide) pc h.live (dec44 e) (op44_eq _ _ (bufAlign e sp) grant)
  simp only [observe,sp] at q
  refine ⟨_,p.trans q,?_,h.live,h.sp,h.keyEq,h.count,?_,?_,?_,h.source,
    Quic.Copy.copied_zero _ _ _,keep _,fun _ _ => rfl⟩
  · change a.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl
  · change reg t 1 = _
    simpa [offset] using h.src
  · change reg t 0 = _
    simpa [offset] using h.dest
  · change t.mem.read64 (t.sp+192) = _
    rw [h.sp];exact h.amount

def testLog (base : Address) : List Event := [⟨base+180,4,[]⟩,⟨base+184,4,[]⟩]

theorem wordTest (e : Entry base delta s) (h : Moving base s z t m off n k 180) :
    ∃ u, Path base delta t (testLog base) u ∧
      Moving base s z u m off n k (if min 32 n-k < 8 then 204 else 188) := by
  have code := h.stable.code e
  have pc : t.pc = base+180 := h.pc
  have p := one (s:=t) (k:=45) code (by decide) pc h.live (dec45 e) (op45_eq _ _)
  have pc' : (op45 t).pc = base+184 := by change t.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=op45 t) (k:=46) code (by decide) pc' h.live (dec46 e) (op46_eq _ _)
  have cmp : ConditionHolds .CC (op45 t).pstate = decide (min 32 n-k < 8) := by
    change ConditionHolds .CC (AddWithCarry64 (reg t 2) (~~~8#64) true).2 = _
    rw [compareCC,h.left,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
  unfold op46 at q
  by_cases cond : min 32 n-k < 8 <;> simp only [cmp,cond,decide_true,decide_false,if_true,if_false,Bool.false_eq_true] at q ⊢ <;>
    refine ⟨_,p.trans q,?_,h.live,h.sp,h.keyEq,h.count,h.src,h.dest,h.left,h.before,h.moved⟩
  · change (op45 t).pc+20 = _
    rw [pc',BitVec.add_assoc];rfl
  · change (op45 t).pc+4 = _
    rw [pc',BitVec.add_assoc];rfl

theorem byteTest (e : Entry base delta s) (h : Moving base s z t m off n k 204) :
    ∃ u, Path base delta t [⟨base+204,4,[]⟩] u ∧
      Moving base s z u m off n k (if min 32 n ≤ k then 224 else 208) := by
  have pc : t.pc = base+204 := h.pc
  have p := one (s:=t) (k:=51) (h.stable.code e) (by decide) pc h.live (dec51 e) (op51_eq _ _)
  have eq : (reg t 2 == 0#64) = decide (min 32 n ≤ k) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq,decide_eq_true_eq,h.left]
    constructor
    · intro hit
      have num := congrArg BitVec.toNat hit
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at num
      change min 32 n-k = 0 at num;omega
    · intro hit
      rw [Nat.sub_eq_zero_of_le hit]
  unfold op51 at p
  by_cases cond : min 32 n ≤ k <;> simp only [eq,cond,decide_true,decide_false,if_true,if_false,Bool.false_eq_true] at p ⊢ <;>
    refine ⟨_,p,?_,h.live,h.sp,h.keyEq,h.count,h.src,h.dest,h.left,h.before,h.moved⟩
  · change t.pc+20 = _
    rw [pc,BitVec.add_assoc];rfl
  · change t.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl

end Quic.Random.ARM64
