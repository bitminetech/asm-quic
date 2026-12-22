import Proofs.QuicMessageHashARM64Setup
namespace Quic.MessageHash.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


def wordLog (base a : Address) (i : Nat) : List Event :=
  [⟨base+120,4,[]⟩,⟨base+124,4,[]⟩,⟨base+128,4,[(.read,offset a (616+8*i),8)]⟩,
   ⟨base+132,4,[(.write,offset a (732+8*i),8)]⟩,⟨base+136,4,[]⟩,⟨base+140,4,[]⟩]

theorem counter (i : Nat) (hi : i < 4) :
    ConditionHolds .CC (AddWithCarry64 (BitVec.ofNat 64 (32-8*i)) (~~~8#64) true).2 = false ∧
    BitVec.ofNat 64 (32-8*i) - 8 = BitVec.ofNat 64 (32-8*(i+1)) := by
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> decide +kernel

theorem wordPath (e : Entry base delta s) {i : Nat} (h : Ready base s t i) (hi : i < 4) :
    ∃ u, Path base t (wordLog base (tls s) i) u ∧ Ready base s u (i+1) := by
  have p30 := h.run e (by decide) dec30 (op30_eq _ _)
  let v31 := op30 t
  have h31 : At base s v31 31 (4+8*i) := ⟨h.nextPC,h.live,h.sp,h.bp,h.stable,h.out⟩
  have p31 := h31.run e (by decide) dec31 (op31_eq _ _)
  have branch : ConditionHolds .CC v31.pstate = false := by
    change ConditionHolds .CC (AddWithCarry64 (reg t 2) (~~~8#64) true).2 = false
    rw [h.count]
    exact (counter i hi).1
  let v32 := {v31 with pc := v31.pc+4}
  rw [op31,branch,if_neg (by decide : ¬false=true)] at p31
  have h32 : At base s v32 32 (4+8*i) := ⟨h31.nextPC,h.live,h.sp,h.bp,h.stable,h.out⟩
  have src : reg v32 1 = offset (tls s) (616+8*i) := h.src
  have read : v32.mem.canRead (reg v32 1) 8 = true := by
    rw [src]
    exact h.stable.keep.readable _ _ (e.readSource i hi)
  have p32 := h32.run e (by decide) dec32 (op32_eq _ _ read)
  change Path base v32 [⟨base+128,4,[(.read,reg v32 1,8)]⟩] (op32 v32) at p32
  rw [src] at p32
  let v33 := op32 v32
  have h33 : At base s v33 33 (4+8*i) := ⟨h32.nextPC,h.live,h.sp,h.bp,h.stable,h.out⟩
  have dst : reg v33 0 = offset (tls s) (732+8*i) := h.dst
  have write : v33.mem.canWrite (reg v33 0) 8 = true := by
    rw [dst]
    exact h.stable.write (e.writeTarget i hi)
  have p33 := h33.run e (by decide) dec33 (op33_eq _ _ write)
  change Path base v33 [⟨base+132,4,[(.write,reg v33 0,8)]⟩] (op33 v33) at p33
  rw [dst] at p33
  let v34 := op33 v33
  have data : Stable s v34.mem ∧ Output s v34.mem (4+8*(i+1)) := by
    have mem : v34.mem = t.mem.write64 (reg t 0) (t.mem.read64 (reg t 1)) := rfl
    rw [mem,h.src,h.dst,Nat.mul_add,Nat.mul_one]
    exact transfer h.stable h.out (by omega)
  have h34 : At base s v34 34 (4+8*(i+1)) := ⟨h33.nextPC,h.live,h.sp,h.bp,data.1,data.2⟩
  have p34 := h34.run e (by decide) dec34 (op34_eq _ _)
  let v35 := op34 v34
  have h35 : At base s v35 35 (4+8*(i+1)) := ⟨h34.nextPC,h.live,h.sp,h.bp,data.1,data.2⟩
  have p35 := h35.run e (by decide) dec35 (op35_eq _ _)
  have pc : (op35 v35).pc = offset base (4*30) := by
    change v35.pc+(-20) = _
    rw [h35.pc,offset,BitVec.add_assoc];rfl
  refine ⟨op35 v35,p30.trans (p31.trans (p32.trans (p33.trans (p34.trans p35)))),
    ⟨pc,h.live,h.sp,h.bp,data.1,data.2⟩,?_,?_,?_⟩
  · change reg t 1 + 8 = _
    rw [h.src,show 616+8*(i+1) = 616+8*i+8 by omega]
    exact addOffset _ _ 8
  · change reg t 0 + 8 = _
    rw [h.dst,show 732+8*(i+1) = 732+8*i+8 by omega]
    exact addOffset _ _ 8
  · change reg t 2 - 8 = _
    rw [h.count]
    exact (counter i hi).2

def transferLog (base a : Address) :=
  wordLog base a 0 ++ (wordLog base a 1 ++ (wordLog base a 2 ++ wordLog base a 3))

theorem fourWords (e : Entry base delta s) (h : Ready base s t 0) :
    ∃ u, Path base t (transferLog base (tls s)) u ∧ Ready base s u 4 := by
  obtain ⟨a,p,h1⟩ := wordPath e h (by decide)
  obtain ⟨b,q,h2⟩ := wordPath e h1 (by decide)
  obtain ⟨c,r,h3⟩ := wordPath e h2 (by decide)
  obtain ⟨d,v,h4⟩ := wordPath e h3 (by decide)
  exact ⟨d,p.trans (q.trans (r.trans v)),h4⟩

#print axioms fourWords
end Quic.MessageHash.ARM64
