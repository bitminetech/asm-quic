import Proofs.QuicUnprotectARM64Words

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


structure Moving (base : Address) (s t : State) (m : Memory) (i : Nat) : Prop where
  pc : t.pc = base+128
  live : t.status = .Running
  sp : t.sp = stack s
  key : reg t 19 = reg s 0
  buf : reg t 20 = reg s 1
  pn : reg t 21 = reg s 2
  work : reg t 24 = reg s 4
  stable : Stable s t.mem
  dst : reg t 0 = atByte (pointers s).hp.sample i
  src : reg t 1 = atByte (pointers s).source i
  count : reg t 2 = BitVec.ofNat 64 (16-i)
  data : Quic.Copy.Copied m.read8 t.mem.read8 (pointers s).hp.sample (pointers s).source i

def chunkLog (base : Address) (s : State) (i : Nat) : List Event :=
  [⟨base+128,4,[]⟩,⟨base+132,4,[]⟩,⟨base+136,4,[(.read,atByte (pointers s).source i,8)]⟩,
   ⟨base+140,4,[(.write,atByte (pointers s).hp.sample i,8)]⟩,⟨base+144,4,[]⟩,⟨base+148,4,[]⟩]

theorem chunk (e : Entry os base s) (fit : (pointers s).fits) (h : Moving base s t m i)
    (room : i+8 ≤ 16) :
    ∃ u, Path (win os) base t (chunkLog base s i) u ∧ Moving base s u m (i+8) := by
  have code := h.stable.code e
  let v32 := t
  have c32 := h.pc
  have p32 := one (s:=v32) (k:=32) code (by decide) c32 h.live (dec32 (win os)) (op32_eq _ _)
  let v33 := op32 v32
  have c33 : v33.pc = base+132 := by
    change v32.pc+4 = _
    rw [c32,BitVec.add_assoc];rfl
  have p33 := one (s:=v33) (k:=33) code (by decide) c33 h.live (dec33 (win os)) (op33_eq _ _)
  have enough : ConditionHolds .CC v33.pstate = false := by
    change ConditionHolds .CC (AddWithCarry64 (reg t 2) (~~~8) true).2 = _
    rw [compareCC,h.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),decide_eq_false_iff_not]
    change ¬16-i < 8
    omega
  rw [op33,enough,if_neg (by decide : ¬ false = true)] at p33
  let v34 := {v33 with pc := v33.pc+4}
  have c34 : v34.pc = base+136 := by
    change v33.pc+4 = _
    rw [c33,BitVec.add_assoc];rfl
  have read : t.mem.canRead (reg t 1) 8 = true := by
    apply h.stable.keep.readable
    rw [h.src,Args.sourceAt,plus]
    change (reg s 2).toNat+20 ≤ (reg s 3).toNat at fit
    exact e.packetRead ((reg s 2).toNat+4+i) 8 (by omega)
  have write : t.mem.canWrite (reg t 0) 8 = true := by
    rw [Quic.MessageHash.ARM64.writable h.stable.keep,h.dst]
    change s.mem.canWrite (atByte (atByte (reg s 4) 3368) i) 8 = true
    rw [plus]
    exact e.workWrite _ _ (by omega)
  have p34 := one (s:=v34) (k:=34) code (by decide) c34 h.live (dec34 (win os)) (op34_eq _ _ read)
  let v35 := op34 v34
  have c35 : v35.pc = base+140 := by
    change v34.pc+4 = _
    rw [c34,BitVec.add_assoc];rfl
  have p35 := one (s:=v35) (k:=35) code (by decide) c35 h.live (dec35 (win os)) (op35_eq _ _ write)
  let v36 := op35 v35
  have c36 : v36.pc = base+144 := by
    change v35.pc+4 = _
    rw [c35,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+136,4,[(.read,reg t 1,8)]⟩] _ at p34
  change Path _ _ _ [⟨base+140,4,[(.write,reg t 0,8)]⟩] _ at p35
  rw [h.src] at p34
  rw [h.dst] at p35
  have stab : Stable s v36.mem := by
    apply h.stable.nextSample e (store64 (keep _))
    intro a off
    apply write64_outside
    intro j hj eq
    apply off
    subst a
    change within _ _ (atByte (reg t 0) j)
    rw [h.dst,plus]
    exact inside e.buffers.dst.bound (by omega)
  have p36 := one (s:=v36) (k:=36) (stab.code e) (by decide) c36 h.live (dec36 (win os)) (op36_eq _ _)
  let v37 := op36 v36
  have c37 : v37.pc = base+148 := by
    change v36.pc+4 = _
    rw [c36,BitVec.add_assoc];rfl
  have p37 := one (s:=v37) (k:=37) (stab.code e) (by decide) c37 h.live (dec37 (win os)) (op37_eq _ _)
  refine ⟨op37 v37,(p32.trans (p33.trans (p34.trans (p35.trans (p36.trans p37))))),?_,h.live,h.sp,h.key,h.buf,h.pn,h.work,stab,?_,?_,?_,?_⟩
  · change v37.pc+(-20) = _
    rw [c37,BitVec.add_assoc];rfl
  · change reg t 0+8 = _
    rw [h.dst];exact plus _ i 8
  · change reg t 1+8 = _
    rw [h.src];exact plus _ i 8
  · change (AddWithCarry64 (reg t 2) (~~~8#64) true).1 = _
    rw [Quic.Copy.ARM64.subCarry,h.count,show 16-i=16-(i+8)+8 by omega,BitVec.ofNat_add]
    bv_omega
  · apply Quic.Copy.extend e.buffers.dst.bound (e.buffers.source fit).bound
      (.inr (e.buffers.separate fit)) h.data room
    · have dst : Quic.Copy.ARM64.getDst t = atByte (pointers s).hp.sample i := h.dst
      have src : Quic.Copy.ARM64.getSrc t = atByte (pointers s).source i := h.src
      intro j hj
      have q := (Quic.Copy.ARM64.chunkBytes t true).1 j hj
      change (Quic.Copy.ARM64.chunkMemory t true).read8 (atByte (Quic.Copy.ARM64.getDst t) j) =
        t.mem.read8 (atByte (Quic.Copy.ARM64.getSrc t) j) at q
      rw [dst,src,plus,plus] at q
      exact q
    · intro a off
      apply (Quic.Copy.ARM64.chunkBytes t true).2
      intro j hj
      change a ≠ atByte (reg t 0) j
      rw [h.dst,plus]
      exact off j hj

end Quic.Unprotect.ARM64
