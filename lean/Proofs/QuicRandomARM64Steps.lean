import Proofs.QuicRandomARM64Moving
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


def wordLog (base : Address) (s : State) (off k : Nat) : List Event :=
  [⟨base+188,4,[(.read,offset (digestPtr s) k,8)]⟩,⟨base+192,4,[(.write,offset (cursor s off) k,8)]⟩,
   ⟨base+196,4,[]⟩,⟨base+200,4,[]⟩]

theorem wordStep (e : Entry base delta s) (span : Span s off n)
    (h : Moving base s z t m off n k 188) (fit : k+8 ≤ min 32 n) :
    ∃ u, Path base delta t (wordLog base s off k) u ∧ Moving base s z u m off n (k+8) 180 := by
  have code := h.stable.code e
  obtain ⟨read,write⟩ := grants e span h.stable fit
  rw [← h.src] at read
  rw [← h.dest] at write
  let v47 := t
  have pc47 : v47.pc = base+188 := h.pc
  have p47 := one (s:=v47) (k:=47) code (by decide) pc47 h.live (dec47 e) (op47_eq _ _ read)
  let v48 := op47 v47
  have pc48 : v48.pc = base+192 := by change v47.pc+4 = _;rw [pc47,BitVec.add_assoc];rfl
  have p48 := one (s:=v48) (k:=48) code (by decide) pc48 h.live (dec48 e) (op48_eq _ _ write)
  let v49 := op48 v48
  have pc49 : v49.pc = base+196 := by change v48.pc+4 = _;rw [pc48,BitVec.add_assoc];rfl
  have moved : Moved s off (k+8) m v49.mem :=
    Moved.extend span h.moved h.src h.dest true fit
  have code' := (moved.stable h.before.data.stable).code e
  have p49 := one (s:=v49) (k:=49) code' (by decide) pc49 h.live (dec49 e) (op49_eq _ _)
  let v50 := op49 v49
  have pc50 : v50.pc = base+200 := by change v49.pc+4 = _;rw [pc49,BitVec.add_assoc];rfl
  have p50 := one (s:=v50) (k:=50) code' (by decide) pc50 h.live (dec50 e) (op50_eq _ _)
  have src : reg v47 1 = offset (digestPtr s) k := h.src
  have dest : reg v48 0 = offset (cursor s off) k := h.dest
  simp only [observe,src] at p47
  simp only [observe,dest] at p48
  refine ⟨_,p47.trans (p48.trans (p49.trans (p50))),?_,h.live,h.sp,h.keyEq,h.count,?_,?_,?_,h.before,moved⟩
  · change v50.pc+(-20) = _
    rw [pc50,BitVec.add_assoc];rfl
  · change reg t 1+8 = _
    rw [h.src];exact plus _ _ 8
  · change reg t 0+8 = _
    rw [h.dest];exact plus _ _ 8
  · change reg t 2-BitVec.ofNat 64 8 = _
    rw [h.left,subtract (by omega),Nat.sub_sub]

def byteLog (base : Address) (s : State) (off k : Nat) : List Event :=
  [⟨base+208,4,[(.read,offset (digestPtr s) k,1)]⟩,⟨base+212,4,[(.write,offset (cursor s off) k,1)]⟩,
   ⟨base+216,4,[]⟩,⟨base+220,4,[]⟩]

theorem byteStep (e : Entry base delta s) (span : Span s off n)
    (h : Moving base s z t m off n k 208) (fit : k+1 ≤ min 32 n) :
    ∃ u, Path base delta t (byteLog base s off k) u ∧ Moving base s z u m off n (k+1) 204 := by
  have code := h.stable.code e
  obtain ⟨read,write⟩ := grants e span h.stable fit
  rw [← h.src] at read
  rw [← h.dest] at write
  let v52 := t
  have pc52 : v52.pc = base+208 := h.pc
  have p52 := one (s:=v52) (k:=52) code (by decide) pc52 h.live (dec52 e) (op52_eq _ _ read)
  let v53 := op52 v52
  have pc53 : v53.pc = base+212 := by change v52.pc+4 = _;rw [pc52,BitVec.add_assoc];rfl
  have p53 := one (s:=v53) (k:=53) code (by decide) pc53 h.live (dec53 e) (op53_eq _ _ write)
  let v54 := op53 v53
  have pc54 : v54.pc = base+216 := by change v53.pc+4 = _;rw [pc53,BitVec.add_assoc];rfl
  have moved : Moved s off (k+1) m v54.mem :=
    Moved.extend span h.moved h.src h.dest false fit
  have code' := (moved.stable h.before.data.stable).code e
  have p54 := one (s:=v54) (k:=54) code' (by decide) pc54 h.live (dec54 e) (op54_eq _ _)
  let v55 := op54 v54
  have pc55 : v55.pc = base+220 := by change v54.pc+4 = _;rw [pc54,BitVec.add_assoc];rfl
  have p55 := one (s:=v55) (k:=55) code' (by decide) pc55 h.live (dec55 e) (op55_eq _ _)
  have src : reg v52 1 = offset (digestPtr s) k := h.src
  have dest : reg v53 0 = offset (cursor s off) k := h.dest
  simp only [observe,src] at p52
  simp only [observe,dest] at p53
  refine ⟨_,p52.trans (p53.trans (p54.trans (p55))),?_,h.live,h.sp,h.keyEq,h.count,?_,?_,?_,h.before,moved⟩
  · change v55.pc+(-16) = _
    rw [pc55,BitVec.add_assoc];rfl
  · change reg t 1+1 = _
    rw [h.src];exact plus _ _ 1
  · change reg t 0+1 = _
    rw [h.dest];exact plus _ _ 1
  · change reg t 2-BitVec.ofNat 64 1 = _
    rw [h.left,subtract (by omega),Nat.sub_sub]

#print axioms wordStep
#print axioms byteStep
end Quic.Random.ARM64
