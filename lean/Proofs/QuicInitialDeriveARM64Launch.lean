import Proofs.QuicInitialDeriveARM64Data

namespace Quic.InitialDerive.ARM64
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


theorem cidKept {xs : List UInt8} (size : xs.length ≤ 20) (e : Entry os base s) (d : Changed s i n m l)
    (hi : i < 1904) (sep : i+n ≤ 1552 ∨ 1600 ≤ i)
    (h : Staged (m.read64) m.read8 (spot s 1552) xs) :
    Staged (l.read64) l.read8 (spot s 1552) xs := by
  apply h.keep
  · intro j hj
    unfold spot
    rw [plus]
    exact wordKept e d hi (by omega) (by omega)
  · intro j hj
    have bound : j < 20 := Nat.lt_of_lt_of_le hj size
    unfold spot
    rw [plus]
    exact d.delta.kept e.stack hi (by omega) (by omega)

structure ForExtract (os : OS) (base : Address) (s t : State) : Prop where
  pc : t.pc = hmacPC (win os) base + 304
  live : t.status = .Running
  sp : t.sp = work s
  ret : reg t 30 = base+340
  dst : reg t 20 = reg s 0
  fixed : Local s t.mem
  key : reg t 0 = spot s 1504
  msg : reg t 1 = spot s 1552
  scratch : reg t 2 = spot s 1664
  out : reg t 3 = spot s 1600
  size : t.mem.read64 (spot s 1664) = 128
  keyBytes : Staged t.mem.read64 t.mem.read8 (spot s 1504) salt
  msgBytes : Staged t.mem.read64 t.mem.read8 (spot s 1552) (input (pointers base s) (count s) s.mem.read8)

def launchLog (base : Address) (s : State) : List Event :=
  [⟨base+312,4,[]⟩,⟨base+316,4,[(.write,work s+160,8)]⟩,⟨base+320,4,[]⟩,
   ⟨base+324,4,[]⟩,⟨base+328,4,[]⟩,⟨base+332,4,[]⟩,⟨base+336,4,[]⟩]

theorem launch (e : Entry os base s) (h : At base s t 312)
    (hs : Staged t.mem.read64 t.mem.read8 (spot s 1504) salt)
    (hm : Staged t.mem.read64 t.mem.read8 (spot s 1552) (input (pointers base s) (count s) s.mem.read8)) :
    ∃ u, Path (win os) base t (launchLog base s) u ∧ ForExtract os base s u := by
  have len : (input (pointers base s) (count s) s.mem.read8).length ≤ 20 := by
    rw [inputSize];exact e.length
  let z78 := t
  have pc78 : z78.pc = base+312 := h.pc
  have p78 := one (s:=t) (k:=78) (h.fixed.code e) (by decide) pc78 h.live (dec78 (win os)) (op78_eq _ t)
  let z79 := op78 z78
  have pc79 : z79.pc = base+316 := by
    change t.pc+4 = _
    rw [pc78,BitVec.add_assoc];rfl
  have sp79 : z79.sp = work s := h.sp
  have a79 : z79.sp+160 = spot s 1664 := by rw [sp79];exact workAdd s 160
  have g79 : z79.mem.canWrite (z79.sp+160) 8 = true := by
    rw [a79];exact h.fixed.permit e (by decide)
  have p79 := one (s:=z79) (k:=79) (h.fixed.code e) (by decide) pc79 h.live (dec79 (win os))
    (op79_eq _ z79 (workAlign e sp79) g79)
  change Path (win os) base z79 [⟨base+316,4,[(.write,z79.sp+160,8)]⟩] _ at p79
  rw [sp79] at p79
  let z80 := op79 z79
  have mem : z80.mem = t.mem.write64 (spot s 1664) 128 := by rw [← a79];rfl
  have d : Changed s 1664 8 t.mem z80.mem := by
    rw [mem];exact stored e _ _ (by decide)
  have f : Local s z80.mem := h.fixed.next e d (by decide) (by decide) (by decide)
  have code := f.code e
  have pc80 : z80.pc = base+320 := by
    change z79.pc+4 = _
    rw [pc79,BitVec.add_assoc];rfl
  have p80 := one (s:=z80) (k:=80) code (by decide) pc80 h.live (dec80 (win os)) (op80_eq _ z80)
  let z81 := op80 z80
  have pc81 : z81.pc = base+324 := by
    change z80.pc+4 = _
    rw [pc80,BitVec.add_assoc];rfl
  have p81 := one (s:=z81) (k:=81) code (by decide) pc81 h.live (dec81 (win os)) (op81_eq _ z81)
  let z82 := op81 z81
  have pc82 : z82.pc = base+328 := by
    change z81.pc+4 = _
    rw [pc81,BitVec.add_assoc];rfl
  have p82 := one (s:=z82) (k:=82) code (by decide) pc82 h.live (dec82 (win os)) (op82_eq _ z82)
  let z83 := op82 z82
  have pc83 : z83.pc = base+332 := by
    change z82.pc+4 = _
    rw [pc82,BitVec.add_assoc];rfl
  have p83 := one (s:=z83) (k:=83) code (by decide) pc83 h.live (dec83 (win os)) (op83_eq _ z83)
  let z84 := op83 z83
  have pc84 : z84.pc = base+336 := by
    change z83.pc+4 = _
    rw [pc83,BitVec.add_assoc];rfl
  have p84 := one (s:=z84) (k:=84) code (by decide) pc84 h.live (dec84 (win os)) (op84_eq (win os) _ z84)
  refine ⟨_,p78.trans (p79.trans (p80.trans (p81.trans (p82.trans (p83.trans p84))))),⟨?_,h.live,h.sp,?_,h.dst,f,?_,?_,a79,?_,?_,
    saltKept e d (by decide) (by decide) hs,cidKept len e d (by decide) (by decide) hm⟩⟩
  · change z84.pc+(if win os then -34928 else 73424) = _
    rw [pc84,hmacPC]
    cases win os <;> simp only [Bool.false_eq_true,↓reduceIte] <;> bv_omega
  · change z84.pc+4 = _
    rw [pc84,BitVec.add_assoc];rfl
  · change t.sp+0 = _
    rw [h.sp];exact workAdd s 0
  · change t.sp+48 = _
    rw [h.sp];exact workAdd s 48
  · change t.sp+96 = _
    rw [h.sp];exact workAdd s 96
  · change z80.mem.read64 (spot s 1664) = 128
    rw [mem,word_roundtrip]

#print axioms launch
end Quic.InitialDerive.ARM64
