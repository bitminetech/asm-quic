import Proofs.QuicUnprotectFields
import Proofs.QuicUnprotectARM64Pair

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


open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope}


theorem awidth (x y : BitVec 8) :
    (((((x.setWidth 64 ^^^ y.setWidth 64).setWidth 32).setWidth 64) &&& 3#64) + 1) = lowWidth x y := by
  simp [lowWidth]

#print axioms awidth

structure Sized (base : Address) (s t : State) : Prop where
  pc : t.pc = base+212
  live : t.status = .Running
  sp : t.sp = stack s
  buf : reg t 20 = reg s 1
  pn : reg t 21 = reg s 2
  work : reg t 24 = reg s 4
  width : reg t 26 = size (pointers s) s.mem.read8
  stable : Stable s t.mem
  masked : Masked (bottom s) 1728 (pointers s) s.mem.read8 t.mem.read8

def widthLog (base : Address) (s : State) : List Event :=
  [⟨base+188,4,[]⟩,⟨base+192,4,[(.read,reg s 1,1)]⟩,⟨base+196,4,[(.read,reg s 4+3384,1)]⟩,
    ⟨base+200,4,[]⟩,⟨base+204,4,[]⟩,⟨base+208,4,[]⟩]

theorem widthPath (e : Entry os base s) (h : Resumed base s t) (fit : (pointers s).fits) :
    ∃ u, Path (win os) base t (widthLog base s) u ∧ Sized base s u := by
  have code := h.stable.code e
  have p47 := one (s:=t) (k:=47) code (by decide) h.pc h.live (dec47 (win os)) (op47_eq _ _)
  rw [op47,h.zero,if_neg (by decide : ¬ ((0:Address) != 0) = true)] at p47
  let v48 := {t with pc := t.pc+4}
  have c48 : v48.pc = base+192 := by
    change t.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have first : t.mem.canRead (reg t 20) 1 = true := by
    apply h.stable.keep.readable
    rw [h.buf]
    have bound : (reg s 2).toNat+20 ≤ (reg s 3).toNat := fit
    simpa [offset] using e.packetRead 0 1 (by omega)
  have mask : t.mem.canRead (reg t 24+3384) 1 = true := by
    apply h.stable.keep.readable
    rw [h.work];exact e.workRead 3384 1 (by decide)
  have p48 := one (s:=v48) (k:=48) code (by decide) c48 h.live (dec48 (win os)) (op48_eq _ _ first)
  let v49 := op48 v48
  have c49 : v49.pc = base+196 := by
    change v48.pc+4 = _
    rw [c48,BitVec.add_assoc];rfl
  have p49 := one (s:=v49) (k:=49) code (by decide) c49 h.live (dec49 (win os)) (op49_eq _ _ mask)
  let v50 := op49 v49
  have c50 : v50.pc = base+200 := by
    change v49.pc+4 = _
    rw [c49,BitVec.add_assoc];rfl
  have p50 := one (s:=v50) (k:=50) code (by decide) c50 h.live (dec50 (win os)) (op50_eq _ _)
  let v51 := op50 v50
  have c51 : v51.pc = base+204 := by
    change v50.pc+4 = _
    rw [c50,BitVec.add_assoc];rfl
  have p51 := one (s:=v51) (k:=51) code (by decide) c51 h.live (dec51 (win os)) (op51_eq _ _)
  let v52 := op51 v51
  have c52 : v52.pc = base+208 := by
    change v51.pc+4 = _
    rw [c51,BitVec.add_assoc];rfl
  have p52 := one (s:=v52) (k:=52) code (by decide) c52 h.live (dec52 (win os)) (op52_eq _ _)
  let v53 := op52 v52
  have c53 : v53.pc = base+212 := by
    change v52.pc+4 = _
    rw [c52,BitVec.add_assoc];rfl
  change Path _ _ _ [⟨base+192,4,[(.read,reg t 20,1)]⟩] _ at p48
  change Path _ _ _ [⟨base+196,4,[(.read,reg t 24+3384,1)]⟩] _ at p49
  rw [h.buf] at p48
  rw [h.work] at p49
  refine ⟨v53,(p47.trans (p48.trans (p49.trans (p50.trans (p51.trans p52))))),c53,h.live,h.sp,h.buf,h.pn,h.work,?_,h.stable,h.masked⟩
  change (((((t.mem.read8 (reg t 20)).setWidth 64 ^^^
    (t.mem.read8 (reg t 24+3384)).setWidth 64).setWidth 32).setWidth 64) &&& 3#64) + 1 = _
  rw [h.buf,h.work,awidth]
  exact h.masked.width e.buffers fit

#print axioms widthPath
end Quic.Unprotect.ARM64
