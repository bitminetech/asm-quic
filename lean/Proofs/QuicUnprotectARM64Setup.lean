import Proofs.QuicUnprotectGather
import Proofs.QuicInstallKeysARM64Grants
import Proofs.QuicUnprotectARM64Width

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


open Quic.InstallKeys.ARM64 (wordRead)

structure Pointed (base : Address) (s t : State) : Prop where
  pc : t.pc = base+224
  live : t.status = .Running
  sp : t.sp = stack s
  buf : reg t 20 = reg s 1
  pn : reg t 21 = reg s 2
  work : reg t 24 = reg s 4
  width : reg t 26 = size (pointers s) s.mem.read8
  dst : reg t 0 = (pointers s).hp.sample
  count : reg t 1 = (pointers s).count
  mask : reg t 2 = (pointers s).hp.mask
  stable : Stable s t.mem
  masked : Masked (bottom s) 1728 (pointers s) s.mem.read8 t.mem.read8

def pointLog (base : Address) : List Event :=
  [⟨base+212,4,[]⟩,⟨base+216,4,[]⟩,⟨base+220,4,[]⟩]

theorem pointPath (e : Entry os base s) (h : Sized base s t) :
    ∃ u, Path (win os) base t (pointLog base) u ∧ Pointed base s u := by
  let v53 := t
  have c53 := h.pc
  have code := h.stable.code e
  have p53 := one (s:=v53) (k:=53) code (by decide) c53 h.live (dec53 (win os)) (op53_eq _ _)
  let v54 := op53 v53
  have c54 : v54.pc = base+216 := by
    change v53.pc+4 = _
    rw [c53,BitVec.add_assoc];rfl
  have p54 := one (s:=v54) (k:=54) code (by decide) c54 h.live (dec54 (win os)) (op54_eq _ _)
  let v55 := op54 v54
  have c55 : v55.pc = base+220 := by
    change v54.pc+4 = _
    rw [c54,BitVec.add_assoc];rfl
  have p55 := one (s:=v55) (k:=55) code (by decide) c55 h.live (dec55 (win os)) (op55_eq _ _)
  let v56 := op55 v55
  have c56 : v56.pc = base+224 := by
    change v55.pc+4 = _
    rw [c55,BitVec.add_assoc];rfl
  have dst : reg v56 0 = (pointers s).hp.sample := by
    change reg t 24+3368 = _
    rw [h.work];rfl
  refine ⟨v56,p53.trans (p54.trans p55),c56,h.live,h.sp,h.buf,h.pn,h.work,h.width,dst,?_,?_,h.stable,h.masked⟩
  · change reg v56 0+8 = _
    rw [dst];rfl
  · change reg t 24+3384 = _
    rw [h.work];rfl

end Quic.Unprotect.ARM64
