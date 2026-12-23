import Proofs.QuicUnprotectARM64Sample
import Expected.QuicUnprotectARM64Grants
import Proofs.QuicUnprotectARM64Strong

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

structure Ready (base : Address) (s t : State) : Prop where
  pc : t.pc = childPC base
  lr : reg t 30 = base+188
  key : reg t 0 = (pointers s).hp.key
  sample : reg t 1 = (pointers s).hp.sample
  mask : reg t 2 = (pointers s).hp.mask
  held : Sampled s t

def launchLog (base : Address) : List Event :=
  [⟨base+172,4,[]⟩,⟨base+176,4,[]⟩,⟨base+180,4,[]⟩,⟨base+184,4,[]⟩]

theorem launch (e : Entry os base s) (h : Sampled s t) (pc : t.pc = base+172) :
    ∃ u, Path (win os) base t (launchLog base) u ∧ Ready base s u := by
  let v43 := t
  have c43 := pc
  have code := h.stable.code e
  have p43 := one (s:=v43) (k:=43) code (by decide) c43 h.live (dec43 (win os)) (op43_eq _ _)
  let v44 := op43 v43
  have c44 : v44.pc = base+176 := by
    change v43.pc+4 = _
    rw [c43,BitVec.add_assoc];rfl
  have p44 := one (s:=v44) (k:=44) code (by decide) c44 h.live (dec44 (win os)) (op44_eq _ _)
  let v45 := op44 v44
  have c45 : v45.pc = base+180 := by
    change v44.pc+4 = _
    rw [c44,BitVec.add_assoc];rfl
  have p45 := one (s:=v45) (k:=45) code (by decide) c45 h.live (dec45 (win os)) (op45_eq _ _)
  let v46 := op45 v45
  have c46 : v46.pc = base+184 := by
    change v45.pc+4 = _
    rw [c45,BitVec.add_assoc];rfl
  have p46 := one (s:=v46) (k:=46) code (by decide) c46 h.live (dec46 (win os)) (op46_eq _ _)
  refine ⟨op46 v46,p43.trans (p44.trans (p45.trans p46)),?_,?_,?_,?_,?_,
    h.live,h.sp,h.key,h.buf,h.pn,h.work,h.stable,h.copied⟩
  · change v46.pc+(-1368) = _
    rw [c46,BitVec.add_assoc,childPC,BitVec.sub_eq_add_neg];rfl
  · change v46.pc+4 = _
    rw [c46,BitVec.add_assoc];rfl
  · change reg t 19+32 = _
    rw [h.key];rfl
  · change reg t 24+3368 = _
    rw [h.work];rfl
  · change reg t 24+3384 = _
    rw [h.work];rfl

end Quic.Unprotect.ARM64
