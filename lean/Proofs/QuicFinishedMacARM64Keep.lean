import Proofs.QuicFinishedMacARM64Resume
import Proofs.QuicSendVNAlign

namespace Quic.FinishedMac.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta Header inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


variable {delta : Address}

open Quic.ExpandLabel (collect_eq)

theorem Stable.next (h : Stable s m) (e : Entry os base s)
    (d : Changed s i n m l) (hi : i+n ≤ 1792) (pos : i < 1792)
    (sep : i+n ≤ 1680 ∨ 1776 ≤ i) : Stable s l := by
  refine ⟨h.keep.trans d.keep,?_⟩
  intro p hp
  refine Eq.trans (d.cells p ?_) (h.frame p hp)
  rcases hp with f | spill
  · exact fun hit => e.off.mp f.1 (e.stack.sub (i:=i) (j:=n) pos hi p hit)
  · rw [within,spot,e.stack.index pos,e.low]
    have := e.room
    omega

theorem Stable.permit (h : Stable s m) (e : Entry os base s) (fit : i+k ≤ 1792) :
    m.canWrite (spot s i) k = true :=
  (writable h.keep _ _).trans (e.stackWrite i k fit)

theorem Stable.read (h : Stable s m) (e : Entry os base s) (fit : i+k ≤ 1792) :
    m.canRead (spot s i) k = true := h.keep.readable _ _ (e.stackRead i k fit)

theorem Resident.keep (h : Resident base s m) (e : Entry os base s)
    (d : Changed s i n m l) (hi : i+n ≤ 1792) (sep : 1776 ≤ i) (pos : i < 1792) :
    Resident base s l := by
  refine ⟨h.stable.next e d hi pos (.inr sep),h.headers.keep e d pos (by omega) (by omega),
    (collect_eq (d.delta.payload e.stack (k:=1432) pos (by decide) (by omega))).trans h.result.key,
    fun _ a b => (d.delta.outside e.stack hi pos a).trans (h.result.frame _ a b),?_⟩
  intro q hq
  have hit := hq
  rw [digestLength] at hit
  rw [d.delta.outside e.stack hi pos (digestRange e.buffers hit).1]
  exact h.result.digest q hq

theorem Entry.digestNat (e : Entry os base s) : (tls s+616).toNat = (tls s).toNat+616 := by
  have fit : (tls s).toNat+8168 ≤ 2^64 := e.buffers.tls.bound
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt]
  · rfl
  · change (tls s).toNat+616 < 2^64
    omega

theorem Entry.alignedPair (e : Entry os base s) :
    ((spot s 1488 ||| (tls s+616)) &&& 7#64 == 0) = true := by
  apply beq_iff_eq.mpr
  apply (Quic.SendVN.pairZero _ _).mpr
  refine ⟨e.stack.mod8 (by decide) (by decide),?_⟩
  rw [e.digestNat]
  have := e.alignedTLS
  omega

end Quic.FinishedMac.ARM64
