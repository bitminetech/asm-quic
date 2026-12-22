import Proofs.QuicFinMessageRISCV64Save
import Proofs.QuicFinMessageMemory

noncomputable section
namespace Quic.FinMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinMessage.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem storedByte (t : RAMMachine) (p : Placement) (next a : Address) (d : BitVec 8) :
    (view p (store p t next a 1 d)).byteAt a = d := by
  change ((patchRAM (stage t next) (p.physical a + 0) ((d >>> 0).setWidth 8)).mem[
    (p.physical a).toNat]?).getD 0 = d
  simp [patchRAM_at]

theorem grant (p : Placement) (s : RAMMachine) (hi : i < 4) :
    writeAt p s (offset (dst s) i) 1 := .inr ⟨rfl,i,hi,rfl⟩

theorem spillInside (e : Entry p base s perm) (hi : i < 13) (hj : j < 8) :
    within (bottom s) 2032 (offset (slot s i) j) := by
  apply narrow e
  rw [slot,offsetPlus]
  exact (floor e).absolute (by omega)

structure Held (p : Placement) (s t : RAMMachine) (n : Nat) : Prop where
  sp : HasWord t 2 (stack s)
  arg : HasWord t 19 (dst s)
  tlsPtr : HasWord t 18 (tls s)
  init : Native.Initialized t
  slots : Slots p s t
  bytes : ∀ i < n, header[i]? = some (UInt8.ofBitVec ((view p t).byteAt (atByte (dst s) i)))
  same : ∀ a, ¬within (bottom s) 2032 a → ¬within (dst s) 4 a →
    (view p t).byteAt a = (view p s).byteAt a

abbrev tempReg (k : Nat) := xreg k ≠ .x2 ∧ xreg k ≠ .x18 ∧ xreg k ≠ .x19

theorem heldSet (_pos : At p base s (set t next k v) off) (h : Held p s t n)
    (ok : tempReg k) : Held p s (set t next k v) n :=
  ⟨h.sp.keep (Ne.symm ok.1),h.arg.keep (Ne.symm ok.2.2),h.tlsPtr.keep (Ne.symm ok.2.1),
    initializedSet h.init,h.slots,h.bytes,h.same⟩

theorem Held.call (h : Held p s t n) : Held p s (called t x y) n :=
  ⟨h.sp.call (by decide),h.arg.call (by decide),h.tlsPtr.call (by decide),
    initializedCall h.init,h.slots,h.bytes,h.same⟩

theorem Held.putByte (h : Held p s t i) (e : Entry p base s perm) (hi : i < 4)
    {d : BitVec 8} (eq : header[i]? = some (UInt8.ofBitVec d)) :
    Held p s (store p t next (offset (dst s) i) 1 d) (i+1) := by
  have unchanged (a : Address) (ne : a ≠ offset (dst s) i) :
      (view p (store p t next (offset (dst s) i) 1 d)).byteAt a = (view p t).byteAt a := by
    apply outside e (grant p s hi)
    intro j hj
    have : j = 0 := by omega
    simpa [this,offset] using ne
  refine ⟨h.sp.stored,h.arg.stored,h.tlsPtr.stored,initializedWrite h.init,?_,?_,?_⟩
  · intro j hj
    refine Eq.trans ?_ (h.slots j hj)
    apply mapped_agrees
    intro q hq
    apply unchanged
    intro same
    have loc := spillInside e hj hq
    change offset (slot s j) q = offset (dst s) i at same
    rw [same] at loc
    exact e.buffers.dst.away (i:=i) (by omega) loc
  · intro j hj
    by_cases hit : j = i
    · subst j
      change header[i]? = some (UInt8.ofBitVec ((view p _).byteAt (offset (dst s) i)))
      rw [storedByte]
      exact eq
    rw [unchanged (atByte (dst s) j) (fun w => hit (offsetInj (a:=dst s) (i:=j) (j:=i) (by omega) (by omega) w))]
    exact h.bytes j (by omega)
  · intro a ha hd
    refine (unchanged _ ?_).trans (h.same a ha hd)
    intro hit
    apply hd
    rw [hit]
    have bound : (dst s).toNat + 36 ≤ 2^64 := e.buffers.dst.bound
    exact inside (by omega) hi


end Quic.FinMessage.RISCV64
