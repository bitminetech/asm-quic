import Proofs.QuicFinishedMacRISCV64Grants

noncomputable section
namespace Quic.FinishedMac.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.FinishedMac.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Quic.HkdfExtract (Header)

structure Resident (p : Placement) (s t : RAMMachine) : Prop where
  sp : HasWord t 2 (stack s)
  tlsPtr : HasWord t 18 (tls s)
  outPtr : HasWord t 20 (dst s)
  init : Native.Initialized t
  slots : Slots p s t
  headers : Headers p s t

theorem Resident.spEq (r : Resident p s t) : stackPointer t = stack s := by
  have h : t.regs.get? .x2 = some (stack s) := r.sp
  simp [stackPointer,h]

theorem Resident.set (r : Resident p s t) (hi : tempReg k) :
    Resident p s (RISCV64.set t next k v) :=
  ⟨r.sp.keep (Ne.symm hi.1),r.tlsPtr.keep (Ne.symm hi.2.2.1),r.outPtr.keep (Ne.symm hi.2.1),
    initializedSet r.init,r.slots,r.headers.salt,r.headers.ikm⟩

theorem Resident.call (r : Resident p s t) : Resident p s (called t x y) :=
  ⟨r.sp.call (by decide),r.tlsPtr.call (by decide),r.outPtr.call (by decide),
    initializedCall r.init,r.slots,r.headers.salt,r.headers.ikm⟩

def Protected (p : Placement) (s t u : RAMMachine) :=
  ∀ i < 192, (i < 136 ∨ 168 ≤ i) →
    (view p u).byteAt (offset (stack s) i) = (view p t).byteAt (offset (stack s) i)

theorem Resident.resume (r : Resident p s t)
    (sp : u.regs.get? .x2 = t.regs.get? .x2)
    (regs : ∀ i < 13, savedGpr u i = savedGpr t i)
    (init : Native.Initialized u) (keep : Protected p s t u) : Resident p s u := by
  have same (k : Nat) (fit : k+8 ≤ 192) (ok : k+8 ≤ 136 ∨ 168 ≤ k) :
      rd p u (offset (stack s) k) = rd p t (offset (stack s) k) := by
    apply mapped_agrees
    intro j hj
    rw [addOffset]
    exact keep _ (by omega) (by omega)
  have head (k : Nat) (fit : k+24 ≤ 192) (ok : k+24 ≤ 136 ∨ 168 ≤ k)
      (hd : Header (rd p t) (offset (stack s) k)) : Header (rd p u) (offset (stack s) k) := by
    apply hd.keep
    intro q hq
    change rd p u (offset (offset (stack s) k) (8*q)) = rd p t (offset (offset (stack s) k) (8*q))
    rw [offsetPlus]
    exact same _ (by omega) (by omega)
  refine ⟨sp.trans r.sp,(regs 3 (by decide)).trans r.tlsPtr,(regs 5 (by decide)).trans r.outPtr,
    init,?_,head 112 (by decide) (by decide) r.headers.salt,head 168 (by decide) (by decide) r.headers.ikm⟩
  intro i hi
  exact (same (8 * i) (by omega) (by omega)).trans (r.slots i hi)

theorem localAddr (s : RAMMachine) (i : Nat) : offset (stack s) i = offset (bottom s) (1520 + i) := by
  rw [← stackAt];exact offsetPlus _ _ _

theorem ownRegion (fit : k+n ≤ 1920) (hit : owns p (offset (bottom s) k) n i) :
    writes p s i := by
  obtain ⟨j,hj,eq⟩ := hit
  rw [addOffset] at eq
  exact .inl ⟨k+j,by omega,eq⟩

end Quic.FinishedMac.RISCV64
