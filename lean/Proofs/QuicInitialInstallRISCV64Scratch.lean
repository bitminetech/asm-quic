import Proofs.QuicInitialInstallRISCV64Copy
noncomputable section
namespace Quic.InitialInstall.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialInstall.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HkdfExtract (plus)

open Quic.InstallKeys (Direction)
open Quic.InstallKeys.RISCV64 (wordRead)
variable {d : Direction} {done : List UInt8}

abbrev tempReg (k : Nat) :=
  xreg k ≠ .x2 ∧ xreg k ≠ .x9 ∧ xreg k ≠ .x18 ∧ xreg k ≠ .x19 ∧ xreg k ≠ .x20

theorem heldSet (_pos : At p base s (set t next k v) off) (h : Held p base s t done)
    (ok : tempReg k) : Held p base s (set t next k v) done :=
  ⟨h.data,h.sp.keep (Ne.symm ok.1),h.connPtr.keep (Ne.symm ok.2.1),h.slots,
    h.space.keep (Ne.symm ok.2.2.1),h.client.keep (Ne.symm ok.2.2.2.1),
    h.server.keep (Ne.symm ok.2.2.2.2)⟩

theorem Held.skip (h : Held p base s t done) : Held p base s (skipped t x) done :=
  ⟨h.data,h.sp.skip,h.connPtr.skip,h.slots,h.space.skip,h.client.skip,h.server.skip⟩

theorem Held.jump (h : Held p base s t done) : Held p base s (jumped t x y) done :=
  ⟨h.data,h.sp.jump,h.connPtr.jump,h.slots,h.space.jump,h.client.jump,h.server.jump⟩

theorem Held.call (h : Held p base s t done) : Held p base s (called t x y) done :=
  ⟨h.data,h.sp.call (by decide),h.connPtr.call (by decide),h.slots,
    h.space.call (by decide),h.client.call (by decide),h.server.call (by decide)⟩

theorem scratch (e : Entry p base s perm) (h : Held p base s t done) (len : done.length ≤ 96)
    (hi : i < 28) (lo : 26 ≤ i) :
    Held p base s (store p t next (slot s i) 8 v) done := by
  refine ⟨?_,h.sp.stored,h.connPtr.stored,Slots.save e h.slots (by omega) hi,
    h.space.stored,h.client.stored,h.server.stored⟩
  apply h.data.keep e.buffers (total e) (by decide) len
  · intro a far
    apply outside e (slotGrant e hi)
    intro j hj eq
    apply far
    rw [eq]
    apply narrow e
    rw [slot,offsetPlus]
    exact (floor e).absolute (i:=8 * i + j) (by omega)
  · intro a hit
    apply outside e (slotGrant e hi)
    intro j hj eq
    rw [eq,slot,offsetPlus] at hit
    rw [← stackAt] at hit
    change within (atByte (bottom s) 2160) 96 (atByte (atByte (bottom s) 2048) (8 * i + j)) at hit
    rw [plus,within,(total e).index (by decide),(total e).index (by omega)] at hit
    omega

end Quic.InitialInstall.RISCV64
