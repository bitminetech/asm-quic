import Proofs.QuicInitialDeriveRISCV64Issued

noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within Delta plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}



open Quic.ExpandLabel (collect collect_eq)
variable {done : List UInt8} {side : Side} {ra start : Nat} {target : Address}

theorem Phase.advance (_pos : At p base s (set t next k v) off) (h : Phase p base s t start done)
    (ok : xreg k ≠ .x2 ∧ xreg k ≠ .x18) : Phase p base s (set t next k v) off done :=
  ⟨_pos,h.sp.keep (Ne.symm ok.1),h.outPtr.keep (Ne.symm ok.2),initializedSet h.init,h.slots,h.progress,h.seed⟩

theorem Phase.issue (h : Phase p base s t start done)
    (frame : Frame s (called t x y) (writes p s))
    (link : (called t x y).regs.get? .x1 = some (offset base ra)) :
    Issued p base s (called t x y) ra done :=
  ⟨frame,h.sp.call (by decide),link,h.outPtr.call (by decide),initializedCall h.init,h.slots,h.progress,h.seed⟩

theorem expandArgs
    (h10 : HasWord t 10 (slot s 26)) (h11 : HasWord t 11 (atByte (pointers base s).pool side.offset))
    (h12 : HasWord t 12 9) (h13 : HasWord t 13 0) (h14 : HasWord t 14 0)
    (h15 : HasWord t 15 32) (h16 : HasWord t 16 (slot s 30)) :
    Quic.ExpandLabel.RISCV64.pointers t =
      InitialDerive.expand (pointers base s) (slot s 26) (slot s 30) side := by
  change t.regs.get? .x10 = some (slot s 26) at h10
  change t.regs.get? .x11 = some (atByte (pointers base s).pool side.offset) at h11
  change t.regs.get? .x12 = some 9 at h12
  change t.regs.get? .x13 = some 0 at h13
  change t.regs.get? .x14 = some 0 at h14
  change t.regs.get? .x15 = some 32 at h15
  change t.regs.get? .x16 = some (slot s 30) at h16
  simp [Quic.ExpandLabel.RISCV64.pointers,h10,h11,h12,h13,h14,h15,h16,InitialDerive.expand]

theorem deriveArgs (h10 : HasWord t 10 (slot s 30))
    (h11 : HasWord t 11 (atByte (dst s) side.start)) :
    Quic.DeriveKeys.RISCV64.pointers (derivePC base) t =
      InitialDerive.derive (pointers base s) (slot s 30) side := by
  change t.regs.get? .x10 = some (slot s 30) at h10
  change t.regs.get? .x11 = some (atByte (dst s) side.start) at h11
  have pool : derivePC base+4150 = atByte (base+3872) 38 := by unfold derivePC atByte;bv_omega
  simp only [Quic.DeriveKeys.RISCV64.pointers,Quic.DeriveKeys.RISCV64.srcPtr,
    Quic.DeriveKeys.RISCV64.dstPtr,h10,h11,pool]
  rfl

end Quic.InitialDerive.RISCV64
