import Proofs.QuicInitialDeriveRISCV64Hold

noncomputable section
namespace Quic.InitialDerive.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialDerive.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


theorem At.upper (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 4 (.UTYPE (1,rx 11,.AUIPC))) :
    let u := set t (offset base (off+4)) 11 (offset base off + 4096)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+4) := by
  apply h.setReg e site
  let m := stage t (offset base (off+4))
  have readPC : (get_arch_pc ()).run m = .ok (offset base off) m :=
    run_read _ _ _ (stagePC h _)
  change (execute_UTYPE 1 (rx 11) .AUIPC).run m = _
  simp only [run_bind,execute_UTYPE,readPC,run_pure]
  rfl

theorem addEven (e : Entry p base s perm) (al : i % 2 = 0) :
    (offset base i).toNat % 2 = 0 := by
  have := e.aligned
  rw [offset,BitVec.toNat_add,BitVec.toNat_ofNat];omega

theorem subEven (e : Entry p base s perm) (al : i % 2 = 0) :
    (base - BitVec.ofNat 64 i).toNat % 2 = 0 := by
  have := e.aligned
  rw [BitVec.toNat_sub,BitVec.toNat_ofNat];omega

end Quic.InitialDerive.RISCV64
