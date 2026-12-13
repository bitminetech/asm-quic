import Proofs.QuicRecvPNARM64Scan
import Proofs.QuicRecvPNGeometry

namespace Quic.RecvPN.ARM64

open Arm64 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 20000

theorem loadedReady {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) : Ready l s.machine := by
  refine ⟨loaded.recvText, loaded.running, fun j => ?_⟩
  apply receiverNotReturn loaded.geom
  have bound := j.isLt
  have length : (Linked.recvCode os.profile).bytes.length = 280 := by cases os <;> decide
  rw [length]
  omega

theorem frameBytes {os : OS} : privateStackSize os.profile = 112 := by
  cases os <;> rfl

theorem frameAligned {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) :
    ((localStack os.profile s.machine.sp).base.toNat % 16 = 0) := by
  have base := loaded.geom.stackBase
  have aligned := loaded.geom.stackAligned
  have notX86 : x86Profile os.profile = false := by cases os <;> rfl
  rw [frameBytes] at base
  rw [notX86] at aligned
  simp only [localStack, stackRegion, frameBytes]
  change (s.machine.sp - 112#64).toNat % 16 = 0
  rw [BitVec.toNat_sub_of_le (by exact base)]
  change (s.machine.sp.toNat - 112) % 16 = 0
  have split : s.machine.sp.toNat - 112 + 112 = s.machine.sp.toNat := Nat.sub_add_cancel base
  have modulo := congrArg (fun n : Nat => n % 16) split
  simpa [Nat.add_mod, aligned] using modulo

theorem frameWritable {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {off : Nat} (bound : off + 8 ≤ 112) :
    s.machine.mem.canWrite (addr (localStack os.profile s.machine.sp).base off) 8 = true :=
  loaded.write _ _ (Or.inl rfl) (Or.inr (Or.inr (stackPayloadFits loaded.geom (by decide)
    (by rw [frameBytes]; exact bound))))

theorem frameReadable {os : OS} {l : Load os.profile} {s : Guest}
    (loaded : Loaded os l s) {off : Nat} (bound : off + 8 ≤ 112) :
    s.machine.mem.canRead (addr (localStack os.profile s.machine.sp).base off) 8 = true := by
  apply loaded.read _ _ (Or.inl rfl)
  apply Or.inr
  apply Or.inr
  apply fitsAt (loaded.geom.valid _ (by simp)) (by decide)
  change off + 8 ≤ privateStackSize os.profile + os.profile.stack
  rw [frameBytes]
  omega

end Quic.RecvPN.ARM64
