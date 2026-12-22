import Proofs.QuicHandshakeKeysRISCV64SecretEnd
import Proofs.QuicHandshakeKeysRISCV64InstallEnd

noncomputable section
namespace Quic.HandshakeKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}

variable {off : Nat}
theorem At.upper (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 4 (.UTYPE (3,rx 11,.AUIPC))) :
    let u := set t (offset base (off+4)) 11 (offset base off + 12288)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+4) := by
  apply h.setReg e site
  let m := stage t (offset base (off+4))
  have readPC : (get_arch_pc ()).run m = .ok (offset base off) m :=
    run_read _ _ _ (stagePC h _)
  change (execute_UTYPE 3 (rx 11) .AUIPC).run m = _
  simp only [run_bind,execute_UTYPE,readPC,run_pure]
  rfl


theorem At.upper10 (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 4 (.UTYPE (3,rx 10,.AUIPC))) :
    let u := set t (offset base (off+4)) 10 (offset base off + 12288)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+4) := by
  apply h.setReg e site
  let m := stage t (offset base (off+4))
  have readPC : (get_arch_pc ()).run m = .ok (offset base off) m :=
    run_read _ _ _ (stagePC h _)
  change (execute_UTYPE 3 (rx 10) .AUIPC).run m = _
  simp only [run_bind,execute_UTYPE,readPC,run_pure]
  rfl


theorem At.upper13 (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 4 (.UTYPE (3,rx 13,.AUIPC))) :
    let u := set t (offset base (off+4)) 13 (offset base off + 12288)
    Path base t [observe (offset base off) off t] u ∧ At p base s u (off+4) := by
  apply h.setReg e site
  let m := stage t (offset base (off+4))
  have readPC : (get_arch_pc ()).run m = .ok (offset base off) m :=
    run_read _ _ _ (stagePC h _)
  change (execute_UTYPE 3 (rx 13) .AUIPC).run m = _
  simp only [run_bind,execute_UTYPE,readPC,run_pure]
  rfl


def invoked (base target : Address) (fall : Nat) (t : RAMMachine) :=
  put (put (put (stage t (offset base fall)) .nextPC target) .x1 (offset base fall)) .PC target

theorem At.invoke {target : Address} (even : target.toNat % 2 = 0) {off : Nat} {delta : BitVec 21} (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 4 (.JAL (delta,rx 1)))
    (eq : offset base off + delta.signExtend 64 = target) :
    Path base t [observe (offset base off) off t] (invoked base target (off+4) t) := by
  have f := stageFrame h (offset base (off+4))
  have al : Sail.BitVec.access target 0 = 0#1 :=
    halfword_aligned_of_toNat _ (by omega)
  rw [← eq] at al
  have effect := jump_link delta _ _ (stagePC h (offset base (off+4))) (read_put _ _ _)
    al (e.controls _ f).1
  rw [eq] at effect
  exact h.one e site target effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem invokedWord {target : Address} {k fall : Nat} {v : Address} (h : HasWord t k v) (diff : xreg k ≠ .x1) :
    HasWord (invoked base target fall t) k v := by
  simpa only [HasWord,invoked,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ diff,read_put_other _ _ _ _ (noNext k)] using h



theorem alignedCalls (e : Entry p base s perm) :
    (secretPC base).toNat % 2 = 0 ∧ (installPC base).toNat % 2 = 0 ∧ (extractPC base).toNat % 2 = 0 ∧
    (expandPC base).toNat % 2 = 0 := by
  have := e.aligned
  have := e.extent
  simp [secretPC,installPC,extractPC,expandPC,BitVec.toNat_sub,BitVec.toNat_add]
  omega

theorem Resident.move (h : Resident p base s t) (mem : u.mem = t.mem)
    (sp : HasWord u 2 (stack s)) (owner : HasWord u 9 (conn s)) (block : HasWord u 18 (tls s))
    (init : Native.Initialized u) (frame : Frame s u (writes p s)) : Resident p base s u := by
  refine ⟨sp,owner,block,init,?_,frame,?_⟩
  · intro i hi
    unfold view
    rw [mem]
    exact h.slots i hi
  · unfold view
    rw [mem]
    exact h.effect

end Quic.HandshakeKeys.RISCV64
