import Proofs.QuicMaybeKeyUpdateRISCV64Ops

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HeapFree.RISCV64 (Condition branch_effect jump)

variable {off n k j dest : Nat} {v x y d : Address}

def jumped (t : RAMMachine) (fall dst : Address) :=
  put (put (stage t fall) .nextPC dst) .PC dst

def skipped (t : RAMMachine) (fall : Address) := put (stage t fall) .PC fall

theorem HasWord.jump (h : HasWord t k v) : HasWord (jumped t x y) k v := by
  simpa only [HasWord,jumped,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ (noNext k)] using h

theorem HasWord.skip (h : HasWord t k v) : HasWord (skipped t x) k v := by
  simpa only [HasWord,skipped,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ (noNext k)] using h

theorem stagePC (h : At p base s t off) (a : Address) :
    (stage t a).regs.get? .PC = some (offset base off) :=
  (read_put_other _ _ _ _ (by decide)).trans h.pc

theorem At.ret (h : At p base s t 144) (e : Entry p base s perm)
    (ra : t.regs.get? .x1 = some (link s)) :
    let u := jumped t (offset base 146) (link s)
    Path base t [observe (offset base 144) 144 t] u ∧
      u.regs.get? .PC = some (link s) ∧ AccessFrame s u (writes p s) := by
  have f := stageFrame h (offset base 146)
  obtain ⟨zca,cfi⟩ := e.controls _ f
  have addr : (stage t (offset base 146)).regs.get? .x1 = some (link s) :=
    (read_put_other _ _ _ _ (by decide)).trans ra
  have effect := run_link_return _ _ _ addr (read_put _ _ _) (halfword_aligned_of_toNat _ e.ret) zca cfi
  exact ⟨h.one e site144 _ effect (read_put _ _ _),read_put _ _ _,
    accessPut (accessPut f .nextPC _ rfl) .PC _ rfl⟩

end Quic.MaybeKeyUpdate.RISCV64
