import Proofs.QuicReseedRISCV64Ops

noncomputable section
namespace Quic.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Reseed.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HeapFree.RISCV64 (Condition branch_effect jump)

variable {off n k j dest : Nat} {v x y d : Address}

def jumped (t : RAMMachine) (fall dst : Address) :=
  put (put (stage t fall) .nextPC dst) .PC dst

theorem stagePC (h : At p base s t off) (a : Address) :
    (stage t a).regs.get? .PC = some (offset base off) :=
  (read_put_other _ _ _ _ (by decide)).trans h.pc

theorem At.ret (h : At p base s t 130) (e : Entry p base s perm)
    (ra : t.regs.get? .x1 = some (link s)) :
    let u := jumped t (offset base 132) (link s)
    Path base t [observe (offset base 130) 130 t] u ∧
      u.regs.get? .PC = some (link s) ∧ Frame s u (writes p s) := by
  have f := stageFrame h (offset base 132)
  obtain ⟨zca,cfi⟩ := e.controls _ f
  have addr : (stage t (offset base 132)).regs.get? .x1 = some (link s) :=
    (read_put_other _ _ _ _ (by decide)).trans ra
  have effect := run_link_return _ _ _ addr (read_put _ _ _) (halfword_aligned_of_toNat _ e.ret) zca cfi
  exact ⟨h.one e site130 _ effect (read_put _ _ _),read_put _ _ _,
    frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩

def called (base : Address) (t : RAMMachine) :=
  put (put (put (stage t (offset base 102)) .nextPC (shaPC base)) .x1 (offset base 102)) .PC (shaPC base)

theorem At.call (h : At p base s t 98) (e : Entry p base s perm) :
    Path base t [observe (offset base 98) 98 t] (called base t) := by
  have f := stageFrame h (offset base 102)
  have eq : offset base 98 + (63582 : BitVec 21).signExtend 64 = shaPC base := rfl
  have al : Sail.BitVec.access (shaPC base) 0 = 0#1 :=
    halfword_aligned_of_toNat _ (by have := e.shaAlign;omega)
  have effect := jump_link (63582) _ _ (stagePC h (offset base 102)) (read_put _ _ _)
    al (e.controls _ f).1
  exact h.one e site98 (shaPC base) effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

end Quic.Reseed.RISCV64
