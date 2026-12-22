import Proofs.QuicOnFinRISCV64Copy

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 5000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


def stepLog (base : Address) (s : RAMMachine) (i : Nat) :=
  [touch base 94 false (offset (wire s) i) 1,touch base 98 true (offset (slot s 18) i) 1,
    quiet base 102,quiet base 104,quiet base 106,quiet base 108]

theorem value10 (h : HasWord t 10 v) : reg t .x10 = v := by
  change t.regs.get? .x10 = some v at h
  simp [reg,h]

theorem value5 (h : HasWord t 5 v) : reg t .x5 = v := by
  change t.regs.get? .x5 = some v at h
  simp [reg,h]

structure Part (p : Placement) (base : Address) (s t : RAMMachine) (i : Nat) : Prop where
  pos : At p base s t 102
  saved : Staged p base s t (i+1)
  src : HasWord t 10 (offset (wire s) i)
  output : HasWord t 11 (slot s 14)
  dst : HasWord t 5 (offset (slot s 18) i)
  remaining : HasWord t 6 (BitVec.ofNat 64 (32 - i))

theorem copyPart (e : Entry p base s perm) (h : Loop p base s t i) (hi : i < 32)
    (ok : Quic.OnFin.length (pointers base s) = 32) :
    ∃ u, Path base t [touch base 94 false (offset (wire s) i) 1,touch base 98 true (offset (slot s 18) i) 1] u ∧ Part p base s u i := by
  have pos := h.pos
  rw [if_pos hi] at pos
  have validInput : i < Quic.OnFin.length (pointers base s) := by omega
  have allow : readAt p s (offset (wire s) i) 1 := by
    apply Or.inr
    refine ⟨rfl,i,?_,rfl⟩
    change i < (stop s - wire s).toNat
    change i < (stop s - wire s).toNat at validInput
    exact validInput
  obtain ⟨p94,b⟩ := pos.load1 e h.src (.inr (valid 10 (by decide))) 7 (valid 7 (by decide))
    0 site94 (BitVec.add_zero _) allow (Nat.mod_one _)
  have obs : observe (offset base 94) 94 t = touch base 94 false (offset (wire s) i) 1 := by
    simp [observe,touch,value10 h.src]
  rw [obs] at p94
  have hb := stagedSet b h.saved (by decide)
  have dst := carried b h.dst (by decide)
  obtain ⟨p98,c⟩ := b.store1 e dst (written b (by decide))
    (.inr (valid 5 (by decide))) (.inr (valid 7 (by decide))) 0 site98
    (BitVec.add_zero _) (grantByte p s hi) (Nat.mod_one _)
  have seen : ∀ q, HasWord q 5 (offset (slot s 18) i) →
      observe (offset base 98) 98 q = touch base 98 true (offset (slot s 18) i) 1 := by
    intro q arg
    simp [observe,touch,value5 arg]
  rw [seen _ dst] at p98
  have byte : (((mappedBytes (view p t) (offset (wire s) i) 1).zeroExtend 64).setWidth (8*1)) =
      (view p s).byteAt (offset (wire s) i) := by
    have eq : (view p t).byteAt (offset (wire s) i) = (view p s).byteAt (offset (wire s) i) :=
      h.saved.data _ (e.buffers.wire.away validInput)
    simp [mappedBytes,eq]
  have hc := hb.putByte (next:=offset base 102) e hi byte
  exact ⟨_,p94.trans p98,c,hc,(carried b h.src (by decide)).stored,
    (carried b h.output (by decide)).stored,dst.stored,(carried b h.remaining (by decide)).stored⟩

end Quic.OnFin.RISCV64
