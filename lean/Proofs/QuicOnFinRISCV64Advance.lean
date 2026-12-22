import Proofs.QuicOnFinRISCV64Part

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


structure Advanced (p : Placement) (base : Address) (s t : RAMMachine) (i : Nat) : Prop where
  pos : At p base s t 108
  saved : Staged p base s t (i+1)
  src : HasWord t 10 (offset (wire s) (i+1))
  output : HasWord t 11 (slot s 14)
  dst : HasWord t 5 (offset (slot s 18) (i+1))
  remaining : HasWord t 6 (BitVec.ofNat 64 (32 - (i+1)))

theorem advance (e : Entry p base s perm) (r : Part p base s t i) (hi : i < 32) :
    ∃ u, Path base t [quiet base 102,quiet base 104,quiet base 106] u ∧ Advanced p base s u i := by
  have c := r.pos
  have hc := r.saved
  obtain ⟨p102,d⟩ := c.addi e r.src
    (.inr (valid 10 (by decide))) 10 (valid 10 (by decide)) 1 site102
  have inc (a : Address) : offset a i + sign_extend (m:=64) (1 : BitVec 12) = offset a (i+1) :=
    offsetPlus a i 1
  rw [inc (wire s)] at p102 d
  have hd := stagedSet d hc (by decide)
  obtain ⟨p104,f⟩ := d.addi e (carried d r.dst (by decide))
    (.inr (valid 5 (by decide))) 5 (valid 5 (by decide)) 1 site104
  rw [inc (slot s 18)] at p104 f
  have hf := stagedSet f hd (by decide)
  have left := carried f (carried d r.remaining (by decide)) (by decide)
  obtain ⟨p106,g⟩ := f.addi e left (.inr (valid 6 (by decide))) 6 (valid 6 (by decide)) (-1) site106
  have sub : BitVec.ofNat 64 (32 - i) + sign_extend (m:=64) (-1 : BitVec 12) =
      BitVec.ofNat 64 (32 - (i+1)) := by
    rw [show 32 - i = 32 - (i+1)+1 by omega,BitVec.ofNat_add,BitVec.add_assoc]
    exact BitVec.add_zero _
  rw [sub] at p106 g
  have hg := stagedSet g hf (by decide)
  have src := carried g (carried f (written d (by decide)) (by decide)) (by decide)
  have out := carried g (carried f (carried d r.output (by decide))
    (by decide)) (by decide)
  have dst' := carried g (written f (by decide)) (by decide)
  have rem := written g (by decide)
  exact ⟨_,p102.trans (p104.trans p106),g,hg,src,out,dst',rem⟩

end Quic.OnFin.RISCV64
