import Proofs.QuicInitialDeriveRISCV64Salt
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


def saltReloadLog (base : Address) (s : RAMMachine) :=
  [touch base 82 false (slot s 51) 8,quiet base 84]

theorem saltReload (e : Entry p base s perm) (pos : At p base s t 82) (h : Held p s t) :
    ∃ u, Path base t (saltReloadLog base s) u ∧ At p base s u 132 ∧ Held p s u ∧ u.mem = t.mem := by
  obtain ⟨p82,a84⟩ := pos.load8 e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 408 site82
    (d:=slot s 51) rfl (.inl (slotGrant e (by decide))) (slotAligned e (by decide))
  have obs (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 82) 82 u = touch base 82 false (slot s 51) 8 := by
    rw [show slot s 51 = reg u .x2+408 by rw [reg2 sp];rfl];rfl
  rw [obs _ h.sp] at p82
  obtain ⟨p84,a132⟩ := a84.go e 48 site84 (dest:=132) (by unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
  exact ⟨_,p82.trans p84,a132,(heldSet a84 h (by decide)).jump,rfl⟩

def cidReloadLog (base : Address) (s : RAMMachine) :=
  [touch base 172 false (slot s 51) 8,quiet base 174]

theorem cidReload (e : Entry p base s perm) (pos : At p base s t 172) (h : Held p s t) :
    ∃ u, Path base t (cidReloadLog base s) u ∧ At p base s u 222 ∧ Held p s u ∧ u.mem = t.mem := by
  obtain ⟨p172,a174⟩ := pos.load8 e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 408 site172
    (d:=slot s 51) rfl (.inl (slotGrant e (by decide))) (slotAligned e (by decide))
  have obs (u : RAMMachine) (sp : HasWord u 2 (stack s)) :
      observe (offset base 172) 172 u = touch base 172 false (slot s 51) 8 := by
    rw [show slot s 51 = reg u .x2+408 by rw [reg2 sp];rfl];rfl
  rw [obs _ h.sp] at p172
  obtain ⟨p174,a222⟩ := a174.go e 48 site174 (dest:=222) (by unfold offset;rw [BitVec.add_assoc];rfl) (by decide)
  exact ⟨_,p172.trans p174,a222,(heldSet a174 h (by decide)).jump,rfl⟩

end Quic.InitialDerive.RISCV64
