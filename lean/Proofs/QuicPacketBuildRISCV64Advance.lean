import Proofs.QuicPacketBuildRISCV64MoveUtil

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}



variable {x y n : Address}
structure Three (s : RAMMachine) (x y n : Address) : Prop where
  dst : HasWord s 10 x
  src : HasWord s 11 y
  left : HasWord s 12 n

theorem Three.skip {pos : Nat} {b : Address} (h : Three s x y n) :
    Three (skipStep b pos s) x y n :=
  ⟨h.dst.skip,h.src.skip,h.left.skip⟩

theorem HasWord.jump {k off : Nat} {base v : Address} {dest : Address} (h : HasWord s k v) :
    HasWord (jumpStep base off s dest) k v :=
  jump_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem Three.jump {pos : Nat} {b d : Address} (h : Three s x y n) :
    Three (jumpStep b pos s d) x y n :=
  ⟨h.dst.jump,h.src.jump,h.left.jump⟩

theorem Three.move {pos dst : Nat} {b d : Address} (h : Three s x y n)
    (ne : dst = 13 ∨ dst = 14 ∨ dst = 15) :
    Three (regStep b pos s dst d) x y n := by
  rcases ne with rfl|rfl|rfl <;>
    exact ⟨h.dst.regKeep (by decide),h.src.regKeep (by decide),h.left.regKeep (by decide)⟩

theorem Three.store {pos w : Nat} {b ptr : Address} {d : BitVec (8*w)} (h : Three s x y n) :
    Three (storeStep b pos s ptr w d) x y n :=
  ⟨h.dst.storeKeep,h.src.storeKeep,h.left.storeKeep⟩

theorem Three.see11 (h : Three s x y n) : reg s .x11 = y := by
  have eq : s.regs.get? .x11 = some y := h.src
  simp [reg,eq]

theorem Steady.chain (h : Steady s t) {u : RAMMachine} (d : Steady t u) :
    Steady s u := fun j hj => (d _ hj).trans (h _ hj)

theorem wordBack (x : Address) : x + sign_extend (m := 64) (-8 : BitVec 12) = x - 8 := by
  rw [BitVec.sub_eq_add_neg];rfl

theorem byteBack (x : Address) : x + sign_extend (m := 64) (-1 : BitVec 12) = x - 1 := by
  rw [BitVec.sub_eq_add_neg];rfl


end Quic.PacketBuild.RISCV64
