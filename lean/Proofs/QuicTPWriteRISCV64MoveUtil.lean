import Proofs.QuicTPWriteRISCV64MoveSites

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

variable {i off : Nat}

theorem validReg (n : Nat) (h : n ∈ [1,2,5,6,7,8,9,10,11,12,13,14,15,18,19,20,21,22,23,24,25,26,27,28,29,30,31]) :
    ValidReg n := by simpa [ValidReg] using h

theorem HasWord.regKeep {s : RAMMachine} {k dst off : Nat} {v w base : Address}
    (h : HasWord s k w) (diff : xreg k ≠ xreg dst) :
    HasWord (regStep base off s dst v) k w :=
  regStep_keeps h diff (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem HasWord.storeKeep {s : RAMMachine} {k off n : Nat} {w base p : Address} {data : BitVec (8*n)}
    (h : HasWord s k w) : HasWord (storeStep base off s p n data) k w :=
  store_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem HasWord.skip {k off : Nat} {base v : Address}  (h : HasWord s k v) :
    HasWord (skipStep base off s) k v :=
  skip_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem HasWord.jump {k off : Nat} {base v : Address} {dest : Address} (h : HasWord s k v) :
    HasWord (jumpStep base off s dest) k v :=
  jump_keeps h (by unfold xreg; split <;> decide) (by unfold xreg; split <;> decide)

theorem reg10 {v : Address} (h : HasWord s 10 v) : reg s .x10 = v := by
  change s.regs.get? .x10 = some v at h
  simp [reg,h]

theorem moveMem (a : Invocation) (s : RAMMachine) (base : Address) (off reg : Nat) (value : Address) :
    bytes a (regStep base off s reg value) = bytes a s := rfl

def Steady (s t : RAMMachine) : Prop :=
  ∀ j, ¬ (ScratchRegister j ∨ j = .x1) → t.regs.get? j = s.regs.get? j

theorem Steady.refl (s : RAMMachine) : Steady s s := fun _ _ => rfl

theorem Steady.sp (h : Steady s t) {x : Address} (sp : HasWord s 2 x) : HasWord t 2 x :=
  (h .x2 (by simp [ScratchRegister])).trans sp

theorem Steady.move {pos dst : Nat} {d b : Address} (h : Steady s t)
    (yes : ScratchRegister (xreg dst)) : Steady s (regStep b pos t dst d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (.inl (.inl rfl))
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (.inl (.inr (.inl rfl)))
  have ne : j ≠ xreg dst := by rintro rfl;exact hj (.inl yes)
  unfold regStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ne,read_put_other _ _ _ _ nx]
  exact h j hj

theorem Steady.skip {pos : Nat} {b : Address} (h : Steady s t) : Steady s (skipStep b pos t) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (.inl (.inl rfl))
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (.inl (.inr (.inl rfl)))
  unfold skipStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ nx]
  exact h j hj

theorem Steady.jump {pos : Nat} {d b : Address} (h : Steady s t) : Steady s (jumpStep b pos t d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (.inl (.inl rfl))
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (.inl (.inr (.inl rfl)))
  unfold jumpStep stage
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ nx,read_put_other _ _ _ _ nx]
  exact h j hj

theorem Steady.store {pos n : Nat} {ptr b : Address} {d : BitVec (8*n)}
    (h : Steady s t) : Steady s (storeStep b pos t ptr n d) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl;exact hj (.inl (.inl rfl))
  have nx : j ≠ .nextPC := by rintro rfl;exact hj (.inl (.inr (.inl rfl)))
  unfold storeStep stage
  rw [read_put_other _ _ _ _ pc,patch_regs,read_put_other _ _ _ _ nx]
  exact h j hj

theorem skipMem (a : Invocation) (s : RAMMachine) (base : Address) (off : Nat) :
    bytes a (skipStep base off s) = bytes a s := rfl

theorem jumpMem (a : Invocation) (s : RAMMachine) (base : Address) (off : Nat) (d : Address) :
    bytes a (jumpStep base off s d) = bytes a s := rfl

theorem readByte (a : Invocation) (s : RAMMachine) (v : Address) :
    mappedBytes (mapping a s) v 1 = (bytes a s v.toNat).toBitVec := by
  simp only [bytes,mappedBytesView,if_pos v.isLt,BitVec.ofNat_toNat]
  rfl

theorem byteStore (e : Loaded l a) (s : RAMMachine) (off : Nat)
    {dst : Address} (ok : a.b.arena.Contains dst) (x : UInt8) :
    ByteWrite (bytes a s) (bytes a (storeStep l.actualEntry off s (a.physical dst) 1 x.toBitVec))
      dst x := by
  have eq : bytes a (storeStep l.actualEntry off s (a.physical dst) 1 x.toBitVec) =
      bytes a (patch s (a.physical dst) 1 x.toBitVec) := bytes_mem_congr (by rfl)
  rw [eq]
  exact byteWrite e _ ok _

variable {x y n : Address}
structure Three (s : RAMMachine) (x y n : Address) : Prop where
  dst : HasWord s 10 x
  src : HasWord s 11 y
  left : HasWord s 12 n

theorem Three.skip {pos : Nat} {b : Address} (h : Three s x y n) :
    Three (skipStep b pos s) x y n :=
  ⟨h.dst.skip,h.src.skip,h.left.skip⟩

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
    Steady s u := fun _ hj => (d _ hj).trans (h _ hj)

theorem byteBack (x : Address) : x + sign_extend (m := 64) (-1 : BitVec 12) = x - 1 := by
  rw [BitVec.sub_eq_add_neg];rfl

end Quic.TPWrite.RISCV64
