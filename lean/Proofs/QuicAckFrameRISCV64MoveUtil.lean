import Proofs.QuicAckFrameRISCV64MoveSites

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {i off : Nat}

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

theorem endTest (e : Loaded l a) (p : At (a := a) l t (putBegin k + 54))
    (z : HasWord t 12 0) :
    ∃ u, Runs a (walkLog .linuxRV a.b k off i 0) t u ∧
      At (a := a) l u (putBegin k + 72) ∧ Steady t u ∧ bytes a u = bytes a t ∧
      ∀ d, HasWord t 10 d → HasWord u 10 d := by
  have cut := one_branch e p (lhs := 12) (rhs := 0) (moveSite54 k).1 .eq 18 0 0
    (.inr (validReg _ (by decide))) (.inl rfl) z rfl (moveEnc54 k) (moveTo54 k _) (moveEven54 k)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_true,if_true] at cut
  obtain ⟨r,q⟩ := cut
  rw [atMove54] at r
  have log := show walkLog .linuxRV a.b k off i 0 = [⟨address l.actualEntry (putBegin k + 54),fetchWidth (address l.actualEntry (putBegin k + 54)) (putBegin k + 54),[]⟩] by
    rw [walkLog,e.located.entry];rfl
  rw [log]
  exact ⟨_,r,q,(Steady.refl t).jump,jumpMem _ _ _ _ _,fun _ h => h.jump⟩

theorem finishMove (h : Moving l a k v off s t (Varint.encodeList v).length) (e : Loaded l a) :
    ∃ u, Runs a (walkLog .linuxRV a.b k off (Varint.encodeList v).length 0) t u ∧
      Copied l a k v off s u := by
  have z := h.limit
  rw [Nat.sub_self] at z
  obtain ⟨u,r,p,steady,mem,addr⟩ := endTest (off := off) (i := (Varint.encodeList v).length) e h.pc z
  refine ⟨u,r,p,?_,addr _ h.dst,steady.sp h.sp,fun j hj => (steady j hj).trans (h.kept j hj)⟩
  rw [mem]
  exact h.data

end Quic.AckFrame.RISCV64
