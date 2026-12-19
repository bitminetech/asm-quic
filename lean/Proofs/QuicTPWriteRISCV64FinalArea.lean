import Proofs.QuicTPWriteRISCV64Gate

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64
open Quic.StreamFree.Registered (subvalid)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.HeapAlloc.Registered (offset_in)

theorem Loaded.tempIn (e : Loaded l a) {m n : Nat} (fit : m+n ≤ 192) (pos : 0 < n) :
    inside (childStack .linuxRV a.b) (temp a.b m) n := by
  have valid := subvalid e.geometry.scratch e.geometry.stackLoan
  rw [temp,frameBase,← e.geometry.stackLayout.1]
  exact Quic.HeapAlloc.Registered.inside_offset valid (d := m) (w := n) fit pos

theorem Loaded.fieldSlot (e : Loaded l a) {m j d : Nat} (hm : m < 192)
    (hd : d+ j < 64) (al : d % 8 = 0) :
    (slot a m).toNat ≠ (a.physical (field .linuxRV a.b d + BitVec.ofNat 64 j)).toNat := by
  intro eq
  have w : canWrite a.b (temp a.b m) 1 :=
    ⟨.inl rfl,Nat.mod_one _,.inr (.inr (e.inFrame hm (by decide : 0 < 1)).1)⟩
  have alias : a.physical (temp a.b m) = a.physical (field .linuxRV a.b d + BitVec.ofNat 64 j) :=
    BitVec.eq_of_toNat_eq eq
  have id : temp a.b m = field .linuxRV a.b d + BitVec.ofNat 64 j := by
    simpa using e.writeInjective _ (field .linuxRV a.b d + BitVec.ofNat 64 j) _ w 0
      (by decide) (by simpa using alias)
  have valid := subvalid e.geometry.scratch e.geometry.stackLoan
  have inside := offset_in valid (e.tempIn (m := m) (n := 1) hm (by decide)) (by decide : 0 < 1)
  simp [id] at inside
  have fit : d+(j+1) ≤ 64 := by omega
  have block := subvalid e.geometry.scratch (e.geometry.workFit fit (by omega) al).1
  exact e.geometry.loanAway fit (by omega) al _ inside
    (offset_in block ⟨Nat.le_refl _,Nat.le_refl _⟩ (by omega : j < j+1))

theorem Loaded.headerSlot (e : Loaded l a) {m j : Nat} (hm : m < 192) (hj : j < 8) :
    (slot a m).toNat ≠ (a.physical (field .linuxRV a.b 32) + BitVec.ofNat 64 j).toNat := by
  rw [← e.writeLinear _ _ (e.localField (j := 32) (by decide) (by decide)).write j hj]
  exact e.fieldSlot hm (by omega) (by decide)

theorem field_payload (b : Buffers) :
    field .linuxRV b 32 + 8 = field .linuxRV b 40 := by
  rw [field,field,BitVec.add_assoc]
  rfl

variable {bs : List (BitVec 8)}

theorem Assembled.area (h : Assembled a s t bs) (e : Loaded l a) (k : Fin 6) :
    CopyArea a (finalData a k s bs).payload := by
  have := h.small
  have fit : 40+bs.length ≤ 64 := by omega
  refine ⟨h.small,(e.inFrame (j := 112) (by omega) h.pos).1,?_,?_,fun _ _ => rfl,material_repr _ _ _ _⟩
  · change inside _ (field .linuxRV a.b 32 + 8) bs.length
    rw [field_payload]
    exact (e.geometry.workFit fit h.pos (by decide)).1
  · change (Region.mk (field .linuxRV a.b 32 + 8) bs.length).Disjoint ⟨temp a.b 112,bs.length⟩
    rw [field_payload]
    intro p hp hq
    have inc := e.tempIn (m := 112) (by omega) h.pos
    apply e.geometry.loanAway fit h.pos (by decide) p _ hp
    simp only [inside,Region.Contains] at inc hq ⊢
    omega

theorem Assembled.splitOutput (h : Assembled a s t bs) (e : Loaded l a) (k : Fin 6) :
    let d := finalData a k s bs
    ∀ i < 8, ∀ j < d.payload.wire.length,
      (d.header + BitVec.ofNat 64 i).toNat ≠ (d.payload.physical j).toNat := by
  intro d i hi j hj bad
  have w := e.localField (j := 32) (by decide) (by decide)
  change j < bs.length at hj
  have := h.small
  change (a.physical (field .linuxRV a.b 32) + BitVec.ofNat 64 i).toNat =
    (a.physical (field .linuxRV a.b 32 + 8 + BitVec.ofNat 64 j)).toNat at bad
  rw [← e.writeLinear _ _ w.write _ hi,field_payload] at bad
  have eq := e.writeInjective _ _ _ w.write _ hi (BitVec.eq_of_toNat_eq bad)
  have v := subvalid e.geometry.scratch (e.geometry.workFit (i := 40) (n := 24)
    (by decide) (by decide) (by decide)).1
  have lo := offset_nat (w.valid e) (d := i) (w := 1) hi (by decide)
  have hi' := offset_nat v (d := j) (w := 1) (by change j+1 ≤ 24; omega) (by decide)
  dsimp only at lo hi'
  rw [eq,hi'] at lo
  have := (e.geometry.workFit (i := 32) (n := 8) (by decide) (by decide) (by decide)).2.1
  have := (e.geometry.workFit (i := 40) (n := 24) (by decide) (by decide) (by decide)).2.1
  omega

end Quic.TPWrite.RISCV64
