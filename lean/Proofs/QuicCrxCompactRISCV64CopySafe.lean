import Proofs.QuicCrxCompactRISCV64Publish

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

theorem Changes.movedBytes (ctx : Changes l s last) :
    moved (machine.byte s) (key l s) = bodyLength l s := by
  change (if Quic.Reference.CrxCompact.status (inputState l s) = 0 ∧ (inputState l s).taken ≠ 0
    then bodyLength l s else 0) = _
  exact if_pos ctx.update

theorem headerWriteSafe (entry : Entered machine l s) (ctx : Changes l s last)
    (i : Nat) (site : i ∈ offsets) (off : Nat) (bound : off + 8 ≤ 24) :
    Safe .linuxRV machine.image (machine.byte s) (key l s)
      (writeAt l.actualEntry i (offset (key l s).space (baseOffset+off)) 8) := by
  refine ⟨rfl,fetchFits entry i site,?_⟩
  intro e mem
  simp only [writeAt,List.mem_singleton] at mem
  subst e
  have inside := offsetFits (header (key l s)) (headerValid entry.2.1) off 8 bound (by decide) .write
  change FitsLive _ ⟨.write,offset (offset (key l s).space baseOffset) off,8⟩ at inside
  rw [offsetAdd] at inside
  exact ⟨ctx.update.1,ctx.update.2,.inl inside⟩

theorem sourceRead (entry : Entered machine l s) (ctx : Changes l s last)
    (i : Nat) (before : i < bodyLength l s) :
    Safe .linuxRV machine.image (machine.byte s) (key l s)
      (readAt l.actualEntry 152 (offset (key l s).block (i+(inputState l s).taken)) 1) := by
  refine ⟨rfl,fetchFits entry 152 (by decide +kernel),?_⟩
  intro e mem
  simp only [readAt,List.mem_singleton] at mem
  subst e
  let region := source (machine.byte s) (key l s)
  have sz : region.size = bodyLength l s := ctx.movedBytes
  have valid : region.Valid := by
    have room := ctx.room
    have block := entry.2.1.blockValid
    change (key l s).block.toNat + 4080 ≤ 2^64 at block
    unfold Region.Valid
    rw [sz]
    change (offset (key l s).block (inputState l s).taken).toNat + bodyLength l s ≤ 2^64
    rw [offsetNat _ _ (by omega)]
    omega
  have fits := offsetFits region valid i 1 (by rw [sz];omega) (by decide) .read
  change FitsLive _ ⟨.read,offset (offset (key l s).block (inputState l s).taken) i,1⟩ at fits
  rw [offsetAdd, Nat.add_comm (inputState l s).taken i] at fits
  exact .inr (.inr (.inl fits))

theorem destinationWrite (entry : Entered machine l s) (ctx : Changes l s last)
    (i : Nat) (before : i < bodyLength l s) :
    Safe .linuxRV machine.image (machine.byte s) (key l s)
      (writeAt l.actualEntry 156 (offset (key l s).block i) 1) := by
  refine ⟨rfl,fetchFits entry 156 (by decide +kernel),?_⟩
  intro e mem
  simp only [writeAt,List.mem_singleton] at mem
  subst e
  let region := destination (machine.byte s) (key l s)
  have sz : region.size = bodyLength l s := ctx.movedBytes
  have valid : region.Valid := by
    have room := ctx.room
    have block := entry.2.1.blockValid
    change (key l s).block.toNat + 4080 ≤ 2^64 at block
    unfold Region.Valid
    rw [sz]
    change (key l s).block.toNat + bodyLength l s ≤ 2^64
    omega
  have fits := offsetFits region valid i 1 (by rw [sz];omega) (by decide) .write
  exact ⟨ctx.update.1,ctx.update.2,.inr (.inr fits)⟩

theorem copySafe (entry : Entered machine l s) (ctx : Changes l s last) (i n : Nat)
    (limit : i+n ≤ bodyLength l s) :
    ∀ o ∈ copyTrace l.actualEntry (key l s).block (inputState l s).taken i n,
      Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  induction n generalizing i with
  | zero =>
    intro o mem
    simp [copyTrace] at mem
    subst o
    exact idleSafe entry 148 (by decide +kernel)
  | succ n ih =>
    intro o mem
    rw [copyTrace] at mem
    rcases List.mem_append.mp mem with one | rest
    · simp [byteTrace] at one
      rcases one with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact idleSafe entry 148 (by decide +kernel)
      · exact sourceRead entry ctx i (by omega)
      · exact destinationWrite entry ctx i (by omega)
      · exact idleSafe entry 160 (by decide +kernel)
      · exact idleSafe entry 164 (by decide +kernel)
      · exact idleSafe entry 168 (by decide +kernel)
      · exact idleSafe entry 172 (by decide +kernel)
    · exact ih (i+1) (by omega) o rest

theorem transferSafe (entry : Entered machine l s) (ctx : Changes l s last) :
    ∀ o ∈ transferTrace l s, Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  intro o mem
  rcases List.mem_append.mp mem with head | body
  · simp [publishTrace] at head
    rcases head with rfl | rfl | rfl | rfl | rfl
    · exact idleSafe entry 128 (by decide +kernel)
    · exact headerWriteSafe entry ctx 132 (by decide +kernel) 0 (by decide)
    · exact headerWriteSafe entry ctx 136 (by decide +kernel) 8 (by decide)
    · exact idleSafe entry 140 (by decide +kernel)
    · exact idleSafe entry 144 (by decide +kernel)
  · exact copySafe entry ctx 0 _ (by omega) _ body

end Quic.CrxCompact.RISCV64
