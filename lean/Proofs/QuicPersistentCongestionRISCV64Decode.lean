import Expected.QuicPersistentCongestionRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.PersistentCongestion.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Sail.ConcurrencyInterfaceV1.PreSail

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000
set_option linter.unusedSimpArgs false

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem image_decodes : DecodeExpected := by
  intro s compressed wide row member
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst row
    change (encdec_compressed_backwards 0x6305).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x8e830313).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x932a).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x00033283).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x03e2d313).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x06031763).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x028a).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x3e800313).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x0062f363).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x829a).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x6305).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x8e030313).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x932a).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x00033303).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x006283b3).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x0453e763).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x6305).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x83030313).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x932a).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x00033303).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x006382b3).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x0272ed63).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x005283b3).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x0253e963).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x00538333).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x02736563).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x0005b283).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x02537163).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x6305).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x8b830313).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x932a).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x01833283).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x6385).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x96038393).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x00733023).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x00033823).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_backwards 0x02533023).run s = _
    unfold encdec_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, wide, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x4501).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl
  · subst row
    change (encdec_compressed_backwards 0x8082).run s = _
    unfold encdec_compressed_backwards
    simp (config := {decide := true}) only
      [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
    rfl

end Quic.PersistentCongestion.RISCV64
