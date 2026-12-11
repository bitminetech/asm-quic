import Expected.QuicRingTidyRV
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.RingTidy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Sail.ConcurrencyInterfaceV1.PreSail

set_option linter.unusedSimpArgs false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

private theorem decode_register (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s =
      .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

private theorem pause_enabled (s : RAMMachine) :
    (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

theorem offsets_match : OffsetsExpected := by unfold OffsetsExpected; decide +kernel

private theorem decode0 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6110).run s = .ok (.C_LD (0, cr 2, cr 4)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode1 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6514).run s = .ok (.C_LD (1, cr 2, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6918).run s = .ok (.C_LD (2, cr 2, cr 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode3 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xcf11).run s = .ok (.C_BEQZ (14, cr 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine)
    (noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0x00769793).run s = .ok (.SHIFTIOP (7, r 13, r 15, .SLLI)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, encdec_bop_backwards, noLanding, ↓reduceIte]
  rfl

private theorem decode5 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x97ae).run s = .ok (.C_ADD (r 15, r 11)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode6 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x6b9c).run s = .ok (.C_LD (2, cr 7, cr 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode7 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x83e1).run s = .ok (.C_SRLI (24, cr 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8b85).run s = .ok (.C_ANDI (1, cr 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode9 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe799).run s = .ok (.C_BNEZ (7, cr 7)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode10 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x177d).run s = .ok (.C_ADDI (-1, r 14)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode11 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x0685).run s = .ok (.C_ADDI (1, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine)
    (noLanding : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards 0xfec696e3).run s = .ok (.BTYPE (-20, r 12, r 13, .BNE)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, encdec_bop_backwards, noLanding, ↓reduceIte]
  rfl

private theorem decode13 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4681).run s = .ok (.C_LI (0, r 13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode14 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xb7dd).run s = .ok (.C_J (-13)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode15 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe514).run s = .ok (.C_SD (1, cr 2, cr 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0xe918).run s = .ok (.C_SD (2, cr 2, cr 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode17 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x4501).run s = .ok (.C_LI (0, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

private theorem decode18 (s : RAMMachine)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards 0x8082).run s = .ok (.C_JR (r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only
    [↓run_bind, ↓run_pure, ↓run_map, decode_register, pause_enabled, compressed, ↓reduceIte]
  rfl

theorem decode_image : DecodeExpected := by
  intro s compressed noLanding i
  have index : i.val < 19 := i.isLt
  have values : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨
      i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨
      i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 := by omega
  rcases values with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · simpa only [h] using decode0 s compressed
  · simpa only [h] using decode1 s compressed
  · simpa only [h] using decode2 s compressed
  · simpa only [h] using decode3 s compressed
  · simpa only [h] using decode4 s noLanding
  · simpa only [h] using decode5 s compressed
  · simpa only [h] using decode6 s compressed
  · simpa only [h] using decode7 s compressed
  · simpa only [h] using decode8 s compressed
  · simpa only [h] using decode9 s compressed
  · simpa only [h] using decode10 s compressed
  · simpa only [h] using decode11 s compressed
  · simpa only [h] using decode12 s noLanding
  · simpa only [h] using decode13 s compressed
  · simpa only [h] using decode14 s compressed
  · simpa only [h] using decode15 s compressed
  · simpa only [h] using decode16 s compressed
  · simpa only [h] using decode17 s compressed
  · simpa only [h] using decode18 s compressed

private def fetchKind (i : Fin sites.length) : Prop :=
  (if isRVC sites[i.val].1.low then .F_RVC sites[i.val].1.low
    else .F_Base (siteHigh i ++ sites[i.val].1.low)) = sites[i.val].1.fetchResult

private theorem fetchKind0 : fetchKind ⟨0, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind1 : fetchKind ⟨1, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind2 : fetchKind ⟨2, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind3 : fetchKind ⟨3, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind4 : fetchKind ⟨4, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind5 : fetchKind ⟨5, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind6 : fetchKind ⟨6, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind7 : fetchKind ⟨7, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind8 : fetchKind ⟨8, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind9 : fetchKind ⟨9, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind10 : fetchKind ⟨10, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind11 : fetchKind ⟨11, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind12 : fetchKind ⟨12, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind13 : fetchKind ⟨13, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind14 : fetchKind ⟨14, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind15 : fetchKind ⟨15, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind16 : fetchKind ⟨16, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind17 : fetchKind ⟨17, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetchKind18 : fetchKind ⟨18, by decide⟩ := by
  simp (config := {decide := true}) [fetchKind, sites, SiteBytes.low, SiteBytes.high,
    SiteBytes.nextHalf, SiteBytes.fetchResult, siteHigh, isRVC]

private theorem fetch_kind (i : Fin sites.length) : fetchKind i := by
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨
      i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨
      i.val = 10 ∨ i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨
      i.val = 15 ∨ i.val = 16 ∨ i.val = 17 ∨ i.val = 18 := by
    have bound := i.isLt
    change i.val < 19 at bound
    omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have eq : i = ⟨0, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind0
  · have eq : i = ⟨1, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind1
  · have eq : i = ⟨2, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind2
  · have eq : i = ⟨3, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind3
  · have eq : i = ⟨4, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind4
  · have eq : i = ⟨5, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind5
  · have eq : i = ⟨6, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind6
  · have eq : i = ⟨7, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind7
  · have eq : i = ⟨8, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind8
  · have eq : i = ⟨9, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind9
  · have eq : i = ⟨10, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind10
  · have eq : i = ⟨11, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind11
  · have eq : i = ⟨12, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind12
  · have eq : i = ⟨13, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind13
  · have eq : i = ⟨14, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind14
  · have eq : i = ⟨15, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind15
  · have eq : i = ⟨16, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind16
  · have eq : i = ⟨17, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind17
  · have eq : i = ⟨18, by decide⟩ := Fin.ext h
    exact eq ▸ fetchKind18


theorem fetch_image : FetchExpected := by
  intro mapping s base i pc atPC aligned compressed grant
  have kind := fetch_kind i
  unfold fetchKind at kind
  rw [← kind]
  exact fetch_from_mapping _ _ _ atPC aligned compressed grant

end Quic.RingTidy.RISCV64
