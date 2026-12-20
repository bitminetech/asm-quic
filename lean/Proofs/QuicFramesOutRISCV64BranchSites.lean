import Proofs.QuicFramesOutRISCV64Boundary

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem inst60 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 60).run s = .ok (.LOAD (8,rr 9,rr 5,false,8)) s := by
  change (encdec_backwards 0x0084b283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst64 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (decodeAt 64).run s = .ok (.C_LI (3,rr 6)) s := by
  change (encdec_compressed_backwards 0x430d).run s = _
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst66 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 66).run s = .ok (.BTYPE (140,rr 6,rr 5,.BEQ)) s := by
  change (encdec_backwards 0x08628663).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst70 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 70).run s = .ok (.LOAD (72,rr 24,rr 5,false,8)) s := by
  change (encdec_backwards 0x048c3283).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

theorem inst74 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 74).run s = .ok (.BTYPE (400,rr 0,rr 5,.BEQ)) s := by
  change (encdec_backwards 0x18028863).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

open Quic.Put24.Contract (Load)
open Quic.RISCV64.WordRAM

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine} {i j n : Nat}

variable {base v dest : Address} {d off : Nat}

theorem Active.skipNext (h : Active l a s i n)
    (next : At (a := a) l (skipStep base off s) j) :
    Active l a (skipStep base off s) j n := by
  refine ⟨next,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact skip_keeps h.sp (by decide) (by decide)
  · exact skip_keeps h.arena (by decide) (by decide)
  · exact skip_keeps h.packet (by decide) (by decide)
  · exact skip_keeps h.connection (by decide) (by decide)
  · exact skip_keeps h.cursor (by decide) (by decide)
  · exact skip_keeps h.limit (by decide) (by decide)
  · exact skip_keeps h.report (by decide) (by decide)
  · exact skip_keeps h.sprec (by decide) (by decide)
  · exact skip_keeps h.space (by decide) (by decide)
  · exact skip_keeps h.start (by decide) (by decide)

theorem Active.jumpNext (h : Active l a s i n)
    (next : At (a := a) l (jumpStep base off s dest) j) :
    Active l a (jumpStep base off s dest) j n := by
  refine ⟨next,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact jump_keeps h.sp (by decide) (by decide)
  · exact jump_keeps h.arena (by decide) (by decide)
  · exact jump_keeps h.packet (by decide) (by decide)
  · exact jump_keeps h.connection (by decide) (by decide)
  · exact jump_keeps h.cursor (by decide) (by decide)
  · exact jump_keeps h.limit (by decide) (by decide)
  · exact jump_keeps h.report (by decide) (by decide)
  · exact jump_keeps h.sprec (by decide) (by decide)
  · exact jump_keeps h.space (by decide) (by decide)
  · exact jump_keeps h.start (by decide) (by decide)

theorem Active.regNext (h : Active l a s i n)
    (next : At (a := a) l (regStep base off s d v) j)
    (safe : d ∈ [5,6,7,10,11,12,13,14,15,16,17,28,29,30,31]) :
    Active l a (regStep base off s d v) j n := by
  refine ⟨next,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact h.sp.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.arena.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.packet.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.connection.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.cursor.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.limit.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.report.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.sprec.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.space.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
  · exact h.start.regKeep (by simp at safe;rcases safe with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)

end Quic.FramesOut.RISCV64
