import Proofs.QuicPacketBuildRISCV64Record

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev rr : BitVec 5 → regidx := .Regidx

private theorem decodedReg (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem inst96 (s : RAMMachine) (enabled : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (decodeAt 96).run s = .ok (.BTYPE (252,rr 5,rr 18,.BEQ)) s := by
  change (encdec_backwards 0x0e590e63).run s = _
  have pause : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
    simp only [currentlyEnabled,hartSupports,run_pure]
  unfold encdec_backwards
  simp (config := {decide := true}) only [pause,↓run_bind, ↓run_pure, ↓run_map, decodedReg, enabled, ↓reduceIte]
  all_goals rfl

open Quic.Put24.Contract (Load)
open Quic.RISCV64.WordRAM

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine} {i j : Nat} {n : Address}

variable {base v dest : Address} {d off : Nat}

theorem Active.skipNext (h : Active l a s i n)
    (next : At (a := a) l (skipStep base off s) j) :
    Active l a (skipStep base off s) j n := by
  refine ⟨next,?_,?_,?_,?_,?_,?_,?_⟩
  · exact skip_keeps h.sp (by decide) (by decide)
  · exact skip_keeps h.arena (by decide) (by decide)
  · exact skip_keeps h.packet (by decide) (by decide)
  · exact skip_keeps h.connection (by decide) (by decide)
  · exact skip_keeps h.cursor (by decide) (by decide)
  · exact skip_keeps h.output (by decide) (by decide)
  · exact skip_keeps h.space (by decide) (by decide)

theorem Active.jumpNext (h : Active l a s i n)
    (next : At (a := a) l (jumpStep base off s dest) j) :
    Active l a (jumpStep base off s dest) j n := by
  refine ⟨next,?_,?_,?_,?_,?_,?_,?_⟩
  · exact jump_keeps h.sp (by decide) (by decide)
  · exact jump_keeps h.arena (by decide) (by decide)
  · exact jump_keeps h.packet (by decide) (by decide)
  · exact jump_keeps h.connection (by decide) (by decide)
  · exact jump_keeps h.cursor (by decide) (by decide)
  · exact jump_keeps h.output (by decide) (by decide)
  · exact jump_keeps h.space (by decide) (by decide)

end Quic.PacketBuild.RISCV64
