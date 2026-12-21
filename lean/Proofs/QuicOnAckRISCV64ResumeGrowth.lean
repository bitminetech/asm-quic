import Proofs.QuicOnAckRISCV64ThroughGrowth

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {n : Address}

def resumeGrowthLog (b : Buffers) : List Event :=
  [⟨address b.entry 636,fetchWidth (address b.entry 636) 636,[]⟩]

theorem resumeGrowthScope (e : Loaded l a) : Scoped .linuxRV a.b (resumeGrowthLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 636)
    (by change 636 + _ ≤ 752;have := (fw 636).2;omega) (fw 636).1 noAccess) ?_
  exact .empty


theorem resumeGrowth {origin : RAMMachine} (e : Loaded l a) (h : Indexed (origin := origin) l a q k m u z n s 636) :
    ∃ t, Path engine .linuxRV a.b (resumeGrowthLog a.b) s t ∧ Indexed (origin := origin) l a q k m u z n t 544 := by
  have act := h.sweep.active
  have p0 := act.atSite
  obtain ⟨mv,pc⟩ := one_jal e p0 (dest := 544) (by decide +kernel)
    (inst636 s (e.controls _ p0.frame).2.1) (-92) rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 636 s (address l.actualEntry 544)
  have run := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 636,
    fetchWidth (address l.actualEntry 636) 636,[]⟩] s t at run
  rw [← e.located.entry] at run
  refine ⟨t,run,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_⟩
  all_goals apply jump_keeps _ (by decide) (by decide)
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.sweep.batch
  · exact h.sweep.selected
  · exact h.index

end Quic.OnAck.RISCV64
