import Proofs.QuicOnAckRISCV64Sweep
import Proofs.QuicOnAckRISCV64ThroughRecord
import Proofs.QuicOnAckRISCV64LookupSites
import Proofs.QuicOnAckRISCV64SearchSites
import Proofs.QuicOnAckRISCV64DetectionSites
import Proofs.QuicOnAckRISCV64GrowthSites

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

variable {origin : RAMMachine}
variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def scanSlots (a : Invocation) (q : Request) (k : SpaceID) (m : Bytes) (z : Evidence) (_n : Address) :=
  localSlots a q k m z

structure Indexed (l : Load .linuxRV) (a : Invocation) (q : Request) (k : SpaceID) (m u : Bytes)
    (z : Evidence) (n : Address) (s : RAMMachine) (i : Nat) (origin : RAMMachine := a.initial) : Prop where
  sweep : Sweep (origin := origin) l a q k m u z s i
  index : HasWord s 22 n

variable {i : Nat}

theorem Indexed.bank (h : Indexed (origin := origin) l a q k m u z n s i) (e : Loaded l a) :
    Installed .linuxRV a.b u (bytes a s) (scanSlots a q k m z n) := by
  exact h.sweep.bank

def retireInitLog (b : Buffers) : List Event :=
  [⟨address b.entry 272,fetchWidth (address b.entry 272) 272,[]⟩]

theorem retireInitScope (e : Loaded l a) : Scoped .linuxRV a.b (retireInitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 272)
    (by change 272 + _ ≤ 752;have := (fw 272).2;omega) (fw 272).1 noAccess) ?_
  exact .empty

theorem retireInit (e : Loaded l a) (h : Sweep (origin := origin) l a q k m u z s 272) :
    ∃ t, Path engine .linuxRV a.b (retireInitLog a.b) s t ∧
      Indexed (origin := origin) l a q k m u z 0 t 274 := by
  have act := h.active
  let u0 := s
  have p0 : At (origin := origin) (a := a) l u0 272 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 272) p0 (src := 0) (dst := 22) (by decide +kernel)
    (inst272 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep l.actualEntry 272 u0 22 (0)
  change At (origin := origin) (a := a) l u1 274 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 272,
    fetchWidth (address l.actualEntry 272) 272,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 22 (0) := word_set (validReg _ (by decide)) _
  refine ⟨u1,r0,⟨⟨p1,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,h1⟩
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.batch
  · exact h.selected

def growthInitLog (b : Buffers) : List Event :=
  [⟨address b.entry 542,fetchWidth (address b.entry 542) 542,[]⟩]

theorem growthInitScope (e : Loaded l a) : Scoped .linuxRV a.b (growthInitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 542)
    (by change 542 + _ ≤ 752;have := (fw 542).2;omega) (fw 542).1 noAccess) ?_
  exact .empty

theorem growthInit (e : Loaded l a) (h : Sweep (origin := origin) l a q k m u z s 542) :
    ∃ t, Path engine .linuxRV a.b (growthInitLog a.b) s t ∧
      Indexed (origin := origin) l a q k m u z 0 t 544 := by
  have act := h.active
  let u0 := s
  have p0 : At (origin := origin) (a := a) l u0 542 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 542) p0 (src := 0) (dst := 22) (by decide +kernel)
    (inst542 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u1 := regStep l.actualEntry 542 u0 22 (0)
  change At (origin := origin) (a := a) l u1 544 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 542,
    fetchWidth (address l.actualEntry 542) 542,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 22 (0) := word_set (validReg _ (by decide)) _
  refine ⟨u1,r0,⟨⟨p1,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,?_,?_⟩,h1⟩
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.batch
  · exact h.selected

end Quic.OnAck.RISCV64
