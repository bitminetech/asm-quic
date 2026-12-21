import Proofs.QuicOnAckRISCV64TimerPublic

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

variable {u : Bytes} {z : Evidence} {v n : Address} {row : Receipt} {rs : List Range}

def prepareTimerLog (b : Buffers) : List Event :=
  [⟨address b.entry 710,fetchWidth (address b.entry 710) 710,[]⟩,
   ⟨address b.entry 712,fetchWidth (address b.entry 712) 712,[]⟩]

theorem prepareTimerScope (e : Loaded l a) : Scoped .linuxRV a.b (prepareTimerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 710)
    (by change 710 + _ ≤ 752;have := (fw 710).2;omega) (fw 710).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 712)
    (by change 712 + _ ≤ 752;have := (fw 712).2;omega) (fw 712).1 noAccess) ?_
  exact .empty


theorem prepareTimer {origin : RAMMachine} (e : Loaded l a)
    (h : Late a q m s 710 l origin) :
    ∃ t, Path engine .linuxRV a.b (prepareTimerLog a.b) s t ∧
      Late a q m t 716 l origin ∧ HasWord t 10 a.b.connection ∧ HasWord t 11 a.b.clock := by
  have act := h.active
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 9) (dst := 10) (by decide +kernel)
    (inst710 u0 (e.controls _ p0.frame).2.1)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl act.connection rfl
  rw [show (0 : Address)+a.b.connection = a.b.connection by simp] at mv0 p1
  let u1 := regStep l.actualEntry 710 u0 10 (a.b.connection)
  change At (origin := origin) (a := a) l u1 712 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 710,
    fetchWidth (address l.actualEntry 710) 710,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 10 (a.b.connection) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,p2⟩ := one_addi e (off := 712) p1 (src := 25) (dst := 11) (by decide +kernel)
    (inst712 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (act.arena.regKeep (by decide)) 208 rfl
  let u2 := regStep l.actualEntry 712 u1 11 (a.b.clock)
  change At (origin := origin) (a := a) l u2 716 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 712,
    fetchWidth (address l.actualEntry 712) 712,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 11 (a.b.clock) := word_set (validReg _ (by decide)) _
  refine ⟨u2,.append r0 r1,⟨⟨p2,?_,?_,?_,?_,?_,?_,?_⟩,h.bank⟩,h1.regKeep (by decide),h2⟩
  all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection

end Quic.OnAck.RISCV64
