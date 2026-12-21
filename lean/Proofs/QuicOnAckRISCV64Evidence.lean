import Proofs.QuicOnAckRISCV64Advance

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

def evidenceLog (b : Buffers) : List Event :=
  [⟨address b.entry 126,fetchWidth (address b.entry 126) 126,[]⟩,
   ⟨address b.entry 130,fetchWidth (address b.entry 130) 130,[]⟩]

theorem evidenceScope (e : Loaded l a) : Scoped .linuxRV a.b (evidenceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 126)
    (by change 126 + _ ≤ 752;have := (fw 126).2;omega) (fw 126).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 130)
    (by change 130 + _ ≤ 752;have := (fw 130).2;omega) (fw 130).1 noAccess) ?_
  exact .empty

theorem markEvidence (e : Loaded l a) (h : Comparing l a q k m s 126) :
    ∃ t, Path engine .linuxRV a.b (evidenceLog a.b) s t ∧
      Staged l a q k m m 8 t 136 := by
  have act := h.active
  let u0 := s
  have p0 : At (a := a) l u0 126 := act.atSite
  obtain ⟨mv0,p1⟩ := one_ori e (off := 126) p0 (src := 23) (dst := 23) (by decide +kernel)
    (inst126 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.batch 8 rfl
  let u1 := regStep l.actualEntry 126 u0 23 (8)
  change At (a := a) l u1 130 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 126,
    fetchWidth (address l.actualEntry 126) 126,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 23 (8) := word_set (validReg _ (by decide)) _
  obtain ⟨mv1,pc⟩ := one_jal e p1 (dest := 136) (by decide +kernel)
    (inst130 u1 (e.controls _ p1.frame).2.1) 6 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 130 u1 (address l.actualEntry 136)
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 130,
    fetchWidth (address l.actualEntry 130) 130,[]⟩] u1 t at r1
  rw [← e.located.entry] at r1
  refine ⟨t,r0.append r1,⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank,jump_keeps h1 (by decide) (by decide),?_,?_⟩
  all_goals apply jump_keeps _ (by decide) (by decide)
  all_goals apply HasWord.regKeep _ (by decide)
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.ptr
  · exact h.high

end Quic.OnAck.RISCV64
