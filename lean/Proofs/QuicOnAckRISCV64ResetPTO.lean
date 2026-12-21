import Proofs.QuicOnAckRISCV64TestPeer
import Proofs.QuicOnAckRISCV64Compare

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {origin : RAMMachine}
open Quic.StreamFree.Registered (wordAt written)
variable {n : Nat} {slots : List (Nat × Address)} {t : RAMMachine}

variable {q : Request} {u : Bytes} {k : SpaceID} {z : Evidence}

def resetPTOLog (b : Buffers) : List Event :=
  [⟨address b.entry 702,fetchWidth (address b.entry 702) 702,[]⟩,
   ⟨address b.entry 706,fetchWidth (address b.entry 706) 706,[(.write,b.connection+2296,8)]⟩]

theorem resetPTOScope (e : Loaded l a) : Scoped .linuxRV a.b (resetPTOLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 702)
    (by change 702 + _ ≤ 752;have := (fw 702).2;omega) (fw 702).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 706)
    (by change 706 + _ ≤ 752;have := (fw 706).2;omega) (fw 706).1 (singleAccess
      (x := (.write,a.b.connection+2296,8)) (.inl (g.connHit (d := 2296) (by decide) (by decide))))) ?_
  exact .empty


theorem resetPTO (e : Loaded l a) (h : Late a q u s 702 l origin) :
    ∃ t, Path engine .linuxRV a.b (resetPTOLog a.b) s t ∧
      Late a q (written u (a.b.connection+2296) 0) t 710 l origin := by
  have g := e.geometry
  have act := h.active
  have hit := g.connHit (d := 2296) (n := 8) (by decide) (by decide)
  let u0 := s
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_addi e (off := 702) p0 (src := 9) (dst := 31) (by decide +kernel)
    (inst702 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ act.connection 2047 rfl
  let u1 := regStep l.actualEntry 702 u0 31 (a.b.connection+2047)
  change At (origin := origin) (a := a) l u1 706 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 702,
    fetchWidth (address l.actualEntry 702) 702,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 31 (a.b.connection+2047) := word_set (validReg _ (by decide)) _
  have ok : canWrite a.b (a.b.connection+2296) 8 ∧ (a.b.connection+2296).toNat+8 ≤ 2^64 :=
    ⟨⟨by decide,g.connAligned (d := 2296) (by decide) (by decide),.inl hit⟩,subvalid g.state hit⟩
  let t := storeStep l.actualEntry 706 u1 (a.physical (a.b.connection+2296)) 8 0
  obtain ⟨mv,pc⟩ := one_store8 e p1 (base := 31) (src := 0) (by decide +kernel)
    (inst706 u1 (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (.inl rfl)
    _ 0 (a.b.connection+2296) h1 rfl 249 rfl (by rw [BitVec.add_assoc];rfl) ok.1 ok.1.2.1
  have ptr : reg u1 .x31 = a.b.connection+2047 := by
    change u1.regs.get? .x31 = some (a.b.connection+2047) at h1
    simp [reg,h1]
  have r1 := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 706,
    fetchWidth (address l.actualEntry 706) 706,[(.write,reg u1 .x31+249,8)]⟩] u1 t at r1
  rw [← e.located.entry,ptr,BitVec.add_assoc] at r1
  have mem := slot_store (off := 706) (w := 0) (s := u1) e ok
  refine ⟨t,r0.append r1,⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.bank.update g hit mem⟩
  all_goals apply HasWord.storeKeep
  all_goals iterate 1 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection

end Quic.OnAck.RISCV64
