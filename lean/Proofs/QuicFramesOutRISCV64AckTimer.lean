import Proofs.QuicFramesOutRISCV64AckCount
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutWord

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

def ackTimerLog (b : Buffers) : List Event :=
  [⟨address b.entry 104,fetchWidth (address b.entry 104) 104,[(.read,b.sprec+48,8)]⟩,
   ⟨address b.entry 108,fetchWidth (address b.entry 108) 108,[(.read,b.arena+208,8)]⟩,
   ⟨address b.entry 112,fetchWidth (address b.entry 112) 112,[]⟩]

theorem ackTimerScope (e : Loaded l a) : Scoped .linuxRV a.b (ackTimerLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 104)
    (by change 104 + _ ≤ 1012;have := (fw 104).2;omega) (fw 104).1 (singleAccess
      (x := (.read,a.b.sprec+48,8)) (show reads .linuxRV a.b (a.b.sprec+48) 8 from .inl (g.spaceRead (i := 48) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 108)
    (by change 108 + _ ≤ 1012;have := (fw 108).2;omega) (fw 108).1 (singleAccess
      (x := (.read,a.b.arena+208,8)) (show reads .linuxRV a.b (a.b.arena+208) 8 from .inl g.clockRead))) ?_
  refine Scoped.cons (g.observed (d := 112)
    (by change 112 + _ ≤ 1012;have := (fw 112).2;omega) (fw 112).1 noAccess) ?_
  exact .empty

theorem ackTimer (e : Loaded l a) (start : Opened l a s 104) :
    ∃ t, Path engine .linuxRV a.b (ackTimerLog a.b) s t ∧
      Opened l a t (if a.b.ackAt.toNat ≤ a.b.now then 142 else 116) := by
  have g := e.geometry
  have h := start.1
  have data := start.ackData e
  have p0 := h.atSite
  have ok : canRead a.b (a.b.sprec+48) 8 :=
    ⟨by decide,g.spaceAligned (i := 48) (by decide) (by decide),.inl (g.spaceRead (i := 48) (by decide))⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 24) (dst := 6) (by decide +kernel)
    (inst104 s (e.controls _ p0.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.sprec 48 rfl (a.b.sprec+48) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have deadline : mappedBytes (mapping a s) (a.b.sprec+48) 8 = a.b.ackAt.toBitVec := data.deadline
  rw [deadline] at r0 p1
  let u := regStep l.actualEntry 104 s 6 a.b.ackAt.toBitVec
  change At (a := a) l u 108 at p1
  have hu : Active l a u 108 0 := h.regNext p1 (by decide)
  have due : HasWord u 6 a.b.ackAt.toBitVec := word_set (validReg _ (by decide)) _
  have can : canRead a.b (a.b.arena+208) 8 := ⟨by decide,g.clockAligned,.inl g.clockRead⟩
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 25) (dst := 7) (by decide +kernel)
    (inst108 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ hu.arena 208 rfl (a.b.arena+208) rfl can (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have now : mappedBytes (mapping a u) (a.b.arena+208) 8 = BitVec.ofNat 64 a.b.now := data.now
  rw [now] at r1 p2
  let v := regStep l.actualEntry 108 u 7 (BitVec.ofNat 64 a.b.now)
  change At (a := a) l v 112 at p2
  have hv : Active l a v 112 0 := hu.regNext p2 (by decide)
  have clock : HasWord v 7 (BitVec.ofNat 64 a.b.now) := word_set (validReg _ (by decide)) _
  have branch := one_bgeu e p2 (lhs := 7) (rhs := 6) (target := 142) (by decide +kernel)
    (inst112 v (e.controls _ p2.frame).2.2) 30 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) clock (due.regKeep (by decide)) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have base : reg s .x24 = a.b.sprec := by
    have eq : s.regs.get? .x24 = some a.b.sprec := h.sprec
    simp [reg,eq]
  have arena : reg u .x25 = a.b.arena := by
    have eq : u.regs.get? .x25 = some a.b.arena := hu.arena
    simp [reg,eq]
  have run := r0.path.append r1.path
  change Path engine .linuxRV a.b
    [⟨address l.actualEntry 104,fetchWidth (address l.actualEntry 104) 104,[(.read,reg s .x24+48,8)]⟩,
     ⟨address l.actualEntry 108,fetchWidth (address l.actualEntry 108) 108,[(.read,reg u .x25+208,8)]⟩] s v at run
  rw [base,arena] at run
  have eq : a.b.ackAt.toBitVec.toNat ≤ (BitVec.ofNat 64 a.b.now).toNat ↔ a.b.ackAt.toNat ≤ a.b.now := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt g.now];rfl
  rw [ackTimerLog,e.located.entry]
  simp only [decide_eq_true_eq,eq] at branch
  by_cases late : a.b.ackAt.toNat ≤ a.b.now
  · rw [if_pos late]
    simp only [if_pos late] at branch
    exact ⟨_,run.append branch.1.path,start.next rfl (hv.jumpNext branch.2)⟩
  · rw [if_neg late]
    simp only [if_neg late] at branch
    exact ⟨_,run.append branch.1.path,start.next rfl (hv.skipNext branch.2)⟩

end Quic.FramesOut.RISCV64
