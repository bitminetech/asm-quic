import Proofs.QuicFrameAckRISCV64RowCheck
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64PairSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

def rowLocateLog (b : Buffers) : List Event :=
  [⟨address b.entry 378,fetchWidth (address b.entry 378) 378,[]⟩,
   ⟨address b.entry 382,fetchWidth (address b.entry 382) 382,[]⟩]

theorem rowLocateScope (e : Loaded l a) : Scoped .linuxRV a.b (rowLocateLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 378)
    (by change 378 + _ ≤ 536;have := (fw 378).2;omega) (fw 378).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 382)
    (by change 382 + _ ≤ 536;have := (fw 382).2;omega) (fw 382).1 noAccess) ?_
  exact .empty

open Quic.OnAck.Registered (pairShift)

theorem one_slli {origin : RAMMachine} {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (origin := origin) (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SLLI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v <<< imm.toNat)) ∧
      At (origin := origin) (a := a) load (regStep load.actualEntry off s dst (v <<< imm.toNat)) (off + instructionWidth off) := by
  apply one_reg entry h site dec writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  have r1 := stage_reads load.actualEntry off src _ known has
  simp only [execute_SHIFTIOP,run_bind,r1,run_pure]
  have count : Sail.BitVec.extractLsb imm ((↑Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    BitVec.extractLsb'_eq_self
  rw [count]
  erw [show Sail.shift_bits_left v imm = v <<< imm.toNat from rfl]
  rw [xregWrite _ dst writes]
  rfl

theorem rowLocate (e : Loaded l a) {q : Input} {u0 : RAMMachine} {index : Nat}
    (act : Active l a q u0 378)
    (pos : HasWord u0 24 (BitVec.ofNat 64 index)) :
    ∃ t, Path engine .linuxRV a.b (rowLocateLog a.b) u0 t ∧
      Active l a q t 384 ∧ bytes a t = bytes a u0 ∧
      HasWord t 29 (workAt a.b (rowOffset index)) ∧
      (∀ v, HasWord u0 18 v → HasWord t 18 v) ∧
      (∀ v, HasWord u0 19 v → HasWord t 19 v) ∧
      (∀ v, HasWord u0 22 v → HasWord t 22 v) ∧
      (∀ v, HasWord u0 23 v → HasWord t 23 v) ∧
      (∀ v, HasWord u0 24 v → HasWord t 24 v) ∧
      (∀ v, HasWord u0 28 v → HasWord t 28 v) := by
  have p0 := act.atSite
  obtain ⟨mv0,p1⟩ := one_slli e (off := 378) p0 (src := 24) (dst := 29) (by decide +kernel)
    (inst378 u0 (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ pos 4 rfl
  let u1 := regStep l.actualEntry 378 u0 29 (BitVec.ofNat 64 index <<< 4)
  change At (a := a) l u1 382 at p1
  have r0 := mv0.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 378,
    fetchWidth (address l.actualEntry 378) 378,[]⟩] u0 u1 at r0
  rw [← e.located.entry] at r0
  have h1 : HasWord u1 29 (BitVec.ofNat 64 index <<< 4) := word_set (validReg _ (by decide)) _
  have ranges : HasWord u1 21 (a.b.work+128) := act.ranges.regKeep (by decide)
  obtain ⟨mv1,p2⟩ := one_add e p1 (lhs := 29) (rhs := 21) (dst := 29) (by decide +kernel)
    (inst382 u1 (e.controls _ p1.frame).2.1)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h1 ranges rfl
  rw [pairShift,BitVec.add_comm (BitVec.ofNat 64 (16 * index)) (a.b.work+128),rowAddress] at mv1 p2
  let u2 := regStep l.actualEntry 382 u1 29 (workAt a.b (rowOffset index))
  change At (a := a) l u2 384 at p2
  have r1 := mv1.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 382,
    fetchWidth (address l.actualEntry 382) 382,[]⟩] u1 u2 at r1
  rw [← e.located.entry] at r1
  have h2 : HasWord u2 29 (workAt a.b (rowOffset index)) := word_set (validReg _ (by decide)) _
  refine ⟨u2,r0.append r1,⟨p2,?_,?_,?_,?_,?_,?_⟩,rfl,h2,?_,?_,?_,?_,?_,?_⟩
  all_goals try intro v vh
  all_goals iterate 2 (apply HasWord.regKeep _ (by decide))
  · exact act.sp
  · exact act.arena
  · exact act.work
  · exact act.space
  · exact act.connection
  · exact act.ranges
  all_goals exact vh

end Quic.FrameAck.RISCV64
