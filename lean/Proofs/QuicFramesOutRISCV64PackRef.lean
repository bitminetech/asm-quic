import Proofs.QuicFramesOutRISCV64CommitCursor
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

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

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : RAMMachine}

theorem one_slli {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off src dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    {op : instruction} (dec : (decodeAt off).run s = .ok op s)
    (known : ReadableReg src) (writes : WritesReg dst) (allow : duringCall (xreg dst)) (v : Address) (has : HasWord s src v)
    (imm : BitVec 6)
    (encoding : Quic.HeapFree.RISCV64.expand (expand op) = .SHIFTIOP (imm, r (BitVec.ofNat 5 src), r (BitVec.ofNat 5 dst), .SLLI)) :
    Runs a [observe (address load.actualEntry off) off s] s
        (regStep load.actualEntry off s dst (v <<< imm.toNat)) ∧
      At (a := a) load (regStep load.actualEntry off s dst (v <<< imm.toNat)) (off + instructionWidth off) := by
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

def packRefLog (b : Buffers) : List Event :=
  [⟨address b.entry 764,fetchWidth (address b.entry 764) 764,[]⟩,
   ⟨address b.entry 766,fetchWidth (address b.entry 766) 766,[]⟩,
   ⟨address b.entry 770,fetchWidth (address b.entry 770) 770,[]⟩]

theorem packRefScope (e : Loaded l a) : Scoped .linuxRV a.b (packRefLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 764)
    (by change 764 + _ ≤ 1012;have := (fw 764).2;omega) (fw 764).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 766)
    (by change 766 + _ ≤ 1012;have := (fw 766).2;omega) (fw 766).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 770)
    (by change 770 + _ ≤ 1012;have := (fw 770).2;omega) (fw 770).1 noAccess) ?_
  exact .empty

theorem packRef (e : Loaded l a) (h : Active l a s 764 n)
    (left : HasWord s 5 q.sent.toBitVec) (right : HasWord s 28 (sendWord a.b q)) :
    ∃ t, Path engine .linuxRV a.b (packRefLog a.b) s t ∧
      Active l a t 774 n ∧ (bytes a t) = (bytes a s) ∧
      HasWord t 6 1 ∧ HasWord t 14 (refWord a.b q) := by
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 6) (by decide +kernel)
    (inst764 s (e.controls _ p0.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u := regStep l.actualEntry 764 s 6 1
  change At (a := a) l u 766 at p1
  have hu : Active l a u 766 n := h.regNext p1 (by decide)
  have one : HasWord u 6 1 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_slli e p1 (src := 28) (dst := 14) (by decide +kernel)
    (inst766 u (e.controls _ p1.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (right.regKeep (by decide)) 48 rfl
  let v := regStep l.actualEntry 766 u 14 (sendWord a.b q <<< 48)
  change At (a := a) l v 770 at p2
  have hv : Active l a v 770 n := hu.regNext p2 (by decide)
  have high : HasWord v 14 (sendWord a.b q <<< 48) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_or e p2 (lhs := 14) (rhs := 5) (dst := 14) (by decide +kernel)
    (inst770 v (e.controls _ p2.frame).2.2) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ high
    ((left.regKeep (by decide)).regKeep (by decide)) rfl
  rw [packRefLog,e.located.entry]
  exact ⟨_,r0.path.append (r1.path.append r2.path),hv.regNext p3 (by decide),rfl,
    (one.regKeep (by decide)).regKeep (by decide),word_set (validReg _ (by decide)) _⟩

end Quic.FramesOut.RISCV64
