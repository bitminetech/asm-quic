import Proofs.QuicCryptoOutX86StartCopy
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.X86_64

open X86
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 700000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem equalWords (a b : Address) (f : Flags) :
    Cc.e.eval (Flags.sub .q a b f) = decide (a = b) := by
  have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
  apply Bool.eq_iff_iff.mpr
  simp [Flags.sub,Flags.subResult,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,Cc.eval,mask]
  bv_omega

def copyTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 203, 3, []⟩,
   ⟨p.entry + 206, 2, []⟩]

theorem copyTestScope (e : Loaded load a) :
    Scoped os.profile a.b (copyTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 256 := size os a.b
  refine Scoped.cons (g.observed (d := 203) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 206) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem copyTest (e : Loaded load a) {i : Nat} (c : Loop a s 203 i)
    (le : i ≤ a.x.request.count) :
    ∃ z, Runs a (copyTestLog a.b) s z ∧ Loop a z (if i = a.x.request.count then 224 else 208) i := by
  have p := c.base.here
  have limit := count_lt e
  have eq : decide (BitVec.ofNat 64 i = BitVec.ofNat 64 a.x.request.count) = decide (i = a.x.request.count) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le limit),Nat.mod_eq_of_lt limit]
  let u50 := op4839d0 s
  have r49 := site49 e p
  have p50 : At a u50 206 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r49
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have r := site50 e p50
  have cond : Cc.e.eval u50.flags = decide (i = a.x.request.count) := by
    change Cc.e.eval (Flags.sub .q s.regs.rax s.regs.rdx s.flags) = _
    rw [equalWords,c.index,c.count,eq]
  let dest := a.b.entry + BitVec.ofNat 64 (if i = a.x.request.count then 224 else 208)
  let z := {u50 with rip := dest}
  have jump : op7410 u50 = z := by
    unfold op7410 z dest
    rw [cond,p50.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have target : a.b.entry + 206#64 + 2 + 16 = a.b.entry + BitVec.ofNat 64 224 := by bv_omega
      rw [target,Cpu.setRipChecked,canonicalSite e 224 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p50.pc] at r
  exact ⟨z,run.append r,⟨⟨rfl,p50.live,p50.frame⟩,c.base.sp,c.base.bank,c.base.ambient,c.base.r14,c.base.r15⟩,c.good,c.data,
    c.slot,c.msg,c.count,c.dest,c.total,c.index⟩

end Quic.CryptoOut.X86_64
