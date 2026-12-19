import Proofs.QuicCryptoOutARM64Compare
import Proofs.QuicCryptoOutWords

namespace Quic.CryptoOut.ARM64

open Arm64
open Quic.Baseline Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

abbrev Active {os : OS} := @Ready os

def gateLog (p : Buffers) : List Event :=
  [⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 52, 4, []⟩]

theorem gate (e : Loaded load a) (c : Ready a s 48) :
    ∃ z, Runs a (gateLog a.b) s z ∧ Active a z (if 4080 < a.x.request.count then 244 else 56) := by
  have p := c.here
  let u13 := opf13fc2ff s
  have r12 := site12 e p
  have p13 : At a u13 52 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r12
  have r := site13 e p13
  have cond : ConditionHolds .HI u13.pstate = decide (4080 < a.x.request.count) := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 23) (~~~(4080)) true).2 = _
    rw [unsignedHi,c.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (count_lt e)]
    rfl
  let dest := a.b.entry + BitVec.ofNat 64 (if 4080 < a.x.request.count then 244 else 56)
  let z := {u13 with pc := dest}
  have jump : op54000608 u13 = z := by
    unfold op54000608 z dest
    rw [cond,p13.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  exact ⟨z,run.append r,⟨⟨rfl,p13.live,p13.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,
      c.reserved,c.x25,c.x26,c.x27,c.x28⟩,
    c.view,c.state,c.msg,c.slot,c.tls,c.count⟩

end Quic.CryptoOut.ARM64
