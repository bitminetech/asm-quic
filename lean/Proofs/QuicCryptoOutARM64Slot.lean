import Proofs.QuicCryptoOutARM64Gate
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
set_option maxHeartbeats 400000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def slotLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 76, 4, [(.read, p.state + BitVec.ofNat 64 slot,8)]⟩,
   ⟨p.entry + 80, 4, []⟩]


theorem slotGate (e : Loaded load a) (c : Active a s 76) :
    ∃ z, Runs a (slotLog a.b a.x.request.slot) s z ∧
      Active a z (if a.x.payload ≠ 0 then 132 else 84) := by
  have w := (e.input.control e.geometry (c.view.inputs e.geometry e.input).1).2.1
  have small : a.x.payload < 2^64 := Quic.StreamDropRx.readLE_bound _ _ 8
  have bool : decide (BitVec.ofNat 64 a.x.payload ≠ 0#64) = decide (a.x.payload ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    try rfl
  have p := c.here
  have val : s.mem.read64 (a.b.state + BitVec.ofNat 64 a.x.request.slot) = BitVec.ofNat 64 a.x.payload :=
    (read_word _ _ w.fit).trans w.value
  let u20 := opf94002a9 s
  have r19 := site19 e p (by rw [c.slot];exact p.frame.read e _ _ w.scope)
  have p20 : At a u20 80 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r19
  simp only [observe,c.slot] at run
  have r := site20 e p20
  have cond : ((reg u20 9 == 0#64) != true) = decide (a.x.payload ≠ 0) := by
    have h : reg u20 9 = s.mem.read64 (reg s 21) := rfl
    rw [h,c.slot,val,← bool]
    apply Bool.eq_iff_iff.mpr
    simp
  let dest := a.b.entry + BitVec.ofNat 64 (if a.x.payload ≠ 0 then 132 else 84)
  let z := {u20 with pc := dest}
  have jump : opb50001a9 u20 = z := by
    unfold opb50001a9 z dest
    rw [cond,p20.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  have finish (pc : Nat) : Active a {u20 with pc := a.b.entry + BitVec.ofNat 64 pc} pc :=
    ⟨⟨⟨rfl,p20.live,p20.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,
      c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.msg,c.slot,c.tls,c.count⟩
  exact ⟨z,run.append r,finish _⟩

end Quic.CryptoOut.ARM64
