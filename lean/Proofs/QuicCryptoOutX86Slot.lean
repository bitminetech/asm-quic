import Proofs.QuicCryptoOutX86Gate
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
set_option maxHeartbeats 400000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def slotLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 70, 5, [(.read, p.state + BitVec.ofNat 64 slot,8)]⟩,
   ⟨p.entry + 75, 2, []⟩]


theorem slotGate (e : Loaded load a) (c : Active a s 70) :
    ∃ z, Runs a (slotLog a.b a.x.request.slot) s z ∧
      Active a z (if a.x.payload ≠ 0 then 138 else 77) := by
  have w := (e.input.control e.geometry (c.view.inputs e.geometry e.input).1).2.1
  have small : a.x.payload < 2^64 := Quic.StreamDropRx.readLE_bound _ _ 8
  have bool : decide (BitVec.ofNat 64 a.x.payload ≠ 0#64) = decide (a.x.payload ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    try rfl
  have p := c.here
  have val : s.mem.readSize .q (a.b.state + BitVec.ofNat 64 a.x.request.slot) = BitVec.ofNat 64 a.x.payload :=
    (read_word _ _ w.fit).trans w.value
  let u20 := op49833c2400 s
  have r19 := site19 e p
  have p20 : At a u20 75 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r19
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,c.slot,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  have r := site20 e p20
  have cond : Cc.ne.eval u20.flags = decide (a.x.payload ≠ 0) := by
    change Cc.ne.eval (Flags.sub .q (s.mem.readSize .q s.regs.r12) (Value.trunc .q 0) s.flags) = _
    rw [Value.trunc_q,different,c.slot,val]
    exact bool
  let dest := a.b.entry + BitVec.ofNat 64 (if a.x.payload ≠ 0 then 138 else 77)
  let z := {u20 with rip := dest}
  have jump : op753d u20 = z := by
    unfold op753d z dest
    rw [cond,p20.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 75#64 + 2 + 61 = a.b.entry + BitVec.ofNat 64 138 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 138 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p20.pc] at r
  have finish (pc : Nat) : Active a {u20 with rip := a.b.entry + BitVec.ofNat 64 pc} pc :=
    ⟨⟨⟨⟨rfl,p20.live,p20.frame⟩,c.sp,c.bank,c.ambient,c.r14,c.r15⟩,c.view,c.state,c.msg,c.slot,c.tls,c.count⟩,c.savedCount⟩
  exact ⟨z,run.append r,finish _⟩

end Quic.CryptoOut.X86_64
