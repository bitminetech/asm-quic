import Proofs.QuicCryptoOutRISCV64Gate
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def slotLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 68, 4, [(.read, p.state + BitVec.ofNat 64 slot,8)]⟩,
   ⟨p.entry + 72, 4, []⟩]


theorem slotGate (e : Loaded load a) (c : Active a s 68) :
    ∃ z, Runs a (slotLog a.b a.x.request.slot) s z ∧
      Active a z (if a.x.payload ≠ 0 then 112 else 76) := by
  have w := (e.input.control e.geometry (c.view.inputs e.geometry e.input).1).2.1
  have small : a.x.payload < 2^64 := Quic.StreamDropRx.readLE_bound _ _ 8
  have bool : decide (BitVec.ofNat 64 a.x.payload ≠ 0#64) = decide (a.x.payload ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,ne_eq,← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
    try rfl
  have p26 := c.here
  rw [e.caller] at p26
  have x26 : HasWord s 19 (a.b.state + BitVec.ofNat 64 a.x.request.slot) := c.slot
  have val26 : mappedBytes (mapping a s) (a.b.state + BitVec.ofNat 64 a.x.request.slot) 8 = (BitVec.ofNat 64 a.x.payload) :=
    (mappedWord (m := bytes a s) w.fit rfl).trans w.value
  obtain ⟨r26,p27⟩ := one_load8 e p26 (by decide) (src := 19) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x26 0 rfl
    (a.b.state + BitVec.ofNat 64 a.x.request.slot) (BitVec.add_zero _) ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val26] at r26 p27
  have see26 : reg s .x19 = a.b.state + BitVec.ofNat 64 a.x.request.slot := by
    have val : s.regs.get? .x19 = some (a.b.state + BitVec.ofNat 64 a.x.request.slot) := x26
    simp [reg,val]
  let u27 := regStep load.actualEntry 68 s 5 (BitVec.ofNat 64 a.x.payload)
  change At (a := a) load u27 72 at p27
  have left : HasWord u27 5 (BitVec.ofNat 64 a.x.payload) := word_set (n := 5) (validReg _ (by decide)) _
  have br := one_branch e p27 (by decide) (lhs := 5) (rhs := 0) (target := 112)
    .ne 40 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) left rfl rfl (pc_relative _ _ rfl) rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,bool,decide_eq_true_eq] at br
  have path := r26.append (br.1)
  simp only [observe,e.width,List.cons_append,List.nil_append,see26] at path
  refine ⟨if a.x.payload ≠ 0 then jumpStep load.actualEntry 72 u27 (address load.actualEntry 112) else skipStep load.actualEntry 72 u27,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · unfold slotLog
    rw [e.entry];exact path
  · rw [e.caller];exact br.2
  · split
    · exact ((c.sp).regKeep (by decide)).jump
    · exact ((c.sp).regKeep (by decide)).skip
  · split <;> exact c.bank
  · apply c.framed.mem br.2.frame
    split <;> rfl
  · split <;> exact c.view
  · split
    · exact ((c.state).regKeep (by decide)).jump
    · exact ((c.state).regKeep (by decide)).skip
  · split
    · exact ((c.msg).regKeep (by decide)).jump
    · exact ((c.msg).regKeep (by decide)).skip
  · split
    · exact ((c.slot).regKeep (by decide)).jump
    · exact ((c.slot).regKeep (by decide)).skip
  · split
    · exact ((c.tls).regKeep (by decide)).jump
    · exact ((c.tls).regKeep (by decide)).skip
  · split
    · exact ((c.count).regKeep (by decide)).jump
    · exact ((c.count).regKeep (by decide)).skip

end Quic.CryptoOut.RISCV64
