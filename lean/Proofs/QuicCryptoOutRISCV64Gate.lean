import Proofs.QuicCryptoOutRISCV64Compare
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

abbrev Active := @Ready

def gateLog (p : Buffers) : List Event :=
  [⟨p.entry + 42, 2, []⟩,
   ⟨p.entry + 44, 4, []⟩,
   ⟨p.entry + 46, 4, []⟩]

theorem gate (e : Loaded load a) (c : Ready a s 42) :
    ∃ z, Runs a (gateLog a.b) s z ∧ Active a z (if 4080 < a.x.request.count then 194 else 50) := by
  have p18 := c.here
  rw [e.caller] at p18
  obtain ⟨r18,p19⟩ := lui18 e p18
  let u19 := regStep load.actualEntry 42 s 5 (4096)
  change At (a := a) load u19 44 at p19
  have lhs19 : HasWord u19 5 (4096) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r19,p20⟩ := one_addi e p19 (by decide) (src := 5) (dst := 5) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs19 4080 rfl
  let u20 := regStep load.actualEntry 44 u19 5 (4080)
  change At (a := a) load u20 46 at p20
  have left : HasWord u20 5 (4080) := word_set (n := 5) (validReg _ (by decide)) _
  have right : HasWord u20 21 (BitVec.ofNat 64 a.x.request.count) := ((c.count).regKeep (by decide)).regKeep (by decide)
  have br := one_bltu e p20 (by decide) (target := 194) (lhs := 5) (rhs := 21)
    148 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left right rfl (pc_relative _ _ rfl) rfl
  have cond : (4080 : Address).toNat < (BitVec.ofNat 64 a.x.request.count : Address).toNat ↔ 4080 < a.x.request.count := by
    change 4080 < (BitVec.ofNat 64 a.x.request.count).toNat ↔ _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (count_lt e)]
  dsimp only at br
  simp only [decide_eq_true_eq,cond] at br
  have path := r18.append (r19.append (br.1))
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  refine ⟨if 4080 < a.x.request.count then jumpStep load.actualEntry 46 u20 (address load.actualEntry 194) else skipStep load.actualEntry 46 u20,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · unfold gateLog
    rw [e.entry];exact path
  · rw [e.caller];exact br.2
  · split
    · exact (((c.sp).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((c.sp).regKeep (by decide)).regKeep (by decide)).skip
  · split <;> exact c.bank
  · apply c.framed.mem br.2.frame
    split <;> rfl
  · split <;> exact c.view
  · split
    · exact (((c.state).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((c.state).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((c.msg).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((c.msg).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((c.slot).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((c.slot).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((c.tls).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((c.tls).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((c.count).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((c.count).regKeep (by decide)).regKeep (by decide)).skip

end Quic.CryptoOut.RISCV64
