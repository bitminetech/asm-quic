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

def transcriptLog (p : Buffers) (transcript : Nat) : List Event :=
  [⟨p.entry + 50, 2, []⟩,
   ⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, []⟩,
   ⟨p.entry + 60, 4, [(.read, p.state + BitVec.ofNat 64 transcript,8)]⟩,
   ⟨p.entry + 64, 4, []⟩]

theorem transcriptGate (e : Loaded load a) (c : Active a s 50)
    (fits : a.x.request.count ≤ 4080) :
    ∃ z, Runs a (transcriptLog a.b a.x.request.transcript) s z ∧
      Active a z (if 7440 - a.x.request.count < a.x.used then 194 else 68) := by
  have ctrl := e.input.control e.geometry (c.view.inputs e.geometry e.input).1
  have w : Word .linuxRV a.b (bytes a s) (a.b.state + BitVec.ofNat 64 a.x.request.transcript) (BitVec.ofNat 64 a.x.used) := by
    exact ctrl.1
  have small : a.x.used < 2^64 := Quic.StreamDropRx.readLE_bound _ _ 8
  have sub : (7440 - BitVec.ofNat 64 a.x.request.count : Address).toNat = 7440 - a.x.request.count := by
    have b : (7440 : Address).toNat = 7440 := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,b,BitVec.toNat_ofNat];omega),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (count_lt e),b]
  have p21 := c.here
  rw [e.caller] at p21
  obtain ⟨r21,p22⟩ := lui21 e p21
  let u22 := regStep load.actualEntry 50 s 5 (8192)
  change At (a := a) load u22 52 at p22
  have lhs22 : HasWord u22 5 (8192) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r22,p23⟩ := one_addi e p22 (by decide) (src := 5) (dst := 5) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs22 3344 rfl
  let u23 := regStep load.actualEntry 52 u22 5 (7440)
  change At (a := a) load u23 56 at p23
  have l : HasWord u23 5 7440 := word_set (n := 5) (validReg _ (by decide)) _
  have right0 : HasWord u23 21 (BitVec.ofNat 64 a.x.request.count) := ((c.count).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r23,p24⟩ := one_sub e p23 (by decide) (lhs := 5) (rhs := 21) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ l right0 rfl
  let u24 := regStep load.actualEntry 56 u23 5 (7440 - BitVec.ofNat 64 a.x.request.count)
  change At (a := a) load u24 60 at p24
  have x24 : HasWord u24 18 (a.b.state + BitVec.ofNat 64 a.x.request.transcript) := (((c.tls).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val24 : mappedBytes (mapping a u24) (a.b.state + BitVec.ofNat 64 a.x.request.transcript) 8 = (BitVec.ofNat 64 a.x.used) :=
    (mappedWord (m := bytes a s) w.fit rfl).trans w.value
  obtain ⟨r24,p25⟩ := one_load8 e p24 (by decide) (src := 18) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x24 0 rfl
    (a.b.state + BitVec.ofNat 64 a.x.request.transcript) (BitVec.add_zero _) ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val24] at r24 p25
  have see24 : reg u24 .x18 = a.b.state + BitVec.ofNat 64 a.x.request.transcript := by
    have val : u24.regs.get? .x18 = some (a.b.state + BitVec.ofNat 64 a.x.request.transcript) := x24
    simp [reg,val]
  let u25 := regStep load.actualEntry 60 u24 6 (BitVec.ofNat 64 a.x.used)
  change At (a := a) load u25 64 at p25
  have left : HasWord u25 5 (7440 - BitVec.ofNat 64 a.x.request.count) := (word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)
  have right : HasWord u25 6 (BitVec.ofNat 64 a.x.used) := word_set (n := 6) (validReg _ (by decide)) _
  have br := one_bltu e p25 (by decide) (target := 194) (lhs := 5) (rhs := 6)
    130 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left right rfl (pc_relative _ _ rfl) rfl
  have cond : (7440 - BitVec.ofNat 64 a.x.request.count : Address).toNat < (BitVec.ofNat 64 a.x.used : Address).toNat ↔ 7440 - a.x.request.count < a.x.used := by
    rw [sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  dsimp only at br
  simp only [decide_eq_true_eq,cond] at br
  have path := r21.append (r22.append (r23.append (r24.append (br.1))))
  simp only [observe,e.width,List.cons_append,List.nil_append,see24] at path
  refine ⟨if 7440 - a.x.request.count < a.x.used then jumpStep load.actualEntry 64 u25 (address load.actualEntry 194) else skipStep load.actualEntry 64 u25,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · unfold transcriptLog
    rw [e.entry];exact path
  · rw [e.caller];exact br.2
  · split
    · exact (((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip
  · split <;> exact c.bank
  · apply c.framed.mem br.2.frame
    split <;> rfl
  · split <;> exact c.view
  · split
    · exact (((((c.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((((c.msg).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.msg).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((((c.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((((c.tls).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.tls).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((((c.count).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.count).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip
def queueLog (p : Buffers) (slot : Nat) : List Event :=
  [⟨p.entry + 112, 4, []⟩,
   ⟨p.entry + 114, 2, []⟩,
   ⟨p.entry + 116, 4, []⟩,
   ⟨p.entry + 120, 4, [(.read, p.state + BitVec.ofNat 64 slot+8,8)]⟩,
   ⟨p.entry + 124, 4, []⟩]

theorem queueGate (e : Loaded load a) (c : Active a s 112)
    (fits : a.x.request.count ≤ 4080) (present : a.x.payload ≠ 0) :
    ∃ z, Runs a (queueLog a.b a.x.request.slot) s z ∧
      Active a z (if 4080 - a.x.request.count < a.x.queued then 194 else 128) := by
  have ctrl := e.input.control e.geometry (c.view.inputs e.geometry e.input).1
  have w : Word .linuxRV a.b (bytes a s) (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) (BitVec.ofNat 64 a.x.queued) := by
    rw [Input.queued,if_neg present];exact ctrl.2.2
  have small : a.x.queued < 2^64 := by
    rw [Input.queued,if_neg present];exact Quic.StreamDropRx.readLE_bound _ _ 8
  have sub : (4080 - BitVec.ofNat 64 a.x.request.count : Address).toNat = 4080 - a.x.request.count := by
    have b : (4080 : Address).toNat = 4080 := rfl
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,b,BitVec.toNat_ofNat];omega),
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt (count_lt e),b]
  have p41 := c.here
  rw [e.caller] at p41
  obtain ⟨r41,p42⟩ := lui41 e p41
  let u42 := regStep load.actualEntry 112 s 5 (4096)
  change At (a := a) load u42 114 at p42
  have lhs42 : HasWord u42 5 (4096) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r42,p43⟩ := one_addi e p42 (by decide) (src := 5) (dst := 5) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs42 4080 rfl
  let u43 := regStep load.actualEntry 114 u42 5 (4080)
  change At (a := a) load u43 116 at p43
  have l : HasWord u43 5 4080 := word_set (n := 5) (validReg _ (by decide)) _
  have right0 : HasWord u43 21 (BitVec.ofNat 64 a.x.request.count) := ((c.count).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r43,p44⟩ := one_sub e p43 (by decide) (lhs := 5) (rhs := 21) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ l right0 rfl
  let u44 := regStep load.actualEntry 116 u43 5 (4080 - BitVec.ofNat 64 a.x.request.count)
  change At (a := a) load u44 120 at p44
  have x44 : HasWord u44 19 (a.b.state + BitVec.ofNat 64 a.x.request.slot) := (((c.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val44 : mappedBytes (mapping a u44) (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) 8 = (BitVec.ofNat 64 a.x.queued) :=
    (mappedWord (m := bytes a s) w.fit rfl).trans w.value
  obtain ⟨r44,p45⟩ := one_load8 e p44 (by decide) (src := 19) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x44 8 rfl
    (a.b.state + BitVec.ofNat 64 a.x.request.slot+8) rfl ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val44] at r44 p45
  have see44 : reg u44 .x19 = a.b.state + BitVec.ofNat 64 a.x.request.slot := by
    have val : u44.regs.get? .x19 = some (a.b.state + BitVec.ofNat 64 a.x.request.slot) := x44
    simp [reg,val]
  let u45 := regStep load.actualEntry 120 u44 6 (BitVec.ofNat 64 a.x.queued)
  change At (a := a) load u45 124 at p45
  have left : HasWord u45 5 (4080 - BitVec.ofNat 64 a.x.request.count) := (word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)
  have right : HasWord u45 6 (BitVec.ofNat 64 a.x.queued) := word_set (n := 6) (validReg _ (by decide)) _
  have br := one_bltu e p45 (by decide) (target := 194) (lhs := 5) (rhs := 6)
    70 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left right rfl (pc_relative _ _ rfl) rfl
  have cond : (4080 - BitVec.ofNat 64 a.x.request.count : Address).toNat < (BitVec.ofNat 64 a.x.queued : Address).toNat ↔ 4080 - a.x.request.count < a.x.queued := by
    rw [sub,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  dsimp only at br
  simp only [decide_eq_true_eq,cond] at br
  have path := r41.append (r42.append (r43.append (r44.append (br.1))))
  simp only [observe,e.width,List.cons_append,List.nil_append,see44] at path
  refine ⟨if 4080 - a.x.request.count < a.x.queued then jumpStep load.actualEntry 124 u45 (address load.actualEntry 194) else skipStep load.actualEntry 124 u45,?_,⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
  · unfold queueLog
    rw [e.entry];exact path
  · rw [e.caller];exact br.2
  · split
    · exact (((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip
  · split <;> exact c.bank
  · apply c.framed.mem br.2.frame
    split <;> rfl
  · split <;> exact c.view
  · split
    · exact (((((c.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((((c.msg).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.msg).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((((c.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((((c.tls).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.tls).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip
  · split
    · exact (((((c.count).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).jump
    · exact (((((c.count).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).skip

end Quic.CryptoOut.RISCV64
