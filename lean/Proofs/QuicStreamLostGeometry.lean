import Expected.QuicStreamLostBaseline
import Proofs.QuicStreamLostEdges

namespace Quic.StreamLoss.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (ByteMemory active wellFormed)
open Quic.RangesRemove (count)
open Quic.StreamLost (Request stateAt requestAt lostRange retryFin update insert)
open Quic.StreamLost.Linked
open Quic.SetLossTimer.RFC9002 (First)
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

variable {p : Profile} (d : Data p)

theorem Data.slotFits : d.b.state.toNat + 352 ≤ 2^64 := d.valid.state
theorem Data.inputFits : d.b.request.toNat + 24 ≤ 2^64 := d.valid.request
theorem Data.stackBase :
    (d.b.frame p).base.toNat + frameSize p = d.b.sp.toNat := by
  have h := d.valid.stack
  have small : frameSize p < 2^64 := by cases p <;> decide
  simp only [Buffers.frame,Buffers.stack,BitVec.toNat_sub,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt small]
  omega

theorem Data.stackEnd :
    (d.b.stack p).base.toNat + stackLimit p = d.b.sp.toNat + p.stack := by
  have h := d.stackBase
  have eq : frameSize p + p.stack = stackLimit p := by cases p <;> rfl
  change (d.b.frame p).base.toNat + _ = _
  omega

theorem Data.separate :
    d.b.state.toNat+352 ≤ (d.b.frame p).base.toNat ∨
    d.b.sp.toNat + p.stack ≤ d.b.state.toNat := by
  have a := d.valid.separated.2.1
  have b := a d.b.state
  have c := a (d.b.stack p).base
  have h := d.stackEnd
  have pos : 0 < stackLimit p := by cases p <;> decide
  simp only [Region.Contains,Buffers.ram,Buffers.frame,Buffers.stack] at b c h ⊢
  omega

theorem Data.outsideSlot {a : Nat}
    (lo : d.b.state.toNat ≤ a) (hi : a < d.b.state.toNat+352) :
    d.outside a := by
  have h := d.separate
  unfold outside
  omega

theorem Data.listBase : (d.b.state+128).toNat = d.b.state.toNat+128 := by
  have h := d.slotFits
  rw [BitVec.toNat_add]
  change (_ + 128) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem Data.childPC : d.childLoad.actualCall = d.b.callPC p := by
  rw [d.childLoad.callIdentity,d.loaded.nested,d.loaded.slide,Buffers.callPC,← d.loaded.pc,
    d.load.entryIdentity,d.loaded.origin]
  unfold StreamLost.Linked.childPC
  rw [BitVec.add_assoc,BitVec.add_comm _ d.load.slide,← BitVec.add_assoc]

theorem Data.callOffset : (d.b.callPC p).toNat = d.b.entry.toNat + (branch p).off := by
  have fit := (d.valid.loaded (d.b.code p) (by simp)).1
  have short : (branch p).off < (text p).length := by cases p <;> decide +kernel
  change d.b.entry.toNat + (text p).length ≤ 2^64 at fit
  unfold Buffers.callPC
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show (branch p).off < 2^64 by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem Data.resumePC : (d.b.code p).Contains (d.b.resume p) := by
  have fit := (d.valid.loaded (d.b.code p) (by simp)).1
  have short : (branch p).off + p.callLength < (text p).length := by cases p <;> decide +kernel
  change d.b.entry.toNat + (text p).length ≤ 2^64 at fit
  simp only [Region.Contains,Buffers.code,Buffers.resume,BitVec.toNat_add,d.callOffset,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show p.callLength < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  omega

theorem Data.stackArg : (d.b.arg p).toNat =
    d.b.sp.toNat - (if p.stack = 8 then 88 else 32) := by
  have h := d.valid.stack
  have fit : (if p.stack = 8 then 88 else 32) ≤ frameSize p := by cases p <;> decide
  unfold Buffers.arg
  split <;> rename_i cond <;> simp [cond,BitVec.toNat_sub] at fit ⊢ <;> omega

theorem Data.argBounds :
    (d.b.frame p).base.toNat + p.stack ≤ (d.b.arg p).toNat ∧
    (d.b.arg p).toNat+24 ≤ d.b.sp.toNat ∧ (d.b.arg p).toNat % 8 = 0 ∧
    (d.b.frame p).base.toNat % 16 = p.stack := by
  have h := d.stackBase
  have hs := d.valid.aligned.2.2
  have cases' : (p.stack = 0 ∧ (frameSize p = 128 ∨ frameSize p = 144)) ∨
      (p.stack = 8 ∧ frameSize p = 128) := by cases p <;> decide
  rw [d.stackArg]
  split <;> omega

theorem Data.childBytes {n : ByteMemory}
    (args : RangesAdd.requestAt n (d.b.arg p).toNat = lostRange d.s d.q) :
    RangesAdd.Registered.listBytes n (d.b.child p) = 72 := by
  unfold RangesAdd.Registered.listBytes Buffers.child
  simp only [args]
  rfl

theorem Data.childLoans {n : ByteMemory} {bs : List UInt8}
    (size : bs.length = calleeSize p)
    (h : StreamLost.Prepared d.m n d.b.state.toNat (d.b.arg p).toNat d.s d.q) :
    RangesAdd.Registered.Loans p bs n (d.b.child p) := by
  have C := d.childBytes h.args
  have bound := d.slotFits
  have stack := d.stackBase
  have limits := d.argBounds
  have separate := d.separate
  have align := d.valid.aligned.1
  have callee := d.valid.loaded (d.b.callee p) (by simp)
  have code : RangesAdd.Registered.codeLoan (d.b.child p) bs = d.b.callee p := by
    simp only [RangesAdd.Registered.codeLoan,Buffers.child,Buffers.callee,size]
  have within : ∀ a, (RangesAdd.Registered.listLoan n (d.b.child p)).Contains a →
      d.b.ram.Contains a := by
    simp only [Region.Contains,RangesAdd.Registered.listLoan,C]
    simp only [Buffers.child,d.listBase,Buffers.ram]
    intros;omega
  constructor
  · simp only [Region.Valid,RangesAdd.Registered.listLoan,C]
    simp only [Buffers.child,d.listBase];omega
  · change (d.b.arg p).toNat + 24 ≤ 2^64
    omega
  · rw [code];exact callee.1
  · change (d.b.frame p).base.toNat + p.stack ≤ 2^64
    omega
  · change (d.b.state+128).toNat % 8 = 0
    rw [d.listBase];omega
  · exact limits.2.2.1
  · exact limits.2.2.2
  · intro a ha
    have inside := within a ha
    change d.b.state.toNat ≤ a.toNat ∧ a.toNat < d.b.state.toNat + 352 at inside
    change ¬ ((d.b.arg p).toNat ≤ a.toNat ∧ a.toNat < (d.b.arg p).toNat+24)
    omega
  · rw [code];exact fun a ha => callee.2.1 a (within a ha)
  · intro a ha
    have inside := within a ha
    change d.b.state.toNat ≤ a.toNat ∧ a.toNat < d.b.state.toNat + 352 at inside
    change ¬ ((d.b.frame p).base.toNat ≤ a.toNat ∧ a.toNat < (d.b.frame p).base.toNat+p.stack)
    omega
  · rw [code];exact d.valid.distinct _ d.resumePC
  · dsimp only
    intro _ _
    change wellFormed (active n (d.b.state+128).toNat)
    rw [d.listBase,h.same.entries h.small];exact d.ordered

end Quic.StreamLoss.Registered
