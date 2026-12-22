import Proofs.QuicReseedARM64Call
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

open Crypto.ARM64.Imported
open Quic.MessageHash.ARM64 (writable)
open Native (inside)

theorem keyFree (e : Entry base delta s) (h : inside a (key s) 32) : free s a := by
  unfold inside at h
  have eq : a = offset (key s) (a.toNat - (key s).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [offsetNat _ _ (by omega)]
    omega
  exact eq.symm ▸ e.keyFree _ (show a.toNat - (key s).toNat < 32 by omega)

theorem setup (e : Entry base delta s) (h : Entered s t base delta) :
    CallerEntry (shaPC base delta) t (message t) 88 := by
  have room := e.room
  have mod := spMod e
  have sp := blockNat e
  have stk : entryStack t = s.sp-608 := by
    change t.sp-416#64 = _
    rw [h.sp,block,BitVec.sub_sub];rfl
  have low : (entryStack t).toNat = s.sp.toNat - 608 := by
    rw [stk];exact minusNat s.sp 608 room
  have len : (message t).bytes.size ≤ 64 := Nat.le_of_eq h.size
  refine ⟨⟨Nat.le_refl 24,(by decide : 24 % 8 = 0),(by decide : 24 ≤ 88),len⟩,
    (by decide : 88 < 2^64),Nat.le_refl 88,(by decide : 24 ≤ 88),
    Nat.lt_of_le_of_lt len (by decide),?_,?_,?_,?_,?_,?_,?_,e.shaExtent,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,payload t,h.pc,h.live,?_⟩
  · rw [h.arg];omega
  · rw [h.dst];exact e.keyAligned
  · rw [h.sp];omega
  · rw [h.sp];omega
  · change (t.readReg64 .x0).toNat + 88 ≤ 2^64
    rw [h.arg];omega
  · change (t.readReg64 .x1).toNat + 32 ≤ 2^64
    rw [h.dst];exact e.keyEnd
  · change (entryStack t).toNat + 416 ≤ 2^64
    omega
  · intro p hp
    change inside p (t.readReg64 .x1) 32 ∧ inside p (t.readReg64 .x0) 88 at hp
    rw [h.dst,h.arg] at hp
    have free := keyFree e hp.1
    unfold inside at hp;unfold ARM64.free at free;omega
  · intro p hp
    change inside p (t.readReg64 .x1) 32 ∧ inside p (entryStack t) 416 at hp
    rw [h.dst] at hp
    have free := keyFree e hp.1
    unfold inside at hp;unfold ARM64.free at free;omega
  · intro p hp
    have away := (e.shaFree _ hp.2).2
    have hit : inside p (t.readReg64 .x1) 32 := hp.1
    rw [h.dst] at hit
    unfold inside at hit;unfold separate at away;omega
  · intro p hp
    change inside p (entryStack t) 416 ∧ inside p (t.readReg64 .x0) 88 at hp
    rw [h.arg] at hp
    unfold inside at hp;omega
  · intro p hp
    have away := (e.shaFree _ hp.2).1
    have hit : inside p (entryStack t) 416 := hp.1
    unfold inside at hit;unfold free at away;omega
  · intro p hp
    apply h.data.rights.readable
    apply e.inputRead
    rw [← h.arg];exact hp
  · intro p hp
    apply h.data.rights.readable
    apply e.stackRead
    rw [← stk];exact hp
  · intro p hp
    rw [writable h.data.rights]
    apply e.stackWrite
    rw [← stk];exact hp
  · intro p hp
    rw [writable h.data.rights]
    apply e.outputWrite
    rw [← h.dst];exact hp
  · rw [h.arg];exact h.packed.headers.1
  · rw [h.arg];exact h.packed.headers.2.1
  · rw [h.arg,h.size];exact h.packed.headers.2.2
  · apply codeLoaded_of_cells e.shaLoaded
    intro i hi
    rw [program_code_length] at hi
    exact h.data.away e (e.shaFree _ (caller_region_contains_offset
      (callerImage (shaPC base delta)) e.shaExtent i hi)).1

#print axioms setup
end Quic.Reseed.ARM64
