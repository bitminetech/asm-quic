import Proofs.QuicRandomARM64Call
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

open Crypto.ARM64.Imported
open Quic.MessageHash.ARM64 (writable)
open Native (inside)

variable {z : State}

theorem setup (e : Entry base delta s) (h : Entered s z t base delta) :
    CallerEntry (shaPC base delta) t (message t) 64 := by
  have room := e.room
  have mod := spMod e
  have sp := bufNat e
  have dg := digestNat e
  have stk : entryStack t = s.sp-624 := by
    change t.sp-416#64 = _
    rw [h.sp,buf,BitVec.sub_sub];rfl
  have low : (entryStack t).toNat = s.sp.toNat - 624 := by
    rw [stk];exact minusNat s.sp 624 room
  have len : (message t).bytes.size ≤ 40 := Nat.le_of_eq h.size
  refine ⟨⟨Nat.le_refl 24,(by decide : 24 % 8 = 0),(by decide : 24 ≤ 64),len⟩,
    (by decide : 64 < 2^64),Nat.le_refl 64,(by decide : 24 ≤ 64),
    Nat.lt_of_le_of_lt len (by decide),?_,?_,?_,?_,?_,?_,?_,e.shaExtent,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,payload t,h.pc,h.live,?_⟩
  · rw [h.arg];omega
  · rw [h.dst];omega
  · rw [h.sp];omega
  · rw [h.sp];omega
  · change (t.readReg64 .x0).toNat + 64 ≤ 2^64
    rw [h.arg];omega
  · change (t.readReg64 .x1).toNat + 32 ≤ 2^64
    rw [h.dst];omega
  · change (entryStack t).toNat + 416 ≤ 2^64
    omega
  · intro p hp
    change inside p (t.readReg64 .x1) 32 ∧ inside p (t.readReg64 .x0) 64 at hp
    rw [h.dst,h.arg] at hp
    unfold inside at hp;omega
  · intro p hp
    change inside p (t.readReg64 .x1) 32 ∧ inside p (entryStack t) 416 at hp
    rw [h.dst] at hp
    unfold inside at hp;omega
  · intro p hp
    have away := (e.shaFree _ hp.2).1
    have hit : inside p (t.readReg64 .x1) 32 := hp.1
    rw [h.dst] at hit
    unfold inside at hit;unfold free at away;omega
  · intro p hp
    change inside p (entryStack t) 416 ∧ inside p (t.readReg64 .x0) 64 at hp
    rw [h.arg] at hp
    unfold inside at hp;omega
  · intro p hp
    have away := (e.shaFree _ hp.2).1
    have hit : inside p (entryStack t) 416 := hp.1
    unfold inside at hit;unfold free at away;omega
  · intro p hp
    apply h.data.stable.keep.readable
    apply e.inputRead
    rw [← h.arg];exact hp
  · intro p hp
    apply h.data.stable.keep.readable
    apply e.stackRead
    rw [← stk];exact hp
  · intro p hp
    rw [writable h.data.stable.keep]
    apply e.stackWrite
    rw [← stk];exact hp
  · intro p hp
    rw [writable h.data.stable.keep]
    apply e.outputWrite
    rw [← h.dst];exact hp
  · rw [h.arg];exact h.data.packed.headers.1
  · rw [h.arg];exact h.data.packed.headers.2.1
  · rw [h.arg,h.size];exact h.data.packed.headers.2.2
  · apply codeLoaded_of_cells e.shaLoaded
    intro i hi
    rw [program_code_length] at hi
    exact h.data.stable.clearRead e (e.shaFree _ (caller_region_contains_offset
      (callerImage (shaPC base delta)) e.shaExtent i hi))

#print axioms setup
end Quic.Random.ARM64
