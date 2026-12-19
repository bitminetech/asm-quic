import Proofs.QuicFrameStreamARM64Loop

namespace Quic.FrameStream.ARM64

open Arm64
open Quic.Baseline Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

def inspectLog (p : Buffers) (i : Nat) :=
  leadReadLog p i ++ widthLog p ++ roomLog p

def fieldLog (p : Buffers) (stop i w : Nat) (present : Bool) :=
  gateLog p ++ if present then
    nonemptyLog p ++ if stop ≤ i then [] else
      inspectLog p i ++ if stop < i + w then [] else completeLog p i w
    else []

def FieldExit (a : Invocation os) (xs : List Address) (k : Address)
    (r : Option (Varint × Nat)) (t : State) :=
  match r with
  | none => Epilogue a (original a) t ∧ At a t 236
  | some (v,j) => Produced a xs k j (BitVec.ofNat 64 v.val) t ∧ At a t 140

theorem inspectField (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (hi : i < a.input.q.stop) (q : Reading a xs k i s) (pc : At a s 76) :
    ∃ t, Runs a (inspectLog (buffers a) i) s t ∧ Selected a xs k i t ∧
      At a t (if a.input.q.stop < i + widthAt a i then 236 else 104) := by
  obtain ⟨u,r,q',p',p⟩ := leadRead e hi q pc
  obtain ⟨v,d,w,pv⟩ := selectWidth e q' p p'
  obtain ⟨t,c,sel,pt⟩ := room e hi w pv
  exact ⟨t,(r.append d).append c,sel,pt⟩

theorem readField (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    {present : Bool} {r : Option (Varint × Nat)}
    (q : Reading a xs k i s) (pc : At a s 56)
    (start : i ≤ a.input.q.stop)
    (mask : present = decide (BitVec.ofNat 64 a.input.q.kind &&& k ≠ 0#64))
    (sc : Scan (cpuRead (original a)) a.b.packet a.input.q.stop i present r) :
    ∃ t, Runs a (fieldLog (buffers a) a.input.q.stop i (widthAt a i) present) s t ∧
      FieldExit a xs k r t := by
  obtain ⟨u,beginRun,zero,pu⟩ := gate e q pc
  have cap := a.input.cap
  cases sc with
  | absent =>
    have no : BitVec.ofNat 64 a.input.q.kind &&& k = 0#64 := by
      by_cases bad : BitVec.ofNat 64 a.input.q.kind &&& k = 0#64
      · exact bad
      · simp [bad] at mask
    rw [if_pos no] at pu
    refine ⟨u,?_,zero,pu⟩
    simpa [fieldLog] using beginRun
  | short bad =>
    have yes : BitVec.ofNat 64 a.input.q.kind &&& k ≠ 0#64 := of_decide_eq_true mask.symm
    rw [if_neg yes] at pu
    obtain ⟨v,check,qv,pv⟩ := nonempty e (by omega) zero.reading pu
    by_cases empty : a.input.q.stop ≤ i
    · rw [if_pos empty] at pv
      refine ⟨v,?_,qv.fixed.base,pv⟩
      simpa [fieldLog,empty] using beginRun.append check
    · rw [if_neg empty] at pv
      obtain ⟨t,test,sel,pt⟩ := inspectField e (by omega) qv pv
      change a.input.q.stop < i + widthAt a i at bad
      rw [if_pos bad] at pt
      refine ⟨t,?_,sel.reading.fixed.base,pt⟩
      simpa [fieldLog,empty,bad] using beginRun.append (check.append test)
  | read v fits val _ =>
    have yes : BitVec.ofNat 64 a.input.q.kind &&& k ≠ 0#64 := of_decide_eq_true mask.symm
    rw [if_neg yes] at pu
    obtain ⟨w,check,qw,pw⟩ := nonempty e (by omega) zero.reading pu
    have size : 1 ≤ widthAt a i := (V3.size _ _ _).1
    change i + widthAt a i ≤ a.input.q.stop at fits
    have ne : ¬ a.input.q.stop ≤ i := by omega
    rw [if_neg ne] at pw
    obtain ⟨y,test,sel,py⟩ := inspectField e (by omega) qw pw
    rw [if_neg (Nat.not_lt.mpr fits)] at py
    obtain ⟨t,last,qt,pt⟩ := consume e sel py fits
    rw [← val] at qt
    refine ⟨t,?_,qt,pt⟩
    simpa [fieldLog,ne,Nat.not_lt.mpr fits] using
      beginRun.append (check.append (test.append last))

end Quic.FrameStream.ARM64
