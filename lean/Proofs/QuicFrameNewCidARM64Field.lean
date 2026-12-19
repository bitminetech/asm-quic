import Proofs.QuicFrameNewCidARM64Loop

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.FrameStream (Scan)
open EthLib.Networking.Quic (Varint)

def inspectLog (p : Buffers) (i : Nat) :=
  leadReadLog p i ++ widthLog p ++ roomLog p

def fieldLog (p : Buffers) (stop i w : Nat) :=
    nonemptyLog p ++ if stop ≤ i then [] else
      inspectLog p i ++ if stop < i + w then [] else completeLog p i w

def FieldExit (a : Invocation os) (xs : List Address) (k : Address)
    (r : Option (Varint × Nat)) (t : State) :=
  match r with
  | none => Epilogue a (original a) t ∧ At a t 596
  | some (v,j) => Produced a xs k j (BitVec.ofNat 64 v.val) t ∧ At a t 128

theorem inspectField (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (hi : i < a.input.q.stop) (q : Reading a xs k i s) (pc : At a s 64) :
    ∃ t, Runs a (inspectLog (buffers a) i) s t ∧ Selected a xs k i t ∧
      At a t (if a.input.q.stop < i + widthAt a i then 596 else 92) := by
  obtain ⟨u,r,q',p',p⟩ := leadRead e hi q pc
  obtain ⟨v,d,w,pv⟩ := selectWidth e q' p p'
  obtain ⟨t,c,sel,pt⟩ := room e hi w pv
  exact ⟨t,(r.append d).append c,sel,pt⟩

theorem readField (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    {r : Option (Varint × Nat)}
    (q : Reading a xs k i s) (pc : At a s 56)
    (start : i ≤ a.input.q.stop)
    (sc : Scan (cpuRead (original a)) a.b.packet a.input.q.stop i true r) :
    ∃ t, Runs a (fieldLog (buffers a) a.input.q.stop i (widthAt a i)) s t ∧
      FieldExit a xs k r t := by
  have cap := e.cap
  cases sc with
  | short bad =>
    obtain ⟨v,check,qv,pv⟩ := nonempty e (by omega) q pc
    by_cases empty : a.input.q.stop ≤ i
    · rw [if_pos empty] at pv
      refine ⟨v,?_,qv.fixed.base,pv⟩
      simpa [fieldLog,empty] using check
    · rw [if_neg empty] at pv
      obtain ⟨t,test,sel,pt⟩ := inspectField e (by omega) qv pv
      change a.input.q.stop < i + widthAt a i at bad
      rw [if_pos bad] at pt
      refine ⟨t,?_,sel.reading.fixed.base,pt⟩
      simpa [fieldLog,empty,bad] using (check.append test)
  | read v fits val _ =>
    obtain ⟨w,check,qw,pw⟩ := nonempty e (by omega) q pc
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
      (check.append (test.append last))

end Quic.FrameNewCid.ARM64
