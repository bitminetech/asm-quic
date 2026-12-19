import Proofs.QuicTPReadX86CIDFinish
import Proofs.QuicTPReadEraseCID

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}



variable {yes : Bool}


theorem cidGuardFailure (k : Identity) (c : Context) (q : Pending) (v : Wire)
    (fresh : k.key ∉ q.seen) (bad : ¬ (k.allowed c = true ∧ v.length ≤ 20)) :
    accept c q k.key v = none := by
  rw [k.acceptance c q v fresh]
  split
  · next test =>
    have ok := Bool.and_eq_true_iff.mp test
    have len : v.length ≤ 20 := of_decide_eq_true (Bool.and_eq_true_iff.mp ok.2).1
    exact (bad ⟨ok.1,len⟩).elim
  · rfl

theorem cidAccepted (k : Identity) (fresh : k.key ∉ q.seen)
    (allowed : k.allowed (peerContext a) = true)
    (after : if matchesID (k.expected (peerContext a)) v then
      LoopAt a s 108 (cursorAt a.b xs) xs {q with seen := k.key :: q.seen} else AtError a s) :
    AfterField a s xs (accept (peerContext a) q k.key v) := by
  rw [k.acceptance _ _ _ fresh,allowed,Bool.true_and]
  split at after
  · next h => rw [if_pos h];exact after
  · next h => rw [if_neg h];exact after

theorem cidField {d : Invocation os} {load : Load os.profile} {w y ys : Wire} {q' : Pending}
    (e : Loaded l a) (f : Loaded load d) (z : DecoderGrant a) (z' : DecoderGrant d)
    (g : CIDGrant a) (g' : CIDGrant d) (rest : Children Cpu) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (left : LoopAt a s 108 cur wire q) (right : LoopAt d t 108 cur y q')
    (start : erase q = erase q') (pub : PublicWire (peerContext a) (peerContext d) wire y)
    (ok : field wire = some (k.key,v,xs)) (ok' : field y = some (k.key,w,ys))
    (sz : v.length = w.length)
    (value : publicValue (peerContext a) k.key v = publicValue (peerContext d) k.key w)
    (fresh : k.key ∉ q.seen) :
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) (Sum CIDTrace rest.Log))), ∃ u u',
      Route engine os.profile a.b (decodedChildren a (cidChildren a rest)) log s u ∧
      Route engine os.profile d.b (decodedChildren d (cidChildren d rest)) log t u' ∧
      AfterField a u xs (accept (peerContext a) q k.key v) ∧
      AfterField d u' ys (accept (peerContext d) q' k.key w) ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge (cidCharge charge)) log ≤ 240 * (v.length + 2) := by
  have fresh' : k.key ∉ q'.seen := by rw [← erased_seen start];exact fresh
  obtain ⟨_,_,paired,_,_,tail⟩ := matchingValue pub ok
  rw [ok'] at paired
  cases paired
  obtain ⟨role,sizes,answer⟩ := k.sameComparison ctx value
  obtain ⟨u,first,body,path,checked,rem,budget⟩ := cidInput e z (cidChildren a rest) left ok fresh
  obtain ⟨u',first',body',path',checked',rem',_⟩ := cidInput f z' (cidChildren d rest) right ok' fresh'
  have joined : cidInputLog (cidChildren a rest).Log os.profile a.b cur wire k (peerContext a) v xs =
      cidInputLog (cidChildren d rest).Log os.profile d.b cur y k (peerContext d) w ys := by
    rw [cidInputLog_public _ os.profile a.b cur ctx pub ok sz tail,layout]
    rfl
  rw [← joined] at path'
  by_cases valid : k.allowed (peerContext a) = true ∧ v.length ≤ 20
  · have valid' : k.allowed (peerContext d) = true ∧ w.length ≤ 20 := by rw [← role,← sz];exact valid
    rw [if_pos valid] at checked
    rw [if_pos valid'] at checked'
    obtain ⟨out,mid,h,r₁,after,bound⟩ := compareCID e g rest checked valid.1 valid.2 rem
    obtain ⟨out',mid',h',r₂,after',_⟩ := compareCID f g' rest checked' valid'.1 valid'.2 rem'
    have same := h.paired h' e f layout valid.1 valid'.1 valid.2 sz sizes
    have trace : compareLog rest.Log os.profile a.b k (matchesID (k.expected (peerContext a)) v) (cidTrace a k mid) =
        compareLog rest.Log os.profile d.b k (matchesID (k.expected (peerContext d)) w) (cidTrace d k mid') := by
      rw [layout,answer,same]
    rw [← trace] at r₂
    refine ⟨_,_,_,path.append r₁,path'.append r₂,cidAccepted k fresh valid.1 after,
      cidAccepted k fresh' valid'.1 after',?_⟩
    intro charge
    erw [costAppend]
    have tailCost := compareCost charge os.profile a.b k (matchesID (k.expected (peerContext a)) v) (cidTrace a k mid)
    exact Nat.le_trans (Nat.add_le_add (budget (cidCharge charge)) tailCost) (by omega)
  · have bad : ¬ (k.allowed (peerContext d) = true ∧ w.length ≤ 20) := by rw [← role,← sz];exact valid
    rw [if_neg valid] at checked
    rw [if_neg bad] at checked'
    rw [cidGuardFailure k _ _ _ fresh valid,cidGuardFailure k _ _ _ fresh' bad]
    refine ⟨_,_,_,path,path',checked,checked',?_⟩
    intro charge
    exact Nat.le_trans (budget (cidCharge charge)) (by omega)

end Quic.TPRead.X86_64
