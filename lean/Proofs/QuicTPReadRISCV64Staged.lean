import Proofs.QuicTPReadRISCV64Staging

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


theorem tokenField {d : Invocation} {load : Load .linuxRV} {w y ys : Wire} {q' : Pending}
    (e : Loaded l a) (f : Loaded load d) (z : DecoderGrant a) (z' : DecoderGrant d)
    (g : CopyGrant a) (g' : CopyGrant d) (layout : a.b = d.b)
    (ctx : PublicContext (peerContext a) (peerContext d))
    (left : LoopAt l a s 66 cur wire q) (right : LoopAt load d t 66 cur y q')
    (start : erase q = erase q') (pub : PublicWire (peerContext a) (peerContext d) wire y)
    (ok : field wire = some (2,v,xs)) (ok' : field y = some (2,w,ys))
    (sz : v.length = w.length)
    (fresh : 2 ∉ q.seen) :
    ∃ log : List (Observation Trace), ∃ u u',
      Route engine .linuxRV a.b (readerChildren a) log s u ∧
      Route engine .linuxRV d.b (readerChildren d) log t u' ∧
      AfterField l a u xs (accept (peerContext a) q 2 v) ∧
      AfterField load d u' ys (accept (peerContext d) q' 2 w) ∧
      cost charge log ≤ 240 * (v.length + 2) := by
  have fresh' : 2 ∉ q'.seen := by rw [← erased_seen start];exact fresh
  obtain ⟨_,_,paired,_,_,tail⟩ := matchingValue pub ok
  rw [ok'] at paired
  cases paired
  have leftResult := tokenGuard e z (cidChildren a (copyChildren a)) left ok fresh
  have rightResult := tokenGuard f z' (cidChildren d (copyChildren d)) right ok' fresh'
  have joined : tokenGuardLog (cidChildren a (copyChildren a)).Log a.b cur wire (peerContext a) =
      tokenGuardLog (cidChildren d (copyChildren d)).Log d.b cur y (peerContext d) := by
    rw [tokenGuardLog_public _ a.b cur ctx pub ok,layout]
    rfl
  simp only [← joined] at rightResult
  rw [tokenDecision _ _ _ fresh,tokenDecision _ _ _ fresh']
  by_cases valid : (peerContext a).server = false ∧ v.length = 16
  · have valid' : (peerContext d).server = false ∧ w.length = 16 := by rw [← ctx.server,← sz];exact valid
    simp only [if_pos valid] at leftResult
    simp only [if_pos valid'] at rightResult
    obtain ⟨u,first,body,path,checked,span,budget⟩ := leftResult
    obtain ⟨u',first',body',path',checked',span',_⟩ := rightResult
    rw [if_pos valid,if_pos valid']
    obtain ⟨out,r₁,after,limit⟩ := stageToken e g checked.1 checked.2 span.payload valid.2 fresh span.remaining
    obtain ⟨out',r₂,after',_⟩ := stageToken f g' checked'.1 checked'.2 span'.payload valid'.2 fresh' span'.remaining
    have same : first = first' := by
      have sameEnd : cursorAt a.b xs = cursorAt d.b ys := by rw [cursorAt,cursorAt,layout,tail.size]
      have len := span.payload.size
      rw [sameEnd,sz] at len
      apply BitVec.eq_of_toNat_eq
      exact Nat.add_right_cancel (len.trans span'.payload.size.symm)
    have eq : tokenLog d.b first' = tokenLog a.b first := by rw [same,layout]
    rw [eq] at r₂
    refine ⟨_,_,_,path.append r₁,path'.append r₂,after,after',?_⟩
    erw [costAppend]
    exact Nat.le_trans (Nat.add_le_add (budget (cidCharge List.length)) limit) (by omega)
  · have bad : ¬ ((peerContext d).server = false ∧ w.length = 16) := by rw [← ctx.server,← sz];exact valid
    simp only [if_neg valid] at leftResult
    simp only [if_neg bad] at rightResult
    obtain ⟨u,_,_,path,checked,_,budget⟩ := leftResult
    obtain ⟨u',_,_,path',checked',_,_⟩ := rightResult
    rw [if_neg valid,if_neg bad]
    refine ⟨_,_,_,path,path',checked,checked',?_⟩
    exact Nat.le_trans (budget (cidCharge List.length)) (by omega)

end Quic.TPRead.RISCV64
