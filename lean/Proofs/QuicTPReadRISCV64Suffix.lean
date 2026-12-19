import Proofs.QuicTPReadRISCV64Many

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

variable {q q' : Pending} {y : Wire} {d : Invocation} {k : Load .linuxRV}

private theorem appendSteps {α : Type} (charge : α → Nat) (log : List (Observation α))
    (es : List Event) (bound : cost charge log + es.length ≤ 288) :
    cost charge (log ++ es.map Observation.step) ≤ 288 := by
  rw [costAppend,costSteps];exact bound

theorem rejectSuffix (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children RAMMachine) (layout : a.b = d.b) {ctx ctx' : Context}
    (pub : PublicWire ctx ctx' wire y) (bad : field wire = none)
    (left : LoopAt l a s 66 cur wire q) (right : LoopAt k d t 66 cur y q')
    (missing : wire = [] → 15 ∉ q.seen ∧ 15 ∉ q'.seen) :
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) rest.Log)), ∃ u v,
      Route engine .linuxRV a.b (decodedChildren a rest) log s u ∧
      Route engine .linuxRV d.b (decodedChildren d rest) log t v ∧
      LoopAt l a u 1054 cur wire q ∧ LoopAt k d v 1054 cur y q' ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤ 288 := by
  let ca := decodedChildren a rest
  let cd := decodedChildren d rest
  rcases framing_cases _ bad with empty|short|⟨id,xs,tag,invalid⟩|⟨id,xs,num,body,tag,len,big⟩
  · have empty' : y = [] := by rw [← List.length_eq_zero_iff,← pub.size,empty];rfl
    obtain ⟨miss,miss'⟩ := missing empty
    subst wire y
    obtain ⟨u,r,h⟩ := loopGuard e left ca
    obtain ⟨v,r',h'⟩ := loopGuard f right cd
    change LoopAt l a u 876 cur [] q at h
    change LoopAt k d v 876 cur [] q' at h'
    obtain ⟨u',d₁,finish⟩ := initialGuard e h ca
    obtain ⟨v',d₂,finish'⟩ := initialGuard f h' cd
    rw [if_neg miss] at finish
    rw [if_neg miss'] at finish'
    have eq : guardLog d.b = guardLog a.b := by rw [layout]
    have eq' : initialLog d.b = initialLog a.b := by rw [layout]
    rw [eq] at r'
    rw [eq'] at d₂
    refine ⟨_,_,_,r.append d₁,r'.append d₂,finish,finish',?_⟩
    intro charge
    apply appendSteps (decoderCharge charge) ((guardLog a.b).map Observation.step) (initialLog a.b)
    rw [costSteps]
    have lengths : (guardLog a.b).length + (initialLog a.b).length = 4 := rfl
    omega
  · have short' := short.transfer pub
    obtain ⟨u,r,h,status,_,bound⟩ := readTag e z rest left short.1
    obtain ⟨v,r',h',status',_,_⟩ := readTag f w rest right short'.1
    rw [(badTag short.2).1] at status
    rw [(badTag short'.2).1] at status'
    obtain ⟨u',d₁,finish⟩ := rejectTag e ca h status
    obtain ⟨v',d₂,finish'⟩ := rejectTag f cd h' status'
    have eq : tagLog rest.Log a.b cur wire = tagLog rest.Log d.b cur y := by
      rw [tagLog_public rest.Log a.b cur wire y pub.size (tag_args pub).2,layout]
    have eq' : rejectLog d.b = rejectLog a.b := by rw [layout]
    rw [← eq] at r'
    rw [eq'] at d₂
    refine ⟨_,_,_,r.append d₁,r'.append d₂,finish,finish',?_⟩
    intro charge
    apply appendSteps (decoderCharge charge) (tagLog rest.Log a.b cur wire) (rejectLog a.b)
    have length : (rejectLog a.b).length = 4 := rfl
    have := bound charge
    omega
  · obtain ⟨ys,tag',invalid',eq⟩ := shortSize_public rest.Log a.b cur pub tag invalid
    obtain ⟨u,r,h,bound⟩ := shortSize e z rest left tag invalid
    obtain ⟨v,r',h',_⟩ := shortSize f w rest right tag' invalid'
    rw [layout] at eq
    have same : shortSizeLog rest.Log a.b cur wire xs = shortSizeLog rest.Log d.b cur y ys :=
      by rw [layout,eq]
    rw [← same] at r'
    exact ⟨_,_,_,r,r',h,h',fun charge => Nat.le_trans (bound charge) (by decide)⟩
  · obtain ⟨ys,num',body',tag',len',big'⟩ := pub.oversized tag len big
    obtain ⟨u,r,h,_,_,_,_,bound⟩ := checkHeader e z rest left tag len
    obtain ⟨v,r',h',_⟩ := checkHeader f w rest right tag' len'
    rw [if_pos big] at h
    rw [if_pos big'] at h'
    have same : checkedLog rest.Log a.b cur wire xs = checkedLog rest.Log d.b cur y ys := by
      rw [checkedLog_public rest.Log a.b cur pub tag tag',layout]
    rw [← same] at r'
    exact ⟨_,_,_,r,r',h,h',bound⟩

end Quic.TPRead.RISCV64
