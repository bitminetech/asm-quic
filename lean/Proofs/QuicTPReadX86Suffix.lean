import Proofs.QuicTPReadX86Many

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

variable {q q' : Pending} {y : Wire} {d : Invocation os} {k : Load os.profile}

private theorem appendSteps {α : Type} (charge : α → Nat) (log : List (Observation α))
    (es : List Event) (bound : cost charge log + es.length ≤ 288) :
    cost charge (log ++ es.map Observation.step) ≤ 288 := by
  rw [costAppend,costSteps];exact bound

theorem rejectSuffix (e : Loaded l a) (f : Loaded k d) (z : DecoderGrant a) (w : DecoderGrant d)
    (rest : Children Cpu) (layout : a.b = d.b) {ctx ctx' : Context}
    (pub : PublicWire ctx ctx' wire y) (bad : field wire = none)
    (left : LoopAt a s 108 cur wire q) (right : LoopAt d t 108 cur y q')
    (missing : wire = [] → 15 ∉ q.seen ∧ 15 ∉ q'.seen) :
    ∃ log : List (Observation (Sum (List Quic.Vget.TraceEvent) rest.Log)), ∃ u v,
      Route engine os.profile a.b (decodedChildren a rest) log s u ∧
      Route engine os.profile d.b (decodedChildren d rest) log t v ∧
      LoopAt a u 1441 cur wire q ∧ LoopAt d v 1441 cur y q' ∧
      ∀ charge : rest.Log → Nat, cost (decoderCharge charge) log ≤ 288 := by
  let ca := decodedChildren a rest
  let cd := decodedChildren d rest
  rcases framing_cases _ bad with empty|short|⟨id,xs,tag,invalid⟩|⟨id,xs,num,body,tag,len,big⟩
  · have empty' : y = [] := by rw [← List.length_eq_zero_iff,← pub.size,empty];rfl
    obtain ⟨miss,miss'⟩ := missing empty
    subst wire y
    obtain ⟨u,r,h⟩ := loopGuard e left ca
    obtain ⟨v,r',h'⟩ := loopGuard f right cd
    change LoopAt a u 1318 cur [] q at h
    change LoopAt d v 1318 cur [] q' at h'
    obtain ⟨u',d₁,finish⟩ := initialGuard e h ca
    obtain ⟨v',d₂,finish'⟩ := initialGuard f h' cd
    rw [if_neg miss] at finish
    rw [if_neg miss'] at finish'
    have eq : guardLog d.b = guardLog a.b := by rw [layout]
    have eq' : initialLog os.profile d.b = initialLog os.profile a.b := by rw [layout]
    rw [eq] at r'
    rw [eq'] at d₂
    refine ⟨_,_,_,r.append d₁,r'.append d₂,finish,finish',?_⟩
    intro charge
    apply appendSteps (decoderCharge charge) ((guardLog a.b).map Observation.step) (initialLog os.profile a.b)
    rw [costSteps]
    have lengths : (guardLog a.b).length + (initialLog os.profile a.b).length = 4 := rfl
    omega
  · have short' := short.transfer pub
    obtain ⟨u,r,h,status,_,bound⟩ := readTag e z rest left short.1
    obtain ⟨v,r',h',status',_,_⟩ := readTag f w rest right short'.1
    rw [(badTag short.2).1] at status
    rw [(badTag short'.2).1] at status'
    obtain ⟨u',d₁,finish⟩ := rejectTag e ca h status
    obtain ⟨v',d₂,finish'⟩ := rejectTag f cd h' status'
    have eq : tagLog rest.Log os.profile a.b cur wire = tagLog rest.Log os.profile d.b cur y := by
      rw [tagLog_public rest.Log os.profile a.b cur wire y pub.size (tag_args pub).2,layout]
    have eq' : rejectLog os.profile d.b = rejectLog os.profile a.b := by rw [layout]
    rw [← eq] at r'
    rw [eq'] at d₂
    refine ⟨_,_,_,r.append d₁,r'.append d₂,finish,finish',?_⟩
    intro charge
    apply appendSteps (decoderCharge charge) (tagLog rest.Log os.profile a.b cur wire) (rejectLog os.profile a.b)
    have length : (rejectLog os.profile a.b).length = 8 := rfl
    have := bound charge
    omega
  · obtain ⟨ys,tag',invalid',eq⟩ := shortSize_public rest.Log os.profile a.b cur pub tag invalid
    obtain ⟨u,r,h,bound⟩ := shortSize e z rest left tag invalid
    obtain ⟨v,r',h',_⟩ := shortSize f w rest right tag' invalid'
    rw [layout] at eq
    have same : shortSizeLog rest.Log os.profile a.b cur wire xs = shortSizeLog rest.Log os.profile d.b cur y ys :=
      by rw [layout,eq]
    rw [← same] at r'
    exact ⟨_,_,_,r,r',h,h',fun charge => Nat.le_trans (bound charge) (by decide)⟩
  · obtain ⟨ys,num',body',tag',len',big'⟩ := pub.oversized tag len big
    obtain ⟨u,r,h,_,_,_,_,_,bound⟩ := checkHeader e z rest left tag len
    obtain ⟨v,r',h',_⟩ := checkHeader f w rest right tag' len'
    rw [if_pos big] at h
    rw [if_pos big'] at h'
    have same : checkedLog rest.Log os.profile a.b cur wire xs = checkedLog rest.Log os.profile d.b cur y ys := by
      rw [checkedLog_public rest.Log os.profile a.b cur pub tag tag',layout]
    rw [← same] at r'
    exact ⟨_,_,_,r,r',h,h',bound⟩

end Quic.TPRead.X86_64
