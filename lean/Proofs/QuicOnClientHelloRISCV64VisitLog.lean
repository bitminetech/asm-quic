import Proofs.QuicOnClientHelloVisit
import Proofs.QuicOnClientHelloRISCV64KeyOffers
import Proofs.QuicOnClientHelloRISCV64Parameters
import Proofs.QuicOnClientHelloRISCV64MatchOffers

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

open Quic.Put24.Contract (Profile)
open Quic.TPRead (Context)

def visitLog (p : Profile) (b : Buffers) (cur : Address) (off : Nat) (q : Offers)
    (tag : Nat) (v : Wire) (α : Type) : List (Observation (MatchLog α)) :=
  if tag = 57 then
    checkedParametersLog b cur (Sum (List Rd8.TraceEvent) (MatcherLogs α)) ++
      (if q.params.isSome then decodeRejectLog b else saveParamsLog b).map Observation.step
  else
    arriveLog b cur tag (Sum (List Rd8.TraceEvent) (MatcherLogs α)) ++
    if tag = 43 then Inner.offersLog .versions p b (cur+4) v (MatcherLogs α)
    else if tag = 10 then Inner.offersLog .groups p b (cur+4) v (MatcherLogs α)
    else if tag = 51 then Inner.shareOfferLog p b (cur+4) (off+4) q.share v (MatcherLogs α)
    else if tag = 13 then matcherLog .signature p b (cur+4) v α
    else if tag = 16 then matcherLog .alpn p b (cur+4) v α
    else []

theorem visitPublic {c d : Context} {q t : Offers} {tag : Nat} {v w : Wire}
    (same : PublicValue c d tag v w) (seen : PublicOffers c d q t)
    (p : Profile) (b : Buffers) (cur : Address) (off : Nat) (α : Type) :
    visitLog p b cur off q tag v α = visitLog p b cur off t tag w α := by
  obtain ⟨present,share⟩ := publicFields seen
  simp only [visitLog,present,share]
  cases same with
  | common _ eq => rw [eq]
  | params id _ => subst tag;rw [if_pos rfl,if_pos rfl]
  | keys id left right entries =>
    subst tag
    simp only [show (51 : Nat) ≠ 57 by decide,show (51 : Nat) ≠ 43 by decide,
      show (51 : Nat) ≠ 10 by decide,if_false,if_true]
    rw [Inner.shareOfferPublic p b (cur+4) (off+4) t.share (MatcherLogs α) left right entries]
  | ignored skip =>
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
    simp only [skip.1,skip.2.1,skip.2.2.1,skip.2.2.2.1,skip.2.2.2.2.1,skip.2.2.2.2.2,if_false]

theorem visitCost {α : Type} (p : Profile) (b : Buffers) (cur : Address) (off : Nat)
    (q : Offers) (tag : Nat) (v : Wire) (count : α → Nat) :
    cost (matchCharge count) (visitLog p b cur off q tag v α) ≤ 32*v.length + 448 := by
  let child := protocolCharge (signatureCharge count)
  unfold visitLog matchCharge
  split
  · rw [costAppend,costSteps]
    have := parametersCost b cur (octetCharge child)
    have bound : (if q.params.isSome then decodeRejectLog b else saveParamsLog b).length ≤ 96 := by
      split <;> exact Nat.le_of_ble_eq_true rfl
    exact Nat.le_trans (Nat.add_le_add this bound) (by omega)
  · rw [costAppend]
    have start := arriveCost b cur tag (octetCharge child)
    split
    · have := Inner.offersCost .versions p b (cur+4) v child
      exact Nat.le_trans (Nat.add_le_add start this) (by omega)
    split
    · have := Inner.offersCost .groups p b (cur+4) v child
      exact Nat.le_trans (Nat.add_le_add start this) (by omega)
    split
    · have := Inner.shareOfferCost p b (cur+4) (off+4) q.share v child
      exact Nat.le_trans (Nat.add_le_add start this) (by omega)
    split
    · have := matcherCost .signature p b (cur+4) v count
      unfold matchCharge at this
      exact Nat.le_trans (Nat.add_le_add start this) (by omega)
    split
    · have := matcherCost .alpn p b (cur+4) v count
      unfold matchCharge at this
      exact Nat.le_trans (Nat.add_le_add start this) (by omega)
    · exact Nat.le_trans (Nat.add_le_add start (show 0 ≤ 0 from Nat.le_refl 0)) (by omega)

end Quic.OnClientHello.RISCV64
