import Proofs.QuicOnClientHelloRISCV64InnerUpdate

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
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
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

open Quic.Put24.Contract (Profile)

theorem elementCost {α : Type} (kind : ListHeader) (p : Profile) (b : Buffers) (cur : Address)
    (count : α → Nat) :
    cost (wordCharge count) (elementLog kind p b cur α) ≤ 52 := by
  cases kind <;>
    simp only [elementLog,safeLog,fieldLog,decodeLog,costAppend,costSteps,costNested,wordCharge] <;>
    exact Nat.le_of_ble_eq_true rfl

theorem updateCost (kind : OfferList) (p : Profile) (b : Buffers) (n : Nat) :
    (updateLog kind p b n).length ≤ 8 := by
  cases kind <;> simp only [updateLog] <;> repeat' first | split | exact Nat.le_of_ble_eq_true rfl

theorem listCost {α : Type} (kind : OfferList) (p : Profile) (b : Buffers) (cur : Address)
    (xs : Wire) (count : α → Nat) :
    cost (wordCharge count) (listLog kind p b α cur xs) ≤ 32*xs.length + 64 := by
  match xs with
  | [] | [_] => rw [listLog,costSteps]; cases kind <;> exact Nat.le_of_ble_eq_true rfl
  | hi::lo::tail =>
    rw [listLog,costAppend,costAppend,costSteps,List.length_cons,List.length_cons]
    have := elementCost kind.header p b cur count
    have := updateCost kind p b (suiteCode hi lo)
    have := listCost kind p b (cur+2) tail count
    omega
termination_by xs.length
decreasing_by simp; omega

def offersLog (kind : OfferList) (p : Profile) (b : Buffers) (cur : Address) (xs : Wire)
    (α : Type) : PrefixLog α :=
  startLog kind.header b cur xs α ++
    match exactList kind.header.sizeField xs with
    | none => []
    | some tail => listLog kind p b (Sum (List Rd8.TraceEvent) α) (cur + kind.header.width) tail

theorem offersCost {α : Type} (kind : OfferList) (p : Profile) (b : Buffers) (cur : Address)
    (xs : Wire) (count : α → Nat) :
    cost (wordCharge (octetCharge count)) (offersLog kind p b cur xs α) ≤ 32*xs.length + 192 := by
  rw [offersLog,costAppend]
  have pre := startCost kind.header b cur xs count
  cases eq : exactList kind.header.sizeField xs with
  | none =>
    simp only [show ∀ f : Sum (List Rd16.TraceEvent) (Sum (List Rd8.TraceEvent) α) → Nat,
      cost f [] = 0 from fun _ => rfl]
    omega
  | some tail =>
    have small : tail.length ≤ xs.length := by
      cases rd : kind.header.sizeField xs with
      | none => rw [ListHeader.exactNone rd] at eq; contradiction
      | some pair =>
        obtain ⟨n,ys⟩ := pair
        rw [ListHeader.exactSize rd] at eq
        split at eq
        · cases eq
          cases kind with
          | versions =>
            obtain ⟨_,rfl,_⟩ := byte_read rd
            simp
          | groups =>
            obtain ⟨_,_,rfl,_⟩ := word_read rd
            simp only [List.length_cons]
            omega
        · contradiction
    simp only
    have := listCost kind p b (cur + kind.header.width) tail (octetCharge count)
    omega

theorem processOffers (kind : OfferList) (e : Loaded l a) (room : a.b.lengthRoom)
    (z : DecoderImage a) (y : Octet.DecoderImage a) (rest : Children RAMMachine) (off : Nat)
    (h : PayloadAt l a s (handlerOffset kind.tag) cur xs ys q mark kind.tag) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (offersLog kind .linuxRV a.b cur xs rest.Log) s t ∧
      Offered l a t (endOf cur xs) ys mark (offer q kind.tag off xs) := by
  have tag : kind.tag = kind.header.tag := by cases kind <;> rfl
  have field : kind.sizeField = kind.header.sizeField := by cases kind <;> rfl
  rw [tag] at h
  obtain ⟨u,run,ready⟩ := startEntries kind.header e room z y rest h
  rw [OfferList.reference,field,offersLog]
  cases eq : exactList kind.header.sizeField xs with
  | none =>
    rw [eq,Started] at ready
    rw [List.append_nil]
    exact ⟨u,run,ready⟩
  | some tail =>
    rw [eq,Started] at ready
    obtain ⟨t,loop,done⟩ := processList kind e z (Octet.decodedChildren a rest) ready
    exact ⟨t,run.append loop,done⟩

end Quic.OnClientHello.RISCV64.Inner
