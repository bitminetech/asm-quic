import Proofs.QuicOnClientHelloRISCV64KeyLoop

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

def shareOfferLog (p : Profile) (b : Buffers) (cur : Address) (off : Nat)
    (prior : Option Share) (xs : Wire) (α : Type) : PrefixLog α :=
  startLog .shares b cur xs α ++
    match exactList OnEE.word xs with
    | none => []
    | some tail => keysLog p b (Sum (List Rd8.TraceEvent) α) (tail.length/4+1)
        (cur+2) (off+2) prior tail

private theorem sizeRead {wire tail : Wire} (good : exactList OnEE.word wire = some tail) :
    OnEE.word wire = some (tail.length,tail) := by
  cases field : OnEE.word wire with
  | none => simp [exactList,field] at good
  | some pair =>
    obtain ⟨n,xs⟩ := pair
    have h : ListHeader.shares.sizeField wire = some (n,xs) := field
    change exactList ListHeader.shares.sizeField wire = _ at good
    rw [ListHeader.exactSize h] at good
    split at good
    next eq => cases good; rw [eq]
    next => contradiction

theorem shareOfferPublic (p : Profile) (b : Buffers) (cur : Address) (off : Nat)
    (prior : Option Share) (α : Type) {u v : Wire}
    (left : exactList OnEE.word xs = some u) (right : exactList OnEE.word ys = some v)
    (same : PublicShares u v) :
    shareOfferLog p b cur off prior xs α = shareOfferLog p b cur off prior ys α := by
  have l : ListHeader.shares.sizeField xs = some (u.length,u) := sizeRead left
  have r : ListHeader.shares.sizeField ys = some (v.length,v) := sizeRead right
  simp only [shareOfferLog,startLog,l,r,if_pos rfl,left,right,same.size]
  rw [publicKeys p b _ _ _ _ same]

theorem shareOfferCost {α : Type} (p : Profile) (b : Buffers) (cur : Address) (off : Nat)
    (prior : Option Share) (xs : Wire) (charge : α → Nat) :
    cost (wordCharge (octetCharge charge)) (shareOfferLog p b cur off prior xs α) ≤ 32*xs.length + 288 := by
  rw [shareOfferLog,costAppend]
  have pre := startCost .shares b cur xs charge
  cases eq : exactList OnEE.word xs with
  | none =>
    simp only [show ∀ f : Sum (List Rd16.TraceEvent) (Sum (List Rd8.TraceEvent) α) → Nat,
      cost f [] = 0 from fun _ => rfl]
    omega
  | some tail =>
    simp only
    have := exactWordSpan eq
    have := keysCost p b (cur+2) (off+2) prior (tail.length/4+1) tail (octetCharge charge)
    omega

theorem processShares (e : Loaded l a) (room : a.b.lengthRoom) (z : DecoderImage a)
    (y : Octet.DecoderImage a) (rest : Children RAMMachine) {off : Nat}
    (h : PayloadAt l a s (handlerOffset 51) cur xs ys q mark 51)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) (fits : ShareFits off q.share) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a (Octet.decodedChildren a rest))
      (shareOfferLog .linuxRV a.b cur off q.share xs rest.Log) s t ∧
      Offered l a t (endOf cur xs) ys mark (offer q 51 off xs) := by
  obtain ⟨u,run,ready⟩ := startEntries .shares e room z y rest h
  change Started .shares l a u cur xs ys q mark (exactList OnEE.word xs) at ready
  rw [shareOfferLog]
  cases eq : exactList OnEE.word xs with
  | none =>
    rw [eq,Started] at ready
    simp only [offer,eq,Bind.bind,Option.bind,List.append_nil]
    exact ⟨u,run,ready⟩
  | some tail =>
    rw [eq,Started] at ready
    have addr : cur+ListHeader.shares.width = a.b.start + BitVec.ofNat 64 (off+2) := by
      rw [pos,BitVec.add_assoc,BitVec.ofNat_add];rfl
    obtain ⟨t,loop,done⟩ := keyLoop e room z (Octet.decodedChildren a rest) (tail.length/4+1)
      (off+2) ready addr (fits.extend (by omega)) (by omega)
    have fuel := sharesEnough tail (off+2) q.share (tail.length/4+1) (tail.length/4) (by omega) (by omega)
    rw [fuel] at done
    simp only [offer,eq,Bind.bind,Option.bind]
    refine ⟨t,run.append loop,?_⟩
    cases dec : shares (tail.length/4) (off+2) q.share tail <;> rw [dec] at done <;> exact done

end Quic.OnClientHello.RISCV64.Inner
