import Proofs.QuicOnClientHelloRISCV64VisitLog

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
open Quic.OnEE (extension malformed)

theorem visitExtension (e : Loaded l a) (room : a.b.lengthRoom)
    (z : DecoderImage a) (y : Octet.DecoderImage a) (ap : ProtocolImage a) (sig : SignatureImage a)
    (rest : Children RAMMachine) {off tag : Nat} {wire : Wire}
    (h : LoopAt l a s 458 cur wire q mark)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) (fit : ShareFits off q.share)
    (read : extension wire = some (tag,payload,xs)) :
    ∃ t, Route engine .linuxRV a.b (matcherChildren a rest)
      (visitLog .linuxRV a.b cur off q tag payload rest.Log) s t ∧
      ∃ ptr, Inner.Offered l a t (endOf (cur+4) payload) xs ptr (offer q tag (off+4) payload) := by
  let children := protocolChildren a (signatureChildren a rest)
  let octets := Octet.decodedChildren a children
  unfold visitLog
  by_cases tp : tag = 57
  · subst tag
    rw [if_pos rfl]
    cases prior : q.params with
    | none =>
      rw [firstOffer prior]
      obtain ⟨t,run,done⟩ := firstParameters e z octets h read prior
      exact ⟨t,run,cur+4,done⟩
    | some old =>
      have seen : q.params.isSome = true := by rw [prior];rfl
      rw [repeatOffer seen]
      obtain ⟨t,run,done⟩ := repeatParameters e z octets h read seen
      exact ⟨t,run,mark,done⟩
  rw [if_neg tp]
  obtain ⟨u,pre,ready⟩ := arriveExtension e z octets h read
  by_cases t43 : tag = 43
  · rw [if_pos t43]
    subst tag
    obtain ⟨t,run,done⟩ := Inner.processOffers .versions e room z y children (off+4) ready
    exact ⟨t,pre.append run,mark,done⟩
  rw [if_neg t43]
  by_cases t10 : tag = 10
  · rw [if_pos t10]
    subst tag
    obtain ⟨t,run,done⟩ := Inner.processOffers .groups e room z y children (off+4) ready
    exact ⟨t,pre.append run,mark,done⟩
  rw [if_neg t10]
  by_cases t51 : tag = 51
  · rw [if_pos t51]
    subst tag
    obtain ⟨t,run,done⟩ := Inner.processShares e room z y children ready (plusHeader pos) (fit.extend (by omega))
    exact ⟨t,pre.append run,mark,done⟩
  rw [if_neg t51]
  by_cases t13 : tag = 13
  · rw [if_pos t13]
    subst tag
    obtain ⟨t,run,done⟩ := processMatcher .signature e ap sig rest (off+4) ready
    exact ⟨t,pre.append run,mark,done⟩
  rw [if_neg t13]
  by_cases t16 : tag = 16
  · rw [if_pos t16]
    subst tag
    obtain ⟨t,run,done⟩ := processMatcher .alpn e ap sig rest (off+4) ready
    exact ⟨t,pre.append run,mark,done⟩
  rw [if_neg t16]
  have skip : tag ∉ [43,10,51,13,16,57] := by simp [t43,t10,t51,t13,t16,tp]
  rw [List.append_nil,skipOffer skip]
  obtain ⟨t,run,done⟩ := ignoreExtension e z octets h read skip
  exact ⟨t,run,mark,done⟩

end Quic.OnClientHello.RISCV64
