import Proofs.QuicOnClientHelloARM64VisitLog

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Arm64
variable {q : Offers} {mark cur : Address} {payload xs : Wire}

open Quic.Put24.Contract (Profile)
open Quic.OnEE (extension malformed)

theorem visitExtension (e : Loaded l a) (room : a.b.lengthRoom)
    (z : DecoderImage a) (y : Octet.DecoderImage a) (ap : ProtocolImage a) (sig : SignatureImage a)
    (rest : Children Arm64.State) {off tag : Nat} {wire : Wire}
    (h : LoopAt a s 660 cur wire q mark)
    (pos : cur = a.b.start + BitVec.ofNat 64 off) (fit : ShareFits off q.share)
    (read : extension wire = some (tag,payload,xs)) :
    ∃ t, Route engine os.profile a.b (matcherChildren a rest)
      (visitLog os.profile a.b cur off q tag payload rest.Log) s t ∧
      ∃ ptr, Inner.Offered a t (endOf (cur+4) payload) xs ptr (offer q tag (off+4) payload) := by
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

end Quic.OnClientHello.ARM64
