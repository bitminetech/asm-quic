import Proofs.QuicCertExtsARM64Deliver

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls (Extension)

variable {body : Input} {base pos : Nat} {st : ScanState} {rows : Directory}
  {item oid : Der.Header} {ext : Extension} {more : Continuation}

def consumeLog (b : Buffers) (os : OS) (base : Nat) (body : Input) (st : ScanState) (rows : Directory)
    (item oid : Der.Header) (more : Continuation) :=
  afterLog b os (b.start+base+ item.start) (item.value body).content oid.stop ++
    match parseItem (item.value body) with
    | none => refusal b
    | some ext => deliverLog b os base body st rows item oid ext more

theorem valueStep (e : Loaded load a) (l : Ledger os.profile a.b (original a) (bytes s.mem) a.input base body pos st rows)
    (h : Piece body pos item oid) (ok : oidOK (selectKey item oid body) = true)
    (fresh : (selectKey item oid body).content.data.toList ∉ st.seen)
    (c : Lookup a s 392 (targetAt a.b base body st item oid))
    (ind : Continue a base body pos more) :
    let trace := consumeLog a.b os base body st rows item oid more
    Answers a s trace (consume st body item) ∧
      cost trace + 2056*(item.stop-pos) + 3700 ≤ reserve body pos := by
  have w := l.scan.bytes.value h.small h.pick
  have ptr := h.cursor a.b base st
  obtain ⟨t,path,res⟩ := afterRead e _ ok (p := oid.stop) c w ptr.2 ptr.1 h.size
    (next_bounds h.size h.take).2.2.2
  rw [←h.parse] at res
  have bound := afterBound a.b os (a.b.start+base+ item.start) (item.value body).content oid.stop
  simp only [consumeLog,cost_append]
  cases parsed : parseItem (item.value body) with
  | none =>
    rw [parsed] at res
    have eq : consume st body item = reject := by rw [consume_eq _ _ _ h.size,parsed]
    rw [eq]
    refine ⟨(refused e res).prefix path,?_⟩
    have := reserve_fail (pos := pos) h.span.2.1
    change _ + cost (refusal a.b) + _ + _ ≤ _
    rw [refusalCost];omega
  | some ext =>
    rw [parsed] at res
    obtain ⟨work,payload⟩ := res
    have keyFresh : key ext ∉ st.seen := by
      unfold key;rw [afterKey (h.parse.symm.trans parsed)];exact fresh
    obtain ⟨ans,paid⟩ := deliver e (l.work e.geometry work) h parsed keyFresh payload ind
    refine ⟨ans.prefix path,?_⟩
    dsimp only
    omega

end Quic.CertExts.ARM64
