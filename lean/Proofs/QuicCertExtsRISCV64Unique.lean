import Proofs.QuicCertExtsRejected
import Proofs.QuicCertExtsRISCV64Consume

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



open EthLib.Serialization
open EthLib.Networking.Libp2p.Tls (Extension)

variable {body : Input} {base pos : Nat} {st : ScanState} {rows : Directory}
  {item oid : Der.Header} {ext : Extension} {more : Continuation}

def uniqueLog (b : Buffers) (base : Nat) (body : Input) (st : ScanState) (rows : Directory)
    (item oid : Der.Header) (more : Continuation) :=
  let d := targetAt b base body st item oid
  let ys := (selectKey item oid body).content.data.toList
  (searchLog b d ys rows).map Observation.step ++
    if ys ∈ st.seen then refusal b else consumeLog b base body st rows item oid more

theorem uniqueStep (e : Loaded load a) (l : Ledger .linuxRV a.b (original a) (bytes a s) a.input base body pos st rows)
    (h : Piece body pos item oid) (ok : oidOK (selectKey item oid body) = true)
    (c : let d := targetAt a.b base body st item oid
         Scanned a s d.pos d.width d.stop d.count d.suffix)
    (ind : Continue a base body pos more) :
    let trace := uniqueLog a.b base body st rows item oid more
    Answers a s trace (consume st body item) ∧
      cost trace + 12*(item.stop-pos) + 450 ≤ reserve body pos := by
  let d := targetAt a.b base body st item oid
  let ys := (selectKey item oid body).content.data.toList
  have len : ys.length = d.width := Array.length_toList
  have lim : d.width ≤ item.stop-pos := h.span.1
  have cap := l.cap h.small
  have fit : d.width ≤ 2048 := by have := h.span;have := h.small;omega
  obtain ⟨t,path,scope,w,out⟩ := search e (d := d) c l.scan.table l.locations l.keys
    (h.window l.scan).series len rfl cap fit
  have head := Route.block (c := children a.callee) path scope
  have bound := searchBound a.b d ys rows (by rw [l.length];exact cap)
  change (if ys ∈ st.seen then Live a t 562 else Lookup a t 302 d) at out
  simp only [uniqueLog,cost_append,cost_steps]
  unfold d ys at *
  by_cases dup : (selectKey item oid body).content.data.toList ∈ st.seen
  · rw [if_pos dup] at out
    simp only [if_pos dup,h.duplicate st dup,refusalCost]
    have := reserve_fail (pos := pos) h.span.2.1
    exact ⟨(refused e out).prefix head,by omega⟩
  · rw [if_neg dup] at out
    simp only [if_neg dup]
    obtain ⟨ans,paid⟩ := valueStep e (l.work e.geometry w) h ok dup out ind
    exact ⟨ans.prefix head,by omega⟩

def checkLog (b : Buffers) (base : Nat) (body : Input) (st : ScanState) (rows : Directory)
    (item oid : Der.Header) (more : Continuation) :=
  let o := selectKey item oid body
  (keyLog b (b.start+base+ item.start+oid.start) o.content).map Observation.step ++
    if oidOK o then uniqueLog b base body st rows item oid more else refusal b

theorem checkStep (e : Loaded load a) (l : Ledger .linuxRV a.b (original a) (bytes a s) a.input base body pos st rows)
    (h : Piece body pos item oid) (tag : oid.tag = 6)
    (c : OidEntry a s (a.b.start+base) st.seen.length item oid)
    (ind : Continue a base body pos more) :
    let trace := checkLog a.b base body st rows item oid more
    Answers a s trace (consume st body item) ∧ cost trace + 430 ≤ reserve body pos := by
  obtain ⟨t,path,scope,w,out⟩ := checkOID e c (l.scan.bytes.value h.small h.pick) h.size h.take tag
  have head := Route.block (c := children a.callee) path scope
  have bound := keyBound a.b (a.b.start+base+ item.start+oid.start) (selectKey item oid body).content
  have lim := h.span.1
  simp only [checkLog,cost_append,cost_steps]
  by_cases ok : oidOK (selectKey item oid body) = true
  · rw [if_pos ok]
    unfold selectKey at ok
    rw [if_pos ok] at out
    obtain ⟨ans,paid⟩ := uniqueStep e (l.work e.geometry w) h ok out ind
    exact ⟨ans.prefix head,by omega⟩
  · rw [if_neg ok,h.invalid st ok,refusalCost]
    unfold selectKey at ok
    rw [if_neg ok] at out
    have := reserve_fail (pos := pos) h.span.2.1
    exact ⟨(refused e out).prefix head,by omega⟩

end Quic.CertExts.RISCV64
