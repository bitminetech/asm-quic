import Proofs.QuicCertExtsRISCV64Unique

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

def pickLog (b : Buffers) (base : Nat) (body : Input) (st : ScanState) (rows : Directory)
    (item : Der.Header) (more : Continuation) :=
  oidLog b (b.start+base+ item.start) (item.value body).content ++
    match next (item.value body).content 0 with
    | none => refusal b
    | some oid => if oid.tag = 6 then checkLog b base body st rows item oid more else refusal b

theorem pickStep (e : Loaded load a) (l : Ledger .linuxRV a.b (original a) (bytes a s) a.input base body pos st rows)
    (small : body.size ≤ 2048) (pick : next body pos = some item) (tag : item.tag = 0x30)
    (c : ItemEntry a s (a.b.start+base) st.seen.length item)
    (ind : Continue a base body pos more) :
    let trace := pickLog a.b base body st rows item more
    Answers a s trace (consume st body item) ∧ cost trace + 350 ≤ reserve body pos := by
  have size : (item.value body).content.size ≤ 2048 := by
    rw [(sizes small pick).2];have := next_bounds small pick;omega
  obtain ⟨t,path,both⟩ := oidRead e l.scan pick c
  have bound := oidBound a.b (a.b.start+base+ item.start) (item.value body).content
  have space : 5000 ≤ reserve body pos := by unfold reserve;omega
  simp only [pickLog,cost_append]
  generalize take : next (item.value body).content 0 = o at both ⊢
  obtain ⟨change,out⟩ := both
  cases o with
  | none =>
    have eq : consume st body item = reject := by
      have t : (item.value body).tag = 0x30 := tag
      rw [consume_eq _ _ _ size,parseItem,if_pos t,take];rfl
    simp only [eq,refusalCost]
    exact ⟨(refused e out).prefix path,by omega⟩
  | some oid =>
    have h : Piece body pos item oid := ⟨small,pick,tag,take⟩
    rw [OidResult] at out
    by_cases yes : oid.tag = 6
    · simp only [if_pos yes] at out ⊢
      obtain ⟨ans,paid⟩ := checkStep e (l.work e.geometry (change oid rfl)) h yes out ind
      exact ⟨ans.prefix path,by omega⟩
    · simp only [if_neg yes,h.wrongTag st yes,refusalCost] at out ⊢
      exact ⟨(refused e out).prefix path,by omega⟩

def handleLog (b : Buffers) (base : Nat) (body : Input) (pos : Nat) (st : ScanState)
    (rows : Directory) (more : Continuation) :=
  itemLog b (b.start+base) body pos ++
    match next body pos with
    | none => refusal b
    | some item => if item.tag = 0x30 then pickLog b base body st rows item more else refusal b

theorem handle (e : Loaded load a) (l : Ledger .linuxRV a.b (original a) (bytes a s) a.input base body pos st rows)
    (c : More a s base body pos st) (ind : Continue a base body pos more) :
    let trace := handleLog a.b base body pos st rows more
    Answers a s trace (remaining st body pos) ∧ cost trace + 200 ≤ reserve body pos := by
  have small : body.size ≤ 2048 := by have := l.scan.fits;have := e.source.limit;omega
  obtain ⟨t,path,both⟩ := itemRead e c
  have bound := itemBound a.b (a.b.start+base) pos body
  have space : 5000 ≤ reserve body pos := by unfold reserve;omega
  simp only [handleLog,cost_append,remaining_step st body pos small c.inside]
  generalize pick : next body pos = o at both ⊢
  obtain ⟨change,out⟩ := both
  cases o with
  | none =>
    simp only [refusalCost]
    exact ⟨(refused e out).prefix path,by omega⟩
  | some item =>
    rw [ItemResult] at out
    by_cases tag : item.tag = 0x30
    · simp only [if_pos tag] at out ⊢
      obtain ⟨ans,paid⟩ := pickStep e (l.work e.geometry (change item rfl)) small pick tag out ind
      exact ⟨ans.prefix path,by omega⟩
    · have size : (item.value body).content.size ≤ 2048 := by
        rw [(sizes small pick).2];have := next_bounds small pick;omega
      have eq : consume st body item = reject := by
        have t : (item.value body).tag ≠ 0x30 := tag
        rw [consume_eq _ _ _ size,parseItem,if_neg t]
      simp only [if_neg tag,eq,refusalCost] at out ⊢
      exact ⟨(refused e out).prefix path,by omega⟩

end Quic.CertExts.RISCV64
