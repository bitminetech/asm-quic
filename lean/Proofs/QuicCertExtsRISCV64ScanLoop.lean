import Proofs.QuicCertExtsRISCV64Handle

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

def scanSteps (b : Buffers) (base : Nat) (body : Input) : Nat → Continuation
  | 0 => fun _ _ _ => []
  | fuel+1 => fun pos st rows =>
    (loopEndLog b).map Observation.step ++
      if pos = body.size then endLog b st.result else
        handleLog b base body pos st rows (scanSteps b base body fuel)

theorem scanLoop (e : Loaded load a) (fuel : Nat) (enough : body.size - pos < fuel)
    (c : Loop a s base body pos st) (valid : Consistent st)
    (keys : rows.map Prod.snd = st.seen) (loc : Locations .linuxRV a.b (bytes a s) rows) :
    let trace := scanSteps a.b base body fuel pos st rows
    Answers a s trace (remaining st body pos) ∧ cost trace ≤ reserve body pos := by
  induction fuel generalizing pos st rows s with
  | zero => omega
  | succ fuel ih =>
    have size : (loopEndLog a.b).length ≤ 2 := by exact (show 1 ≤ 2 by decide)
    simp only [scanSteps,cost_append,cost_steps]
    by_cases eq : pos = body.size
    · simp only [if_pos eq]
      have := endBound a.b st.result
      exact ⟨atEnd e c eq,by unfold reserve;omega⟩
    · simp only [if_neg eq]
      have ind : Continue a base body pos (scanSteps a.b base body fuel) := by
        intro t n nextSt nextRows lt reco ok map after
        apply ih _ reco ok map after
        have := c.scan.position
        omega
      obtain ⟨u,test,ready,_,m⟩ := loopEnd e c.ready (pos = body.size) (c.scan.atEnd e.source)
      rw [if_neg eq] at ready
      have scan := c.scan
      rw [←m] at scan loc
      obtain ⟨ans,paid⟩ := handle e ⟨scan,valid,keys,loc⟩
        ⟨ready,scan,Nat.lt_of_le_of_ne scan.position eq⟩ ind
      exact ⟨ans.prefix (.block test (loopEndScope e)),by omega⟩

end Quic.CertExts.RISCV64
