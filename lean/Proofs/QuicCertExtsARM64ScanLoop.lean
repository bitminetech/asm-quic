import Proofs.QuicCertExtsARM64Handle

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

def scanSteps (b : Buffers) (os : OS) (base : Nat) (body : Input) : Nat → Continuation
  | 0 => fun _ _ _ => []
  | fuel+1 => fun pos st rows =>
    (loopEndLog b).map Observation.step ++
      if pos = body.size then endLog b os st.result else
        handleLog b os base body pos st rows (scanSteps b os base body fuel)

theorem scanLoop (e : Loaded load a) (fuel : Nat) (enough : body.size - pos < fuel)
    (c : Loop a s base body pos st) (valid : Consistent st)
    (keys : rows.map Prod.snd = st.seen) (loc : Locations os.profile a.b (bytes s.mem) rows) :
    let trace := scanSteps a.b os base body fuel pos st rows
    Answers a s trace (remaining st body pos) ∧ cost trace ≤ reserve body pos := by
  induction fuel generalizing pos st rows s with
  | zero => omega
  | succ fuel ih =>
    have size : (loopEndLog a.b).length ≤ 2 := by exact (show 2 ≤ 2 by decide)
    simp only [scanSteps,cost_append,cost_steps]
    by_cases eq : pos = body.size
    · simp only [if_pos eq]
      have := endBound a.b os st.result
      exact ⟨atEnd e c eq,by unfold reserve;omega⟩
    · simp only [if_neg eq]
      have ind : Continue a base body pos (scanSteps a.b os base body fuel) := by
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

end Quic.CertExts.ARM64
