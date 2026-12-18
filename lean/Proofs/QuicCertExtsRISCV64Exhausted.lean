import Proofs.QuicCertExtsRISCV64End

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



def endLog (b : Buffers)  (r : Result) :=
  ((resultLog b ++ presentLog b) ++ (if r.found then markLog b else rejectLog b)).map Observation.step

theorem endBound (b : Buffers)  (r : Result) :
    cost (endLog b r) ≤ 7 := by
  rw [endLog,cost_steps]
  split <;> first | exact (by change 5 ≤ 7;decide) | exact (by change 6 ≤ 7;decide)

theorem endScan (e : Loaded load a) {r : Result} (h : Live a s 552)
    (result : Accumulator .linuxRV a.b (bytes a s) r) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (endLog a.b r) s t ∧
      Answer a t (if r.found then r else reject) := by
  obtain ⟨u,load,c⟩ := readResult e h result
  obtain ⟨v,test,after⟩ := checkPresence e c
  have path := load.append test
  have scope := (resultScope e).append (presentScope e)
  unfold endLog
  by_cases found : r.found = true
  · rw [if_pos found,if_pos found]
    rw [if_neg (result.present.mpr found)] at after
    obtain ⟨t,flag,answer⟩ := markFound e after found
    exact ⟨t,.block (path.append flag) (scope.append (markScope e)),answer⟩
  · rw [if_neg found,if_neg found]
    have none : lo r = 0 := Classical.byContradiction (fun nz => found (result.present.mp nz))
    rw [if_pos none] at after
    obtain ⟨t,rejectPath',answer⟩ := rejectPath e after.live
    exact ⟨t,.block (path.append rejectPath') (scope.append (rejectScope e)),answer⟩

structure More (a : Invocation) (s : RAMMachine) (base : Nat) (body : Input) (pos : Nat) (st : ScanState) : Prop where
  ready : Ready a s (prepOffset .item 0) (a.b.start + base + pos) st.seen.length
  scan : Scan .linuxRV a.b (original a) (bytes a s) a.input base body pos st
  inside : pos < body.size

variable {base pos : Nat} {body : Input} {st : ScanState}

theorem atEnd (e : Loaded load a) (h : Loop a s base body pos st) (eq : pos = body.size) :
    ∃ t, Route engine .linuxRV a.b (children a.callee)
      ((loopEndLog a.b).map Observation.step ++ endLog a.b st.result) s t ∧
      Answer a t (remaining st body pos) := by
  obtain ⟨u,test,ready,_,mem⟩ := loopEnd e h.ready (pos = body.size) (h.scan.atEnd e.source)
  rw [if_pos eq] at ready
  have found := h.scan.acc
  rw [←mem] at found
  obtain ⟨t,path,answer⟩ := endScan e ready.active found
  rw [eq,remaining_end]
  exact ⟨t,.append (.block test (loopEndScope e)) path,answer⟩

theorem more (e : Loaded load a) (h : Loop a s base body pos st) (ne : pos ≠ body.size) :
    ∃ t, Route engine .linuxRV a.b (children a.callee)
      ((loopEndLog a.b).map Observation.step) s t ∧ More a t base body pos st := by
  obtain ⟨t,test,ready,_,mem⟩ := loopEnd e h.ready (pos = body.size) (h.scan.atEnd e.source)
  rw [if_neg ne] at ready
  refine ⟨t,.block test (loopEndScope e),ready,?_,Nat.lt_of_le_of_ne h.scan.position ne⟩
  rw [mem];exact h.scan

end Quic.CertExts.RISCV64
