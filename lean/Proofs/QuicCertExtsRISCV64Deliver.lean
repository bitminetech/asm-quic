import Proofs.QuicCertExtsBudget
import Proofs.QuicCertExtsRISCV64Answer
import Proofs.QuicCertExtsRISCV64Dispatch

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

def Answers (a : Invocation) (s : RAMMachine) (log : List Observation) (r : Result) : Prop :=
  ∃ t, Route engine .linuxRV a.b (children a.callee) log s t ∧ Answer a t r

theorem Answers.prefix {xs ys : List Observation} {r : Result}
    (h : Answers a t ys r) (pre : Route engine .linuxRV a.b (children a.callee) xs s t) :
    Answers a s (xs ++ ys) r := by
  obtain ⟨u,run,post⟩ := h
  exact ⟨u,pre.append run,post⟩

def refusal (b : Buffers) := (rejectLog b).map Observation.step

theorem refusalCost (b : Buffers) : cost (refusal b) = 3 := by rw [refusal,cost_steps];rfl

theorem refused (e : Loaded load a) (h : Live a s 562) : Answers a s (refusal a.b) reject := by
  obtain ⟨t,path,post⟩ := rejectPath e h
  exact ⟨t,.block path (rejectScope e),post⟩

def Continue (a : Invocation) (base : Nat) (body : Input) (pos : Nat) (more : Continuation) : Prop :=
  ∀ {t n st} {rows : Directory}, pos < n → Loop a t base body n st → Consistent st →
    rows.map Prod.snd = st.seen → Locations .linuxRV a.b (bytes a t) rows →
    Answers a t (more n st rows) (remaining st body n) ∧ cost (more n st rows) ≤ reserve body n

def deliverLog (b : Buffers) (base : Nat) (body : Input) (st : ScanState) (rows : Directory)
    (item oid : Der.Header) (ext : Extension) (more : Continuation) :=
  let d := targetAt b base body st item oid
  (insertLog b d).map Observation.step ++ dispatchLog b d (key ext) ext.critical ++
    if allowed ext then (againLog b).map Observation.step ++
      more item.stop (st.add (item.value body) ext) (rows ++ [(d.pos,key ext)])
    else refusal b

theorem deliver (e : Loaded load a) (l : Ledger .linuxRV a.b (original a) (bytes a s) a.input base body pos st rows)
    (h : Piece body pos item oid) (parsed : parseItem (item.value body) = some ext)
    (fresh : key ext ∉ st.seen) (c : Payload a s (targetAt a.b base body st item oid) ext)
    (ind : Continue a base body pos more) :
    let trace := deliverLog a.b base body st rows item oid ext more
    Answers a s trace (consume st body item) ∧
      cost trace + 2056*(item.stop-pos) + 3900 ≤ reserve body pos := by
  let d := targetAt a.b base body st item oid
  have r := h.recordable e.source l.scan parsed
  change Recordable a.b (original a) d ext at r
  obtain ⟨i,p,vals⟩ := c
  obtain ⟨u,write,put,posted⟩ := insert e (d := d) (start := d.stop-ext.value.size) p vals r.cap r.offset r.width
  obtain ⟨v,path,delta,ac,gate⟩ := dispatch e (d := d) (start := d.stop-ext.value.size) posted r.series r.length r.width r.bits
    r.start (by have := r.fit;omega) (by have := r.start;omega) (put.acc e.geometry l.scan.acc)
  have pre := Route.append (.block write (insertScope e r.cap)) path
  have header : cost ((insertLog a.b d).map Observation.step ++ dispatchLog a.b d (key ext) ext.critical) ≤ 81 := by
    rw [cost_append,cost_steps]
    have first : (insertLog a.b d).length ≤ 5 := by exact (show 3 ≤ 5 by decide)
    have := dispatchBound a.b d (key ext) ext.critical
    omega
  have pol := allowedKey ext
  unfold hostKey at pol
  rw [←pol] at gate
  simp only [deliverLog,consume_eq st body item h.size,parsed,fresh,false_or]
  by_cases ok : allowed ext = true
  · simp only [ok,if_true,Bool.true_eq_false,if_false,decisionPC] at gate ⊢
    obtain ⟨t,step,eq,ready⟩ := again e (d := d) (i := i) ⟨gate.ready,gate.limit⟩
    have next := l.next h parsed fresh r rfl rfl put delta ac
    rw [←eq] at next
    have loop : Loop a t base body item.stop (st.add (item.value body) ext) := by
      refine ⟨?_,next.scan⟩
      simp only [ScanState.add,List.length_append,List.length_singleton]
      exact ready
    have lo := (table_space h.small h.pick parsed l.scan.capacity).2.2.2
    obtain ⟨res,costed⟩ := ind (by omega) loop next.consistent next.keys next.locations
    refine ⟨(res.prefix (.block step (againScope e))).prefix pre,?_⟩
    simp only [cost_append,cost_steps] at header ⊢
    have last : (againLog a.b).length = 2 := rfl
    have := reserve_step (pos := pos) (by omega) h.span.2.1
    unfold d at header costed
    omega
  · have no := Bool.eq_false_iff.mpr ok
    simp only [no,Bool.false_eq_true,if_false,if_true,decisionPC] at gate ⊢
    refine ⟨(refused e gate.ready.active).prefix pre,?_⟩
    rw [cost_append,refusalCost]
    have := reserve_fail (pos := pos) h.span.2.1
    unfold d at header
    omega

end Quic.CertExts.RISCV64
