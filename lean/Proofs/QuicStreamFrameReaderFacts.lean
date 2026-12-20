import Proofs.QuicStreamFrameReaderArea

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamRead (metadata snapshot address)

def payloadBase (b : Buffers) (fit : representable b.q) :=
  address b.output (b.q.start + overhead b.q fit)

def payloadArea (b : Buffers) (fit : representable b.q) : Region :=
  ⟨payloadBase b fit,(plan b.q fit).count⟩

structure ReaderEffect (b : Buffers) (fit : representable b.q)
    (initial before after : Bytes) (status : Address) : Prop where
  code : status = (readerAnswer b fit initial).status.toBitVec
  copy : ∀ xs, readerAnswer b fit initial = .copied xs →
    snapshot (byteView after) (payloadBase b fit) (plan b.q fit).count = xs
  kept : ∀ v : Address, ¬ (payloadArea b fit).Contains v → after v.toNat = before v.toNat

def HeaderAgreement (b : Buffers) (m t : Bytes) (pub : Nat → Prop) :=
  ∀ i, visibleHeader b pub i →
    metadata (wordView m) b.arena i = metadata (wordView t) b.arena i

def ReaderReport {p : Profile} (model : StreamRead.Model p) (b : Buffers)
    (fit : representable b.q) (m : Bytes) (pub : Nat → Prop) (es : ReaderLog) :=
  ∃ d s t, model.entry d s ∧ model.run d s es t ∧
    model.key d s = readerKey p b fit ∧ model.publicHeader s = visibleHeader b pub ∧
    SameHeaders (readerKey p b fit) (metadata (model.word s) b.arena) (metadata (wordView m) b.arena)

variable {p : Profile} {model : StreamRead.Model p} {b : Buffers} {fit : representable b.q}
    {m t u : Bytes} {pub pub' : Nat → Prop} {es fs : ReaderLog}

theorem ReaderReport.same (verified : Equal (StreamRead.requirements model))
    (h : ReaderReport model b fit m pub es) (other : ReaderReport model b fit t pub' fs)
    (agree : HeaderAgreement b m t pub) : es = fs := by
  obtain ⟨d,s,final,entry,run,key,vis,left⟩ := h
  obtain ⟨d',s',final',entry',run',key',_,right⟩ := other
  apply verified.publicControlAndAddresses d s es final d' s' fs final' entry entry' run run'
  refine ⟨key.trans key'.symm,?_⟩
  rw [vis,key]
  intro i hi
  exact (left i hi.2).trans ((agree _ hi).trans (right i hi.2).symm)

structure ReaderFacts {p : Profile} (model : StreamRead.Model p) (b : Buffers)
    (fit : representable b.q) (m t u : Bytes) (pub : Nat → Prop)
    (d : Load p) (s final : model.State) (es : ReaderLog) : Prop where
  report : ReaderReport model b fit m pub es
  bounded : es.length ≤ StreamRead.workBound (readerKey p b fit)
  cert : readerCert p b es
  abi : model.abi d s final
  effect : ReaderEffect b fit m t u (model.status final)

theorem readerFacts (verified : Equal (StreamRead.requirements model))
    {d : Load p} {s final : model.State}
    (entry : model.entry d s) (run : model.run d s es final)
    (key : model.key d s = readerKey p b fit)
    (vis : model.publicHeader s = visibleHeader b pub)
    (g : Geometry p b) (reach : reachesReader b.q fit)
    (current : ∀ v : Address, v.toNat+8 ≤ 2^64 → model.word s v = wordView t v)
    (source : model.byte s = byteView t) (output : model.byte final = byteView u)
    {slots : List (Nat × Address)} (bank : Installed p b m t slots) :
    ReaderFacts model b fit m t u pub d s final es := by
  have bound : es.length ≤ StreamRead.workBound (model.key d s) :=
    verified.terminationAndBounds.2 d s es final entry run
  have safe : ∀ e ∈ es, StreamRead.Safe p (model.key d s) e :=
    (verified.memoryBounds d s es final entry run).2.2.2
  have disclosure : StreamRead.Disclosure model (model.key d s) s final :=
    verified.commitPropagation d s es final entry run
  rw [key] at bound safe disclosure
  refine ⟨⟨d,s,final,entry,run,key,vis,bank.headers g (fun _ _ => rfl) current⟩,
    bound,⟨fit,reach,bound,safe⟩,verified.callingConvention.2 d s es final entry run,?_⟩
  have result : StreamRead.result model (readerKey p b fit) s = readerAnswer b fit m := by
    rw [StreamRead.result,source]
    exact bank.originalPayload g current
  have dest : StreamRead.destination (readerKey p b fit) = payloadArea b fit :=
    if_pos (read_fits b.q fit reach.2.2.1)
  obtain ⟨status,copy,frame⟩ := disclosure
  unfold StreamRead.StatusAgrees at status
  unfold StreamRead.OutputAgrees at copy
  unfold StreamRead.MemoryFrame at frame
  rw [result] at status copy
  rw [dest,output] at copy frame
  rw [source] at frame
  exact ⟨status,copy,fun v miss => congrArg UInt8.ofBitVec (frame v miss)⟩

end Quic.StreamFrame.Registered
