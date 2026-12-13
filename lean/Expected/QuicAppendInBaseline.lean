import Expected.QuicAppendInLinked
import Reference.QuicAppendIn

namespace Quic.AppendIn

open Quic.Baseline Quic.TlsAppend
open Quic.Put24.Contract (Profile Load AllowsConcurrent)

structure Invocation (p : Profile) where
  wrapper : Load p
  leaf : Load p
  wrapperEntry : wrapper.linkedEntry = linkedWrapper p
  leafEntry : leaf.linkedEntry = linkedLeaf p
  incoming : wrapper.linkedCall ∈ incomingCalls p
  sameCall : leaf.linkedCall = wrapper.linkedCall
  sameSlide : leaf.slide = wrapper.slide

structure Target (p : Profile) where
  leaf : Model p
  ready : Invocation p → leaf.State → Prop
  fetched : Invocation p → leaf.State → Access → leaf.State → Prop

def headRegion {p : Profile} (i : Invocation p) : Region :=
  ⟨i.wrapper.actualEntry, tailLength p⟩

def headEvent {p : Profile} (i : Invocation p) : Access :=
  ⟨i.wrapper.actualEntry, tailLength p, none, none⟩

def Safe {p : Profile} (m : Target p) (i : Invocation p) (s : m.leaf.State)
    (e : Access) : Prop :=
  (e = headEvent i ∧ 0 < e.width ∧ Within (headRegion i) e.pc e.width) ∨
    m.leaf.permitsAccess (m.leaf.key i.leaf s) e

def Ordinary {p : Profile} (m : Target p) (i : Invocation p) (e : Access) : Prop :=
  e = headEvent i ∨ m.leaf.ordinary i.leaf.actualEntry e

def inResult {p : Profile} (m : Target p) (i : Invocation p) (s : m.leaf.State) :=
  let k := m.leaf.key i.leaf s
  let raw := snapshot (m.leaf.byte s) k.src k.count
  Quic.AppendIn.reference k.used (snapshot (m.leaf.byte s) (atOffset k.state 8) capacity)
    (raw.take headerSize) (raw.drop headerSize)

def Status {p : Profile} (m : Target p) (i : Invocation p) (s t : m.leaf.State) : Prop :=
  m.leaf.status t = BitVec.ofNat 64 (inResult m i s).1

def Output {p : Profile} (m : Target p) (i : Invocation p) (s t : m.leaf.State) : Prop :=
  let k := m.leaf.key i.leaf s
  m.leaf.word t k.state = BitVec.ofNat 64 (inResult m i s).2.1 ∧
    snapshot (m.leaf.byte t) (atOffset k.state 8) capacity = (inResult m i s).2.2

def Disclosure {p : Profile} (m : Target p) (i : Invocation p) (s t : m.leaf.State) : Prop :=
  Status m i s t ∧ Output m i s t ∧ Frame m.leaf (m.leaf.key i.leaf s) s t

structure Entry {p : Profile} (m : Target p) (i : Invocation p) (s : m.leaf.State) : Prop where
  ready : m.ready i s
  framing : headerSize ≤ (m.leaf.key i.leaf s).count
  code : (headRegion i).Valid
  separate : (stateRegion (m.leaf.key i.leaf s)).Disjoint (headRegion i)
  resume : ¬ (headRegion i).Contains (continuation i.leaf)
  borrowed : ∀ r ∈ m.leaf.outside s, AllowsConcurrent (headRegion i) r.1 false r.2

def Run {p : Profile} (m : Target p) (i : Invocation p) (s : m.leaf.State)
    (es : List Access) (t : m.leaf.State) : Prop :=
  ∃ e q rest, m.fetched i s e q ∧ m.leaf.run i.leaf q rest t ∧ es = e :: rest

def Across {p : Profile} (m : Target p)
    (P : Invocation p → m.leaf.State → List Access → m.leaf.State → Prop) : Prop :=
  ∀ i s es t, Entry m i s → Run m i s es t → P i s es t

def publicKey {p : Profile} (m : Target p) (i : Invocation p) (s : m.leaf.State) :=
  (i.wrapper.actualEntry, m.leaf.key i.leaf s)

def Paired {p : Profile} (m : Target p) (P : List Access → List Access → Prop) : Prop :=
  ∀ i j s u es fs t v, Entry m i s → Entry m j u → Run m i s es t → Run m j u fs v →
    publicKey m i s = publicKey m j u → P es fs

def Calls {p : Profile} (m : Target p) : Prop :=
  Across m fun i s es _ =>
    (∀ e q, m.fetched i s e q → m.leaf.entry i.leaf q) ∧
      ∀ e ∈ es, Ordinary m i e

def requirements {p : Profile} (m : Target p) : Requirements :=
  Quic.Put24.Contract.requirements {
    image := tailBytes p ++ m.leaf.image
    loading := Quic.Put24.Contract.LoadPreserved p
    status := Across m fun i s _ t => Status m i s t
    capacity := Across m fun i s _ t =>
      let k := m.leaf.key i.leaf s
      fits k.used k.count → m.leaf.status t = 0
    output := EthLibAgrees ∧ Across m fun i s _ t => Output m i s t
    independence := Across m fun i s _ t =>
      let k := m.leaf.key i.leaf s
      fits k.used k.count → ∀ j < k.count,
        m.leaf.byte t (atOffset (dst k) j) = m.leaf.byte s (atOffset k.src j)
    rollback := Across m fun _ s _ t => Rollback m.leaf s t
    commits := Across m fun i s _ t => Disclosure m i s t ∧ Rollback m.leaf s t
    footprint := Across m fun i s es t =>
      m.leaf.admitsBorrows (m.leaf.key i.leaf s) (m.leaf.outside s) ∧
      (∀ r ∈ m.leaf.outside s, AllowsConcurrent (headRegion i) r.1 false r.2) ∧
      Frame m.leaf (m.leaf.key i.leaf s) s t ∧ ∀ e ∈ es, Safe m i s e
    abi := Across m fun i s _ t => m.leaf.abi i.leaf s t
    execution := (∀ i s, Entry m i s → ∃ es t, Run m i s es t) ∧
      Across m fun i s es _ => es.length ≤ 1 + m.leaf.stepsBound (m.leaf.key i.leaf s).count
    trace := Paired m Eq
    disclosure := Across m fun i s _ t => Disclosure m i s t
    timing := ∀ (charge : Access → Nat), Paired m fun es fs => (es.map charge).sum = (fs.map charge).sum
    interaction := Calls m }

end Quic.AppendIn
