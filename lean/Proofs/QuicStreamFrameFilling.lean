import Proofs.QuicStreamFramePlaced

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.StreamRead (address)

def tag (q : Request) (fit : representable q) : UInt8 :=
  if (plan q fit).fin then 15 else 14

def beforeField (q : Request) (fit : representable q) : Field → List UInt8
  | .streamID => [tag q fit]
  | .streamOffset => [tag q fit] ++ Field.streamID.encoded q fit

def beforePair (q : Request) (fit : representable q) :=
  beforeField q fit .streamOffset ++ Field.streamOffset.encoded q fit

def headerBytes (q : Request) (fit : representable q) := header q fit (plan q fit)

theorem headerParts (q : Request) (fit : representable q) :
    headerBytes q fit = beforePair q fit ++ lengthBytes q fit := rfl

theorem pairSpace (q : Request) (fit : representable q) :
    (beforePair q fit).length + 2 = overhead q fit := by
  have len := header_length q fit (plan q fit)
  change (headerBytes q fit).length = _ at len
  rw [headerParts,List.length_append] at len
  exact len

theorem fieldSpace (q : Request) (fit : representable q) (j : Field) :
    (beforeField q fit j).length + (j.encoded q fit).length ≤ overhead q fit := by
  have := pairSpace q fit
  simp only [beforePair,beforeField,List.length_append] at this
  cases j <;> simp only [beforeField,List.length_append] <;> omega

structure Filling (p : Profile) (b : Buffers) (fit : representable b.q)
    (m t : Bytes) (saved slots : List (Nat × Address)) (xs : List UInt8) : Prop where
  reach : reachesReader b.q fit
  space : xs.length ≤ overhead b.q fit
  progress : ∃ prior read, Setup p b fit m prior saved slots ∧ LengthPair p b fit prior ∧
    ReaderEffect b fit m prior read 0 ∧ Placed read t b.cursor xs

variable {m t u : Bytes} {saved slots : List (Nat × Address)} {xs ys : List UInt8}
    {p : Profile} {b : Buffers} {fit : representable b.q} {i : Nat} {w : Address}

theorem Filling.start {prior : Bytes} (reach : reachesReader b.q fit)
    (setup : Setup p b fit m prior saved slots) (pair : LengthPair p b fit prior)
    (read : ReaderEffect b fit m prior t 0) : Filling p b fit m t saved slots [] :=
  ⟨reach,Nat.zero_le _,prior,t,setup,pair,read,Placed.nil _ _⟩

theorem Filling.append (h : Filling p b fit m t saved slots xs) (g : Geometry p b)
    (room : xs.length + ys.length ≤ overhead b.q fit)
    (next : Placed t u (address b.cursor xs.length) ys) :
    Filling p b fit m u saved slots (xs ++ ys) := by
  obtain ⟨prior,read,setup,pair,ok,done⟩ := h.progress
  have := (g.cursorSite h.reach).2
  exact ⟨h.reach,by rw [List.length_append];exact room,prior,read,setup,pair,ok,
    done.append next (by omega)⟩

theorem Filling.scratch (h : Filling p b fit m t saved slots xs) (g : Geometry p b) :
    ∃ prior, Setup p b fit m prior saved slots ∧ LengthPair p b fit prior ∧
      ∀ v : Address, (b.scratch p).Contains v → t v.toNat = prior v.toNat := by
  obtain ⟨prior,read,setup,pair,ok,done⟩ := h.progress
  refine ⟨prior,setup,pair,?_⟩
  intro v hv
  have away : ¬ b.wire.Contains v := fun hit =>
    g.wireStack v hit (submem (Geometry.scratchStack _ _) hv)
  exact (done.outside g h.reach h.space v away).trans (ok.scratch g h.reach v hv)

theorem Filling.restore (h : Filling p b fit m t saved slots xs) (g : Geometry p b) :
    Saved p b t saved := by
  obtain ⟨prior,setup,_,same⟩ := h.scratch g
  exact ⟨fun d v mem => (sameWord g.scratch (setup.original.aligned _ _ mem).1 same).trans
    (setup.original.value d v mem)⟩

theorem Filling.get (h : Filling p b fit m t saved slots xs) (g : Geometry p b)
    (mem : (i,w) ∈ slots) : wordAt t (localPtr p b i) = w := by
  obtain ⟨prior,setup,_,same⟩ := h.scratch g
  have live : (bodyStart p+i,w) ∈ localWords p slots saved :=
    List.mem_append.mpr (.inl (List.mem_map_of_mem mem))
  exact (sameWord g.scratch (setup.bank.aligned _ _ live).1 same).trans (setup.get mem)

theorem Filling.field (h : Filling p b fit m t saved slots xs) (g : Geometry p b) (j : Field) :
    Encoded p b fit j t := by
  obtain ⟨prior,setup,_,same⟩ := h.scratch g
  have enc : Encoded p b fit j prior := by cases j;exact setup.id;exact setup.offset
  exact enc.preserve g (fun v hit => same v (submem (j.outArea g) hit))

theorem Filling.pair (h : Filling p b fit m t saved slots xs) (g : Geometry p b) :
    LengthPair p b fit t := by
  obtain ⟨prior,_,pair,same⟩ := h.scratch g
  have eq (j : Nat) (hj : j < 8) :=
    same _ (offset_in g.scratch (lengthOutput g) hj)
  have lo := eq 0 (by decide)
  simp at lo
  erw [LengthPair,lo,eq 1 (by decide)]
  exact pair

theorem Filling.untouched (h : Filling p b fit m t saved slots xs) (g : Geometry p b)
    (v : Address) (away : ¬ b.wire.Contains v) (stable : ¬ (b.scratch p).Contains v) :
    t v.toNat = m v.toNat := by
  obtain ⟨prior,read,setup,_,ok,done⟩ := h.progress
  exact (done.outside g h.reach h.space v away).trans
    ((ok.notWritten g h.reach v away).trans (setup.bank.outside v stable))

theorem Filling.requestWords (h : Filling p b fit m t saved slots xs) (g : Geometry p b)
    {prior : Word} (fields : Inputs b prior)
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v) :
    RequestWords b t := by
  have eq (d : Nat) (fit : d+8 ≤ 64) :
      wordAt t (b.request+BitVec.ofNat 64 d) = wordAt m (b.request+BitVec.ofNat 64 d) := by
    apply sameWord g.args (g.requestRead fit)
    intro v hit
    have safe := g.protectedRead (by simp [Buffers.inputs]) hit
    exact h.untouched g v safe.2.1 safe.2.2.2
  have init := (Installed.start p b m).requestWords g fields source
  exact ⟨(eq 48 (by decide)).trans init.room,(eq 56 (by decide)).trans init.start,
    (eq 8 (by decide)).trans init.fin,(eq 16 (by decide)).trans init.count,init.bounded⟩

end Quic.StreamFrame.Registered
