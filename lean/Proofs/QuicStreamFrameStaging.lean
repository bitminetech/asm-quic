import Proofs.QuicStreamFrameStored

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem written)

structure Retained (p : Profile) (b : Buffers) (fit : representable b.q) (s : Bytes)
    (saved : List (Nat × Address)) : Prop where
  bank : Saved p b s saved
  bounds : ∀ d w, (d,w) ∈ saved → d+8 ≤ frame p
  safe : SavedOutside p saved
  count : wordAt s (localPtr p b 40) = lengthValue b.q fit
  fin : wordAt s (localPtr p b 56) = finWord (plan b.q fit).fin
  total : p.stack = 8 → wordAt s (localPtr p b 120) = frameSize b.q fit

structure Staging (p : Profile) (b : Buffers) (fit : representable b.q) (m s : Bytes)
    (saved : List (Nat × Address)) : Prop where
  ready : RecoveryReady p b fit m s
  keep : Retained p b fit s saved

structure RefPair (p : Profile) (b : Buffers) (fit : representable b.q) (t : Bytes) : Prop where
  header : wordAt t (localPtr p b 64) = (refValue b.q fit).header
  packed : wordAt t (localPtr p b 72) = (refValue b.q fit).offsetLength

variable {p : Profile} {b : Buffers} {fit : representable b.q} {m s t : Bytes}
    {saved xs : List (Nat × Address)} {d n x : Nat}

theorem Filling.stage (h : Filling p b fit m s saved xs (headerBytes b.q fit))
    (g : Geometry p b) (bound : ∀ d w, (d,w) ∈ saved → d+8 ≤ frame p)
    (count : (40,lengthValue b.q fit) ∈ xs)
    (fin : (56,finWord (plan b.q fit).fin) ∈ xs)
    (size : p.stack = 8 → (120,frameSize b.q fit) ∈ xs) :
    Staging p b fit m s saved := by
  obtain ⟨_,setup,_⟩ := h.scratch g
  exact ⟨h.recoveryReady g,h.restore g,bound,setup.safe,h.get g count,h.get g fin,
    fun cpu => h.get g (size cpu)⟩

theorem Retained.preserve (h : Retained p b fit s saved) (g : Geometry p b)
    (same : ∀ i, i+8 ≤ frame p → (i+8 ≤ bodyStart p+64 ∨ bodyStart p+80 ≤ i) →
      wordAt t (cell p b i) = wordAt s (cell p b i)) : Retained p b fit t saved := by
  refine ⟨⟨?_⟩,h.bounds,h.safe,?_,?_,?_⟩
  · intro i w mem
    have := h.safe i (List.mem_map_of_mem mem)
    exact (same i (h.bounds i w mem) (by omega)).trans (h.bank.value _ _ mem)
  · exact (same (bodyStart p+40) (by cases p <;> decide) (by omega)).trans h.count
  · exact (same (bodyStart p+56) (by cases p <;> decide) (by omega)).trans h.fin
  · intro cpu
    exact (same (bodyStart p+120) (by cases p <;> decide) (by omega)).trans (h.total cpu)

theorem Staging.store (h : Staging p b fit m s saved) (g : Geometry p b)
    (w : Stored s t (localPtr p b d) n x) (range : 64 ≤ d ∧ d+n ≤ 80) (pos : 0 < n) :
    Staging p b fit m t saved := by
  have hit : inside (b.scratch p) (localPtr p b d) n := g.frameWord (off := bodyStart p+d)
    (by cases p <;> simp only [bodyStart,frame] <;> omega) pos
  constructor
  · apply h.ready.preserve g
    intro v away
    apply w.kept
    unfold inside at hit
    unfold Region.Contains at away
    omega
  · apply h.keep.preserve g
    intro i hi disj
    apply sameWord (r := ⟨cell p b i,8⟩) (g.frameFit hi) (includes (Nat.le_refl 8))
    intro v hv
    apply w.kept
    have loc : (cell p b i).toNat = (b.fp p).toNat+i := offset_nat g.frameValid hi (by decide)
    simp only [Region.Contains,loc] at hv
    rw [localNat g (n := n) (by omega) pos]
    omega

theorem Staging.input (h : Staging p b fit m s saved) (g : Geometry p b)
    {prior : Word} (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v)
    {r : Region} (mem : r ∈ b.inputs) (valid : r.Valid) {v : Address} (hit : inside r v 8) :
    wordAt s v = prior v :=
  (sameWord valid hit (fun _ live => h.ready.wire.outside _ (g.protectedRead
    (List.mem_cons_of_mem _ mem) live))).trans (source v (subvalid valid hit)).symm

theorem Staging.generation (h : Staging p b fit m s saved) (g : Geometry p b)
    {prior : Word} (fields : Inputs b prior)
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v) :
    (wordAt s b.stream).setWidth 32 = b.q.generation.toBitVec := by
  have hit : inside b.slot b.stream 8 := includes (by change 8 ≤ 352;decide)
  rw [h.input g source (by simp [Buffers.inputs]) g.slot hit,fields.generation]

theorem Staging.slot (h : Staging p b fit m s saved) (g : Geometry p b)
    {prior : Word} (fields : Inputs b prior)
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v) :
    (wordAt s (b.request+24)).setWidth 32 = b.q.slot.toBitVec := by
  have hit : inside b.args (b.request+24) 8 := g.requestRead (d := 24) (by decide)
  rw [h.input g source (by simp [Buffers.inputs]) g.args hit,fields.slot]
  simp

theorem Staging.offset (h : Staging p b fit m s saved) (g : Geometry p b)
    {prior : Word} (fields : Inputs b prior)
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v) :
    wordAt s b.request = b.q.offset.toBitVec := by
  have hit : inside b.args b.request 8 := includes (by change 8 ≤ 64;decide)
  rw [h.input g source (by simp [Buffers.inputs]) g.args hit,fields.offset]

theorem refPair (g : Geometry p b)
    (head : Stored m s (localPtr p b 64) 8 (refValue b.q fit).header.toNat)
    (tail : Stored s t (localPtr p b 72) 8 (refValue b.q fit).offsetLength.toNat) :
    RefPair p b fit t := by
  refine ⟨Eq.trans ?_ head.asWord,tail.asWord⟩
  apply sameWord (r := ⟨localPtr p b 64,8⟩) (subvalid g.stack (g.localInside (off := 64)
    (by decide) (by decide))) (includes (Nat.le_refl 8))
  intro v hv
  apply tail.kept
  simp only [Region.Contains,localNat g (d := 64) (n := 8) (by decide) (by decide)] at hv
  rw [localNat g (n := 8) (by decide) (by decide)]
  omega

end Quic.StreamFrame.Registered
