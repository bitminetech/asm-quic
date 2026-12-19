import Proofs.QuicTPReadGate
import Proofs.QuicTPReadTokenWords
import Proofs.QuicTPReadRestore

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt written wordWritten submem)
open Quic.Put24.Contract (Profile)

variable {p : Profile} {b : Buffers} {m orig s t : Bytes}
    {q : Pending} {slots : List (Nat × Address)} {j d : Nat}

def fieldAddr (b : Buffers) (d : Nat) := b.connection + BitVec.ofNat 64 d

def limitAt (l : Limits) : Nat → Nat
  | 0 => l.idle
  | 1 => l.udp
  | 2 => l.maxData
  | 3 => l.localStream
  | 4 => l.remoteStream
  | 5 => l.streams
  | 6 => l.exponent
  | 7 => l.delay
  | _ => l.cidLimit

theorem limitFacts (x : Bytes) (h : Staged q) (base : Nat) (hi : j < 9) :
    limitAt q.limits j < 2^64 ∧
    (base+8*j,BitVec.ofNat 64 (limitAt q.limits j)) ∈ limitSlots base q.limits ∧
    (resultWords (commit (state x) q))[j]? = some (limitAt q.limits j) := by
  have bounds := h.words
  unfold bounded at bounds
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    refine ⟨?_,by simp [limitAt,limitSlots],rfl⟩ <;> simp [limitAt] <;> omega

/-- The first j limits have been published. The private frame, including
    the staged reset token and saved registers, is still intact. -/
structure Publishing (p : Profile) (b : Buffers) (m orig s : Bytes)
    (q : Pending) (slots : List (Nat × Address)) (j : Nat) : Prop where
  prepared : LoopMemory p b m orig b.stop [] q slots
  scratch : ∀ v : Address, (b.scratch p).Contains v → s v.toNat = orig v.toNat
  record : ∀ i < extent, view s b.connection i =
    if 2040 ≤ i ∧ i < 2040 + 8*j then publish (view m b.connection) q i else view m b.connection i

theorem Publishing.start (h : LoopMemory p b m orig b.stop [] q slots) (g : Geometry p b) :
    Publishing p b m orig orig q slots 0 := by
  refine ⟨h,fun _ _ => rfl,?_⟩
  intro i hi
  rw [if_neg (by omega),h.record g i hi]

theorem written_record {w : Address} (g : Geometry p b) (fit : d+8 ≤ extent)
    (store : t = written s (fieldAddr b d) w) :
    (∀ v : Address, (b.scratch p).Contains v → t v.toNat = s v.toNat) ∧
    ∀ i, ¬ (d ≤ i ∧ i < d+8) → view t b.connection i = view s b.connection i := by
  have loc : (fieldAddr b d).toNat = b.connection.toNat + d := offset_nat g.record fit (by decide)
  constructor
  · intro v hit
    have miss : ¬ ((fieldAddr b d).toNat ≤ v.toNat ∧ v.toNat < (fieldAddr b d).toNat + 8) := by
      have away : ¬ (Region.mk (fieldAddr b d) 8).Contains v :=
        fun h => g.recordApart (r := b.stack p) (by simp) v (submem (g.connectionRead fit) h)
          (submem (Geometry.scratchStack _ _) hit)
      simp only [Region.Contains] at away
      omega
    simp only [store,written,Quic.HeapAlloc.Write.apply,if_neg miss]
  · intro i hi
    have no : ¬ ((fieldAddr b d).toNat ≤ b.connection.toNat+i ∧
        b.connection.toNat+i < (fieldAddr b d).toNat+8) := by omega
    simp only [view,store,written,Quic.HeapAlloc.Write.apply,if_neg no]

theorem Publishing.load (h : Publishing p b m orig s q slots j) (g : Geometry p b)
    {k : Nat} (hi : k < 9) :
    wordAt s (cell p b (stageOffset p+8*k)) = BitVec.ofNat 64 (limitAt q.limits k) := by
  have mem := List.mem_append_left slots (limitFacts m h.prepared.tracked.staged (stageOffset p) hi).2.1
  have keep := (Saved.mk h.prepared.words.value).keep
    (fun d v hw => by
      have pos := (h.prepared.words.aligned d v hw).2.1
      have loc := (h.prepared.words.aligned d v hw).1
      have top := g.child_nat
      have base := g.fp_nat
      have room : frame p + p.stack ≤ b.sp.toNat := g.below
      simp only [Quic.HeapFree.Registered.inside,Buffers.scratch,writable] at loc
      omega) g h.scratch
  exact keep.value _ _ mem

theorem Publishing.next (h : Publishing p b m orig s q slots j) (g : Geometry p b)
    (hi : j < 9)
    (store : t = written s (fieldAddr b (2040+8*j)) (BitVec.ofNat 64 (limitAt q.limits j))) :
    Publishing p b m orig t q slots (j+1) := by
  have fit : 2040 + 8*j + 8 ≤ extent := by unfold extent;omega
  obtain ⟨kept,away⟩ := written_record g fit store
  refine ⟨h.prepared,fun v hv => (kept v hv).trans (h.scratch v hv),?_⟩
  intro i bound
  by_cases hit : 2040+8*j ≤ i ∧ i < 2040+8*j+8
  · rw [if_pos (by omega)]
    let a := fieldAddr b (2040+8*j)
    have loc : a.toNat = b.connection.toNat + (2040+8*j) := offset_nat g.record fit (by decide)
    obtain ⟨small,_,entry⟩ := limitFacts (view m b.connection) h.prepared.tracked.staged 0 hi
    have read : readLE t a.toNat 8 = readLE (publish (view m b.connection) q) (2040+8*j) 8 := by
      rw [readback_word _ _ _ _ (by omega) small entry]
      have eq : wordAt t a = BitVec.ofNat 64 (limitAt q.limits j) := by rw [store];exact wordWritten _ _ _
      have bd : readLE t a.toNat 8 < 2^64 := Quic.StreamDropRx.readLE_bound _ _ _
      simpa only [wordAt,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bd,Nat.mod_eq_of_lt small] using congrArg BitVec.toNat eq
    have eq := Quic.OnOpenStream.sameBytes read (i-(2040+8*j)) (by omega)
    rw [loc,Nat.add_assoc,Nat.add_sub_of_le hit.1] at eq
    exact eq
  · rw [away i hit,h.record i bound]
    split <;> split <;> first | rfl | omega

end Quic.TPRead.Registered
