import Proofs.QuicTPReadLimit

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved)

inductive LimitSlot where
  | idle | udp | maxData | localStream | remoteStream | streams | exponent | delay | cidLimit
  deriving DecidableEq

namespace LimitSlot

def displacement : LimitSlot → Nat
  | .idle => 0
  | .udp => 8
  | .maxData => 16
  | .localStream => 24
  | .remoteStream => 32
  | .streams => 40
  | .exponent => 48
  | .delay => 56
  | .cidLimit => 64

def offset (j : LimitSlot) (p : Profile) := stageOffset p + j.displacement

def put (j : LimitSlot) (l : Limits) (value : Nat) : Limits :=
  match j with
  | .idle => {l with idle := value}
  | .udp => {l with udp := value}
  | .maxData => {l with maxData := value}
  | .localStream => {l with localStream := value}
  | .remoteStream => {l with remoteStream := value}
  | .streams => {l with streams := value}
  | .exponent => {l with exponent := value}
  | .delay => {l with delay := value}
  | .cidLimit => {l with cidLimit := value}

def get (j : LimitSlot) (l : Limits) : Nat :=
  match j with
  | .idle => l.idle
  | .udp => l.udp
  | .maxData => l.maxData
  | .localStream => l.localStream
  | .remoteStream => l.remoteStream
  | .streams => l.streams
  | .exponent => l.exponent
  | .delay => l.delay
  | .cidLimit => l.cidLimit

theorem bound (j : LimitSlot) : j.displacement ≤ 64 := by cases j <;> decide

theorem fit (j : LimitSlot) (p : Profile) : j.offset p + 8 ≤ frame p := by
  have := j.bound
  unfold offset
  have space : stageOffset p + 72 ≤ frame p := by cases p <;> decide
  omega

theorem align (j : LimitSlot) (p : Profile) : j.offset p % 8 = 0 := by
  have a : stageOffset p % 8 = 0 := by cases p <;> decide
  have b : j.displacement % 8 = 0 := by cases j <;> decide
  rw [offset,Nat.add_mod,a,b]

theorem apart {j k : LimitSlot} (p : Profile) (ne : k ≠ j) :
    j.offset p + 8 ≤ k.offset p ∨ k.offset p + 8 ≤ j.offset p := by
  have diff : j.displacement + 8 ≤ k.displacement ∨ k.displacement + 8 ≤ j.displacement := by
    cases k <;> cases j <;> first | contradiction | decide
  unfold offset
  omega

theorem getPut (j k : LimitSlot) (l : Limits) (v : Nat) :
    k.get (j.put l v) = if k = j then v else k.get l := by cases j <;> cases k <;> rfl

theorem boundedPut (j : LimitSlot) (l : Limits) (v : Nat) (ok : bounded l) (fit : v < 2^64) :
    bounded (j.put l v) := by cases j <;> simp only [bounded,put] at * <;> omega

theorem member (j : LimitSlot) (p : Profile) (l : Limits) :
    (j.offset p,BitVec.ofNat 64 (j.get l)) ∈ limitSlots (stageOffset p) l := by
  cases j <;> simp [get,offset,displacement,limitSlots]

theorem index {p : Profile} {l : Limits} {d : Nat} {w : Address}
    (mem : (d,w) ∈ limitSlots (stageOffset p) l) :
    ∃ j : LimitSlot, d = j.offset p ∧ w = BitVec.ofNat 64 (j.get l) := by
  simp [limitSlots] at mem
  rcases mem with h|h|h|h|h|h|h|h|h
  · exact ⟨.cidLimit,h.1,h.2⟩
  · exact ⟨.delay,h.1,h.2⟩
  · exact ⟨.exponent,h.1,h.2⟩
  · exact ⟨.streams,h.1,h.2⟩
  · exact ⟨.remoteStream,h.1,h.2⟩
  · exact ⟨.localStream,h.1,h.2⟩
  · exact ⟨.maxData,h.1,h.2⟩
  · exact ⟨.udp,h.1,h.2⟩
  · exact ⟨.idle,h.1,h.2⟩

end LimitSlot

variable {p : Profile} {b : Buffers} {m t u : Bytes} {cur : Address} {wire : Wire}
    {q : Pending} {slots : List (Nat × Address)} {value : Nat}

/-- A staged limit update must preserve the saved registers, other limits,
    optional token, input, and the entire caller connection. -/
theorem LoopMemory.writeLimit (h : LoopMemory p b m t cur wire q slots) (g : Geometry p b)
    (j : LimitSlot) (fit : value < 2^64)
    (apart : ∀ i ∈ slots.map Prod.fst, i+8 ≤ stageOffset p ∨ stageOffset p + 72 ≤ i)
    (store : u = written t (cell p b (j.offset p)) (BitVec.ofNat 64 value)) :
    LoopMemory p b m u cur wire {q with limits := j.put q.limits value} slots ∧
    ∀ i, i + 8 ≤ stageOffset p → wordAt u (cell p b i) = wordAt t (cell p b i) := by
  have pos : (cell p b (j.offset p)).toNat = (b.fp p).toNat + j.offset p :=
    offset_nat g.frameValid (j.fit p) (by decide)
  have bound : stageOffset p ≤ j.offset p ∧ j.offset p + 8 ≤ stageOffset p + 72 := by
    have := j.bound
    unfold LimitSlot.offset
    omega
  have preserve (i : Nat) (addr : (cell p b i).toNat = (b.fp p).toNat + i)
      (ne : j.offset p + 8 ≤ i ∨ i+8 ≤ j.offset p) :
      wordAt u (cell p b i) = wordAt t (cell p b i) := by
    rw [store,wordPreserved _ _ _ _ (by omega)]
  have tracked : Tracked {q with limits := j.put q.limits value} :=
    ⟨⟨j.boundedPut _ _ h.tracked.staged.words fit,h.tracked.staged.token⟩,
      h.tracked.unique,h.tracked.known,h.tracked.token⟩
  refine ⟨⟨tracked,⟨?_,?_,?_⟩,?_,h.unread⟩,?_⟩
  · intro v away
    have ok : Quic.HeapFree.Registered.inside (b.scratch p) (cell p b (j.offset p)) 8 :=
      g.frameWord (j.fit p) (by decide)
    have miss : ¬ ((cell p b (j.offset p)).toNat ≤ v.toNat ∧
        v.toNat < (cell p b (j.offset p)).toNat + 8) := by
      intro hit
      apply away
      unfold Quic.HeapFree.Registered.inside at ok
      unfold Region.Contains
      omega
    rw [store]
    simp only [written,Quic.HeapAlloc.Write.apply,miss,if_false,h.words.outside v away]
  · intro d w mem
    rcases List.mem_append.mp mem with limit|saved
    · obtain ⟨k,rfl,rfl⟩ := LimitSlot.index limit
      have old := List.mem_append_left slots (k.member p q.limits)
      change wordAt _ _ = BitVec.ofNat 64 (k.get (j.put q.limits value))
      rw [LimitSlot.getPut]
      split
      · rename_i eq
        subst k
        rw [store,wordWritten]
      · rename_i ne
        rw [preserve _ (h.words.aligned _ _ old).2.1 (LimitSlot.apart p ne),h.words.value _ _ old]
    · have old := List.mem_append_right (limitSlots (stageOffset p) q.limits) saved
      have := apart d (List.mem_map.mpr ⟨(d,w),saved,rfl⟩)
      rw [preserve _ (h.words.aligned _ _ old).2.1 (by omega),h.words.value _ _ old]
  · intro d w mem
    rcases List.mem_append.mp mem with limit|saved
    · obtain ⟨k,rfl,_⟩ := LimitSlot.index limit
      exact h.words.aligned _ _ (List.mem_append_left slots (k.member p q.limits))
    · exact h.words.aligned _ _ (List.mem_append_right _ saved)
  · intro bs tok
    rw [← h.token bs tok,store]
    unfold octets
    apply List.map_congr_left
    intro i _
    have far : ¬ ((cell p b (j.offset p)).toNat ≤ (b.stage p).toNat + 72 + i ∧
        (b.stage p).toNat + 72 + i < (cell p b (j.offset p)).toNat + 8) := by
      rw [g.stage_nat,pos];omega
    simp only [written,Quic.HeapAlloc.Write.apply,far,if_false]
  · intro i hi
    have size : stageOffset p ≤ frame p := by cases p <;> decide
    exact preserve i (offset_nat g.frameValid (d := i) (w := 8) (by change i+8 ≤ frame p;omega) (by decide)) (by omega)

end Quic.TPRead.Registered
