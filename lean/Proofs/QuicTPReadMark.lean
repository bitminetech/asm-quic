import Proofs.QuicTPReadTemporary
import Proofs.QuicTPReadSpan

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (wordAt written wordPreserved)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {cur : Address} {wire : Wire}
    {q q' : Pending} {slots extra : List (Nat × Address)} {old fresh : Address}

theorem LoopMemory.select (h : LoopMemory p b m t cur wire q slots)
    (sub : extra ⊆ slots) : LoopMemory p b m t cur wire q extra := by
  have take : limitSlots (stageOffset p) q.limits ++ extra ⊆
      limitSlots (stageOffset p) q.limits ++ slots := by
    intro x hx
    exact List.mem_append.mpr ((List.mem_append.mp hx).imp id (@sub _))
  exact ⟨h.tracked,⟨h.words.outside,fun d v mem => h.words.value d v (take mem),
    fun d v mem => h.words.aligned d v (take mem)⟩,h.token,h.unread⟩

theorem LoopMemory.mark (h : LoopMemory p b m t cur wire q ((0,old)::slots))
    (g : Geometry p b) (apart : ∀ d ∈ slots.map Prod.fst, 8 ≤ d)
    (store : u = written t (cell p b 0) fresh) :
    LoopMemory p b m u cur wire q ((0,fresh)::slots) ∧
    ∀ d, 8 ≤ d → d + 8 ≤ frame p → wordAt u (cell p b d) = wordAt t (cell p b d) := by
  have prior : LoopMemory p b m t cur wire q slots := h.select (by simp)
  have fit : 0 + 8 ≤ stageOffset p := by cases p <;> decide
  obtain ⟨next,word⟩ := prior.spill g fit (by decide) (fun d hd => .inl (apart _ hd)) store
  have oldmem : (0,old) ∈ limitSlots (stageOffset p) q.limits ++ (0,old)::slots :=
    List.mem_append_right _ List.mem_cons_self
  refine ⟨⟨next.tracked,⟨next.words.outside,?_,?_⟩,next.token,next.unread⟩,?_⟩
  · intro d v mem
    rcases List.mem_append.mp mem with limit|other
    · exact next.words.value _ _ (List.mem_append_left _ limit)
    rcases List.mem_cons.mp other with eq|saved
    · cases eq;exact word
    · exact next.words.value _ _ (List.mem_append_right _ saved)
  · intro d v mem
    rcases List.mem_append.mp mem with limit|other
    · exact next.words.aligned _ _ (List.mem_append_left _ limit)
    rcases List.mem_cons.mp other with eq|saved
    · cases eq;exact h.words.aligned _ _ oldmem
    · exact next.words.aligned _ _ (List.mem_append_right _ saved)
  · intro d lo hi
    have atD : (cell p b d).toNat = (b.fp p).toNat + d := offset_nat g.frameValid hi (by decide)
    rw [store,wordPreserved _ _ _ _ (by rw [atD];left;simp [cell];omega)]

theorem LoopMemory.acceptUnchanged (h : LoopMemory p b m t cur wire q slots)
    {c : Context} {id : Nat} {value : Wire} (ok : accept c q id value = some q')
    (limits : q'.limits = q.limits) (token : q'.token = q.token) :
    LoopMemory p b m t cur wire q' slots := by
  refine ⟨(h.tracked.advance c id value ok).1,?_,?_,h.unread⟩
  · rw [limits];exact h.words
  · rw [token];exact h.token

theorem rejected_duplicate (c : Context) (q : Pending) (id : Nat) (value : Wire)
    (known : id ≤ 16) (seen : id ∈ q.seen) : accept c q id value = none := by
  simp [accept,Nat.not_lt.mpr known,seen,guard]

end Quic.TPRead.Registered
