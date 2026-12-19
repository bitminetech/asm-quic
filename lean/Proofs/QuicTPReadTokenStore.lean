import Proofs.QuicTPReadToken

namespace Quic.TPRead.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.HeapAlloc.Registered (offset_nat)

def TokenChange (p : Profile) (b : Buffers) (s t : Bytes) : Prop :=
  ∀ x : Address, ¬ (Region.mk (tokenBase p b) 16).Contains x → t x.toNat = s x.toNat

def TokenFree (p : Profile) (slots : List (Nat × Address)) :=
  ∀ i ∈ slots.map Prod.fst, i+8 ≤ stageOffset p + 72 ∨ stageOffset p + 88 ≤ i

variable {p : Profile} {b : Buffers} {m s t u : Bytes} {cur : Address} {wire v : Wire}
    {q : Pending} {slots : List (Nat × Address)}

theorem TokenFree.limits (h : TokenFree p slots) (l : Limits) :
    TokenFree p (limitSlots (stageOffset p) l ++ slots) := by
  intro d hd
  rw [List.map_append] at hd
  rcases List.mem_append.mp hd with front|back
  · left
    simp [limitSlots] at front
    rcases front with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · exact h _ back

theorem TokenChange.trans (a : TokenChange p b s t) (c : TokenChange p b t u) :
    TokenChange p b s u := fun x h => (c x h).trans (a x h)

theorem TokenChange.kept (h : TokenChange p b s t) (g : Geometry p b)
    {d : Nat} (fit : inside (b.scratch p) (cell p b d) 8)
    (pos : (cell p b d).toNat = (b.fp p).toNat + d)
    (sep : d+8 ≤ stageOffset p + 72 ∨ stageOffset p + 88 ≤ d) :
    wordAt t (cell p b d) = wordAt s (cell p b d) := by
  apply congrArg (BitVec.ofNat 64)
  apply Quic.StreamDropRx.readLE_agree
  intro i hi
  have loc : (cell p b d + BitVec.ofNat 64 i).toNat = (cell p b d).toNat + i :=
    offset_nat (subvalid g.scratch fit) (d := i) (w := 1) hi (by decide)
  rw [← loc]
  apply h
  simp only [Region.Contains,loc,g.tokenPos,g.stage_nat]
  omega

theorem LoopMemory.installToken (h : LoopMemory p b m s cur wire q slots)
    (g : Geometry p b) (fresh : 2 ∉ q.seen) (apart : TokenFree p slots)
    (change : TokenChange p b s t) (read : tokenValue p b t = v) :
    LoopMemory p b m t cur wire (tokenState q v) slots := by
  have size : v.length = 16 := by rw [← read];simp [tokenValue,octets]
  refine ⟨tokenTracked h.tracked fresh size,?_,?_,h.unread⟩
  · refine ⟨?_,?_,h.words.aligned⟩
    · intro x away
      exact (change x (fun hit => away (submem g.tokenWritable hit))).trans (h.words.outside x away)
    · intro i w mem
      obtain ⟨fit,pos,_⟩ := h.words.aligned i w mem
      have sep := apart.limits q.limits i (List.mem_map.mpr ⟨(i,w),mem,rfl⟩)
      exact (change.kept g fit pos sep).trans (h.words.value _ _ mem)
  · intro bs eq
    exact read.trans (Option.some.inj eq)

theorem tokenReadback (g : Geometry p b) (size : v.length = 16)
    (stored : Stores (fun x => (t x.toNat).toBitVec) (tokenBase p b) v) :
    tokenValue p b t = v := by
  have fit : (tokenBase p b).toNat + 16 ≤ 2^64 := subvalid g.scratch g.tokenWritable
  apply List.ext_getElem
  · simp [tokenValue,octets,size]
  intro i hi hj
  have byte := stored i hj
  have pos := Quic.Copy.address_toNat (tokenBase p b) i (by omega)
  change (t (Quic.Copy.address (tokenBase p b) i).toNat).toBitVec = _ at byte
  rw [pos,g.tokenPos] at byte
  simp only [tokenValue,octets,List.getElem_map,List.getElem_range]
  exact congrArg UInt8.ofBitVec byte

end Quic.TPRead.Registered
