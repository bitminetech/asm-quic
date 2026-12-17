import Proofs.QuicOnOpenStreamAppended
import Proofs.QuicOnOpenStreamRequest

namespace Quic.OnOpenStream.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)

variable {p : Profile} {b : Buffers} {x : Input} {m n orig : Bytes} {v w : Address}

def recordBase (b : Buffers) (x : Input) := b.actions + BitVec.ofNat 64 (24+x.count)

theorem recordCell (g : Geometry p b) (a : Agrees b orig x)
    (room : 24+x.count+40 ≤ x.capacity) (d : Nat) (fit : d+8 ≤ 40) (align : d%8=0) :
    let q := recordBase b x + BitVec.ofNat 64 d
    inside b.list q 8 ∧ q.toNat % 8 = 0 ∧ q.toNat = b.actions.toNat + (24+x.count+d) := by
  have cap := a.capacity
  have all : 24+x.count+d+8 ≤ b.capacity := by omega
  dsimp only [recordBase]
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have pos : (b.actions + BitVec.ofNat 64 (24+x.count+d)).toNat =
      b.actions.toNat + (24+x.count+d) := offset_nat g.actions all (by decide)
  have := a.valid.whole
  have := g.actionAlign
  exact ⟨inside_offset g.actions all (by decide),by omega,pos⟩

def ListOnly (b : Buffers) (m n : Bytes) :=
  ∀ v : Address, ¬ b.list.Contains v → n v.toNat = m v.toNat

theorem list_store (h : inside b.list v 8) (eq : n = written m v w) : ListOnly b m n := by
  intro q miss
  rw [eq,written,Write.apply]
  dsimp only
  rw [if_neg]
  exact fun hit => miss (submem h hit)

theorem ListOnly.stack (f : ListOnly b m n) (g : Geometry p b) (cell : Cell p b v) :
    wordAt n v = wordAt m v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have pos : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) cell.fit (w := 1) hi (by decide)
  rw [← pos]
  exact f _ (fun hit => g.actionsApart (by simp) _ hit (offset_in g.stack cell.read hi))

theorem eventCell (g : Geometry p b) (d : Nat) (fit : d+8 ≤ 32) (align : d%8=0) :
    inside b.input (b.event + BitVec.ofNat 64 d) 8 ∧
    (b.event + BitVec.ofNat 64 d).toNat % 8 = 0 := by
  have pos : (b.event + BitVec.ofNat 64 d).toNat = b.event.toNat + d :=
    offset_nat g.event fit (by decide)
  have := g.eventAlign
  exact ⟨inside_offset g.event fit (by decide),by omega⟩

theorem Appended.eventWord (h : Appended p b x m) (g : Geometry p b)
    (f : ListOnly b m n) (d : Nat) (fit : d+8 ≤ 32) :
    wordAt n (b.event + BitVec.ofNat 64 d) = BitVec.ofNat 64 (readLE x.event d 8) := by
  have pos : (b.event + BitVec.ofNat 64 d).toNat = b.event.toNat + d :=
    offset_nat g.event fit (by decide)
  rw [wordAt,pos,← read_view,← h.event.read _ _ fit]
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have eq : (b.event + BitVec.ofNat 64 (d+i)).toNat = b.event.toNat + (d+i) :=
    offset_nat g.event (w := 1) (by change _ ≤ 32; omega) (by decide)
  unfold view
  rw [← eq]
  exact f _ (fun hit => g.eventApart (by simp) _ (by
    change b.event.toNat ≤ _ ∧ _ < b.event.toNat + 32
    omega) hit)

theorem published (h : Appended p b x m) (g : Geometry p b) (a : Agrees b orig x)
    (no : x.opened = none) (room : 24+x.count+40 ≤ x.capacity)
    (eq : n = written (written m (recordBase b x+24) x.handle)
      (recordBase b x+32) (BitVec.ofNat 64 x.tag)) :
    ListOnly b m n ∧ x.status = 0 ∧ x.ArenaAfter (view n b.state) ∧
    Mirror x.capacity (view n b.actions) x.actionsAfter := by
  obtain ⟨first,_,lo⟩ := recordCell g a room 24 (by decide) (by decide)
  obtain ⟨last,_,hi⟩ := recordCell g a room 32 (by decide) (by decide)
  change (recordBase b x+24).toNat = _ at lo
  change (recordBase b x+32).toNat = _ at hi
  have keep : ListOnly b m n := by
    intro q miss
    exact (list_store last eq q miss).trans
      (list_store first (w := x.handle) (m := m) rfl q miss)
  refine ⟨keep,?_,?_,?_⟩
  · simp [Input.status,no,Input.notification,Action.append,Action.status,Action.listHeader,room]
  · rw [Input.ArenaAfter,no]
    intro i hj
    have len := a.extent
    have pos : (b.state + BitVec.ofNat 64 i).toNat = b.state.toNat+i :=
      offset_nat g.state (w := 1) (by change _ ≤ b.extent; omega) (by decide)
    refine Eq.trans ?_ (h.state i hj)
    unfold view
    rw [← pos]
    exact keep _ (fun hit => g.stateApart (by simp) _ (by
      change b.state.toNat ≤ _ ∧ _ < b.state.toNat + b.extent
      omega) hit)
  · apply copied no room
    · have word : wordAt n (recordBase b x+24) = x.handle := by
        rw [eq,wordPreserved _ _ _ _ (by omega),wordWritten]
      rw [read_view,← lo,word_nat word,Input.handle,BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (StreamDropRx.readLE_bound _ _ 8)]
    · have word : wordAt n (recordBase b x+32) = BitVec.ofNat 64 x.tag := by
        rw [eq,wordWritten]
      rw [read_view,← hi,word_nat word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
      exact StreamDropRx.readLE_bound _ _ 8
    · intro j hj outside
      refine Eq.trans ?_ (h.actions j hj)
      rw [eq]
      unfold view written Write.apply
      dsimp only
      rw [if_neg (by omega),if_neg (by omega)]

end Quic.OnOpenStream.Registered
