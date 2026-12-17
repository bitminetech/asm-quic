import Proofs.QuicOnOpenStreamResults
import Expected.QuicOnOpenStreamLayout

namespace Quic.OnOpenStream

open Quic.HeapAlloc
open Quic.StreamDropRx (readLE_agree)

def Mirror (n : Nat) (a b : Bytes) := ∀ i < n, a i = b i

variable {x : Input} {n : Nat} {m r a b : Bytes}

theorem Mirror.read (h : Mirror n a b) (p w : Nat) (fit : p + w ≤ n) :
    readLE a p w = readLE b p w := by
  apply readLE_agree
  exact fun i hi => h _ (by omega)

theorem Mirror.write (h : Mirror n a b) (w : Write) :
    Mirror n (w.apply a) (w.apply b) := by
  intro i hi
  unfold Write.apply
  split
  · rfl
  · exact h i hi

theorem Mirror.writes (h : Mirror n a b) (ws : List Write) :
    Mirror n (ws.foldl (fun z w => w.apply z) a) (ws.foldl (fun z w => w.apply z) b) := by
  induction ws generalizing a b with
  | nil => exact h
  | cons w ws ih => exact ih (h.write w)

namespace Mirror

variable (h : Mirror x.extent m x.arena) (v : Valid x) (active : x.Active)
include h v active

theorem staged (req : StreamNew.decode r = x.request) :
    StreamNew.Input x.layout x.extent m r x.members := by
  have initial := v.staged active req
  have bounds := initial.bounds
  have lo : 1480 ≤ x.layout.base.root := bounds.root_fit.1
  have root : x.layout.base.root = x.layout.base.conn + 2184 := rfl
  have hi := bounds.root_fit.2.1
  have table := v.table_fit
  refine ⟨bounds, ?_, initial.connection, initial.unique, ?_⟩
  · refine ⟨(h.read 912 8 (by omega)).trans v.table, (h.read 920 8 (by omega)).trans v.count,
      (h.read 928 8 (by omega)).trans v.streams, (h.read 936 8 (by omega)).trans v.slots,
      (h.read _ 4 (by omega)).trans initial.header.live⟩
  · apply initial.links.rebase
    · exact (h.read _ _ (by omega)).trans initial.links.front_eq
    · intro j hj
      obtain ⟨xs, ys, eq⟩ := List.append_of_mem hj
      have ls := initial.links
      rw [eq] at ls
      have := (bounds.slot_fit (StreamFree.Links.locate ls).2.1).2.1
      unfold StreamFree.Layout.next
      exact ⟨h.read _ _ (by omega), h.read _ _ (by omega), h.read _ _ (by omega)⟩

theorem choice : StreamNew.selected x.layout m = StreamNew.selected x.layout x.arena := by
  apply StreamNew.public_selection
  intro i hi
  have := ((v.bounds active).slot_fit hi).2.1
  rw [h.read _ _ (by omega)]

theorem status : StreamNew.status x.layout m = StreamNew.status x.layout x.arena := by
  unfold StreamNew.status
  rw [h.choice v active]

theorem install (req : StreamNew.decode r = x.request) (i : Nat) (ok : i < x.streams) :
    Mirror x.extent (StreamNew.install x.layout m r i) (x.allocated i) := by
  have bounds := v.bounds active
  have lo : 1480 ≤ x.layout.base.root := bounds.root_fit.1
  have root : x.layout.base.root = x.layout.base.conn + 2184 := rfl
  have hi := bounds.root_fit.2.1
  have table := v.table_fit
  have slot := (bounds.slot_fit ok).2.1
  have credit : StreamNew.credit x.layout m x.request =
      StreamNew.credit x.layout x.arena x.request := by
    unfold StreamNew.credit
    apply h.read
    split <;> omega
  have fields : StreamNew.fields x.layout m x.request i =
      StreamNew.fields x.layout x.arena x.request i := by
    unfold StreamNew.fields
    rw [credit, h.read x.layout.base.conn 4 (by omega),
      h.read x.layout.base.root 8 (by omega), h.read 128 8 (by omega)]
  unfold StreamNew.install Input.allocated
  rw [req, fields]
  apply Mirror.writes
  intro j hj
  simp only [StreamNew.reserve, h.read (x.layout.base.slot i) 4 (by omega), h j hj]

theorem result (req : StreamNew.decode r = x.request) :
    Mirror x.extent (StreamNew.result x.layout m r) (StreamNew.result x.layout x.arena r) := by
  unfold StreamNew.result
  rw [h.choice v active]
  cases pick : StreamNew.selected x.layout x.arena with
  | none => exact h
  | some d =>
    obtain ⟨i, rfl, ok, _⟩ := StreamNew.first pick
    simp only [Nat.mul_div_cancel _ (by decide : 0 < StreamAt.stride)]
    have eq : StreamNew.install x.layout x.arena r i = x.allocated i := by
      unfold StreamNew.install
      rw [req]
      rfl
    rw [eq]
    exact h.install v active req i ok

end Mirror

end Quic.OnOpenStream
