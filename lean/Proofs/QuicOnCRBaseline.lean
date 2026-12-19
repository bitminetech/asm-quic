import Expected.QuicOnCRMachine
import Proofs.QuicOnCRCells
import Proofs.QuicPut24Contract

namespace Quic.OnCR.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.StreamFree.Registered (written wordAt wordWritten)
open Quic.Put24.Contract (Load Profile direct_target_after_slide)

variable {p : Profile} {A S : Type} {m : Machine p A S} {a : A} {t : S}

structure Finished (m : Machine p A S) (a : A) (t : S) (v : Nat) : Prop where
  stop : m.cpu.pc t = some (m.buffers a).ret
  status : m.status t = 0
  published : result m a t = v
  preserve : ∀ x : Address, untouched p (m.buffers a) x →
    m.memory a t x.toNat = startBytes m a x.toNat
  abi : m.abi a t

structure Completed (m : Machine p A S) (a : A) (t : S) (es : List Event) (v : Nat)
    : Prop extends Finished m a t v where
  route : Checked m a t es
  bound : es.length ≤ budget

theorem smallResult (xs : List UInt8) : reference xs < 2^64 := by
  unfold reference
  split
  · unfold decision
    split
    · split
      · unfold schemes
        split
        · split <;> decide
        · decide
      · decide
    · decide
  · decide
  · decide

theorem writtenResult {v : Nat} (h : v < 2^64) (mem : Bytes) (out : Address) :
    readLE (written mem out (BitVec.ofNat 64 v)) out.toNat 8 = v := by
  have eq := Quic.StreamDropRx.read_write_eq mem ⟨out.toNat,8,(BitVec.ofNat 64 v).toNat⟩
  change readLE (written mem out (BitVec.ofNat 64 v)) out.toNat 8 =
    (BitVec.ofNat 64 v).toNat % 2^64 at eq
  rw [eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt h]

theorem implements
    (det : Deterministic m.cpu)
    (entry : Entry m)
    (paired : ∀ l a l' d, m.loaded l a → m.loaded l' d → Public m a d →
      ∃ t u es, Completed m a t es (reference (body m a)) ∧
        Completed m d u es (reference (body m a))) :
    Equal (requirements m) := by
  have total : ∀ l a, m.loaded l a → ∃ t es, Completed m a t es (reference (body m a)) := by
    intro l a e
    obtain ⟨t,_,es,c,_⟩ := paired l a l a e e ⟨rfl,fun _ _ => rfl⟩
    exact ⟨t,es,c⟩
  have terminates : Terminates m := by
    intro l a e
    obtain ⟨t,es,c⟩ := total l a e
    exact ⟨t, (c.route.1.complete (entry l a e) det c.stop).1⟩
  have every : Across m fun a t => ∃ es, Completed m a t es (reference (body m a)) := by
    intro l a t e r
    obtain ⟨u,es,c⟩ := total l a e
    have same := (c.route.1.complete (entry l a e) det c.stop).2 t r
    exact ⟨es,same ▸ c⟩
  have ref : Across m (Report m) := by
    intro l a t e r
    obtain ⟨_,c⟩ := every l a t e r
    exact ⟨c.status,c.published⟩
  have status : Across m (Status m) := fun l a t e r => (ref l a t e r).status
  have frame : Preserved m := fun l a t e r => (every l a t e r).choose_spec.preserve
  have abi : Across m m.abi := fun l a t e r => (every l a t e r).choose_spec.abi
  have covers : Covers m := by
    intro l a t e r
    obtain ⟨es,c⟩ := every l a t e r
    exact ⟨es,c.route,c.bound⟩
  have obs {α : Type} (f : List Event → α) : ObservationAgrees m f := by
    intro l a t l' d u e e' r r' pub
    obtain ⟨x,y,es,ca,cd⟩ := paired l a l' d e e' pub
    have left := (ca.route.1.complete (entry l a e) det ca.stop).2 t r
    have right := (cd.route.1.complete (entry l' d e') det cd.stop).2 u r'
    exact ⟨es,es,left ▸ ca.route,right ▸ cd.route,rfl⟩
  have independent : Independent m := by
    intro l a t l' d u e f r s eq
    have left := ref l a t e r
    have right := ref l' d u f s
    exact ⟨Eq.trans left.status (Eq.symm right.status),
      left.published.trans ((congrArg reference eq).trans right.published.symm)⟩
  have undo : Rollback m := fun l a t e r bad => (bad (status l a t e r)).elim
  have interaction := And.intro covers (And.intro ref undo)
  have footprint := And.intro entry (And.intro frame covers)
  have progress := And.intro terminates covers
  exact ⟨status, status, ref, independent, undo, ⟨ref, undo⟩, footprint,
    ⟨ref, frame, covers⟩, ⟨progress, interaction⟩, interaction, interaction, interaction,
    interaction, covers, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, interaction⟩,
    interaction, progress, ⟨progress, interaction⟩, ⟨ref, frame⟩, obs id, obs id,
    fun _ => obs _, ⟨ref, frame⟩, fun _ => obs _, interaction, ⟨undo, interaction⟩,
    interaction, interaction⟩

end Quic.OnCR.Registered
