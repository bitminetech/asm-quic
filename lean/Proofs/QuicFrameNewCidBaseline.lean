import Expected.QuicFrameNewCidMachine
import Proofs.QuicFrameNewCidReport
import Proofs.QuicFrameNewCidRoute
import Proofs.QuicPut24Contract

namespace Quic.FrameNewCid.Registered
open Quic.Baseline
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.Put24.Contract (Load Profile direct_target_after_slide)

variable {p : Profile} {A S : Type} {m : Machine p A S} {a : A} {t : S}


section
variable {b : Buffers} {es : List Event}
variable {S : Type} {cpu : Engine S} {p : Profile} {a u t : S}

theorem Path.complete (run : Path cpu p b es a t) (geo : Geometry p b)
    (det : Deterministic cpu) (stop : cpu.pc t = some b.ret) :
    First cpu p b a t ∧ ∀ u, First cpu p b a u → t = u := by
  induction run with
  | nil =>
    refine ⟨.done stop,?_⟩
    intro u other
    cases other with
    | done => rfl
    | more live _ _ => exact (live stop).elim
  | @cons state _ _ _ _ pc sel instr _ ih =>
    obtain ⟨rest,unique⟩ := ih stop
    have live : cpu.pc state ≠ some b.ret := fun h => geo.returns (Option.some.inj (pc.symm.trans h) ▸ sel)
    refine ⟨.more live (.one pc sel instr) rest,?_⟩
    intro u other
    cases other with
    | done ret => exact (live ret).elim
    | more _ next tail =>
      cases next with
      | one _ _ step =>
        have eq := (det _ _ _ _ _ _ instr step).2
        exact unique _ (eq.symm ▸ tail)


end

structure Completed (m : Machine p A S) (a : A) (t : S) (es : List Event) : Prop where
  stop : m.cpu.pc t = some (m.buffers a).ret
  report : Report m a t
  preserve : ∀ x : Address, untouched p (m.buffers a) x →
    m.memory a t x.toNat = startBytes m a x.toNat
  abi : m.abi a t
  route : Checked m a t es
  bound : es.length ≤ budget

def Logging := Buffers → List Nat → Controls → Option Prefix → List Event

def traceFor (m : Machine p A S) (log : Logging) (a : A) :=
  let b := m.buffers a
  let x := startBytes m a
  log b (selectors b x) (directory b x) (metadata b x)

theorem sameTrace {d : A} (vis : Visible m a d) (log : Logging) :
    traceFor m log a = traceFor m log d := by
  simp only [traceFor]
  rw [vis.tags,vis.control,vis.header,vis.buffers]

theorem implements (log : Logging) (det : Deterministic m.cpu) (entry : Entry m)
    (total : ∀ l a, m.loaded l a → ∃ t, Completed m a t (traceFor m log a)) :
    Equal (requirements m) := by
  have terminates : Terminates m := by
    intro l a e
    obtain ⟨t,c⟩ := total l a e
    exact ⟨t,(c.route.1.complete (entry l a e) det c.stop).1⟩
  have every : Across m fun a t => Completed m a t (traceFor m log a) := by
    intro l a t e r
    obtain ⟨u,c⟩ := total l a e
    have same := (c.route.1.complete (entry l a e) det c.stop).2 t r
    exact same ▸ c
  have ref : Across m (Report m) := fun l a t e r => (every l a t e r).report
  have status : Across m (Status m) := fun l a t e r =>
    ⟨(ref l a t e r).1,(ref l a t e r).2.1⟩
  have frame : Preserved m := fun l a t e r => (every l a t e r).preserve
  have abi : Across m m.abi := fun l a t e r => (every l a t e r).abi
  have covers : Covers m := fun l a t e r =>
    ⟨_,(every l a t e r).route,(every l a t e r).bound⟩
  have obs {α : Type} (f : List Event → α) : ObservationAgrees m f := by
    intro l a t l' d u e e' r r' pub
    exact ⟨_,_,(every l a t e r).route,(every l' d u e' r').route,congrArg f (sameTrace pub log)⟩
  have independent : Independent m := by
    intro l a t l' d u e f r s eq
    exact reports_agree (entry l a e) eq (ref l a t e r) (ref l' d u f s)
  have undo : Rollback m := fun l a t e r => (ref l a t e r).2.2.2.2
  have interaction := And.intro covers (And.intro ref undo)
  have footprint := And.intro entry (And.intro frame covers)
  have progress := And.intro terminates covers
  exact ⟨status, status, ref, independent, undo, ⟨ref, undo⟩, footprint,
    ⟨ref, frame, covers⟩, ⟨progress, interaction⟩, interaction, interaction, interaction,
    interaction, covers, ⟨direct_target_after_slide _, abi⟩, ⟨footprint, interaction⟩,
    interaction, progress, ⟨progress, interaction⟩, ⟨ref, frame⟩, obs id, obs id,
    fun _ => obs _, ⟨ref, frame⟩, fun _ => obs _, interaction, ⟨undo, interaction⟩,
    interaction, interaction⟩

end Quic.FrameNewCid.Registered
