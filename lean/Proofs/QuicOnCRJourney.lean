import Proofs.QuicOnCRBody
import Proofs.QuicOnCRRoute

namespace Quic.OnCR
open Quic.Baseline Registered
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Profile)

variable {b : Buffers} {r s : Bytes} {x y z : Point}

theorem Hop.mirror (h : Hop b r s x y) : Hop b s r x y := by
  cases h with
  | start h0 h1 => exact .start h0 h1
  | context h0 => exact .context ⟨h0.1,h0.2.2,h0.2.1⟩
  | badContext => exact .badContext
  | size h0 h1 h2 => exact .size h0 h1 h2
  | length h0 h1 h2 => exact .length h0 h1 ⟨h2.1,h2.2.2,h2.2.1⟩
  | exactLen h0 h1 => exact .exactLen h0 h1
  | trailing => exact .trailing
  | ready => exact .ready
  | loop h0 h1 => exact .loop h0 h1
  | test h0 h1 => exact .test h0 h1
  | field h0 h1 h2 h3 => exact .field h0 h1 ⟨h2.1,h2.2.2,h2.2.1⟩ ⟨h3.1,h3.2.2,h3.2.1⟩
  | skip h0 => exact .skip h0
  | beginScan => exact .beginScan
  | scan h0 h1 => exact .scan h0 h1
  | prior h0 h1 => exact .prior h0 ⟨h1.1,h1.2.2,h1.2.1⟩
  | past h0 => exact .past ⟨h0.1,h0.2.2,h0.2.1⟩
  | place h0 => exact .place h0
  | typeOf h0 => exact .typeOf h0
  | limit h0 => exact .limit h0
  | mask h0 => exact .mask h0
  | keep => exact .keep
  | sig h0 h1 => exact .sig h0 h1
  | sigLen h0 => exact .sigLen ⟨h0.1,h0.2.2,h0.2.1⟩
  | sigCheck h0 h1 h2 => exact .sigCheck h0 h1 h2
  | miss => exact .miss
  | scheme h0 => exact .scheme ⟨h0.1,h0.2.2,h0.2.1⟩
  | more h0 h1 => exact .more h0 h1
  | last => exact .last
  | found => exact .found
  | duplicate => exact .duplicate
  | next => exact .next
  | complete h0 => exact .complete h0
  | reject => exact .reject

inductive Itinerary (log : Point → List Event) (b : Buffers) (r s : Bytes) :
    Point → Point → List Event → Prop where
  | step {x y} (h : Hop b r s x y) : Itinerary log b r s x y (log x)
  | append {x y z es fs} (a : Itinerary log b r s x y es) (d : Itinerary log b r s y z fs) :
      Itinerary log b r s x z (es ++ fs)

variable {log : Point → List Event} {es : List Event}

theorem Itinerary.mirror (h : Itinerary log b r s x y es) : Itinerary log b s r x y es := by
  induction h with
  | step hop => exact .step hop.mirror
  | append _ _ left right => exact .append left right

theorem Walk.itinerary {n} (h : Walk b r s x y n) (log : Point → List Event)
    (bound : ∀ q, (log q).length ≤ 20) :
    ∃ es, Itinerary log b r s x y es ∧ es.length ≤ n * 20 := by
  induction h with
  | step hop => exact ⟨_,.step hop, bound _⟩
  | append _ _ left right =>
    obtain ⟨_,l,hl⟩ := left
    obtain ⟨_,d,hd⟩ := right
    refine ⟨_,.append l d,?_⟩
    rw [List.length_append]
    omega
  | bound _ _ ih =>
    obtain ⟨_,run,size⟩ := ih
    exact ⟨_,run,by omega⟩

theorem bodyItinerary {p} (geo : Geometry p b) {m : Bytes}
    (agree : SameWire b (view m b.packet) s) (log : Point → List Event)
    (bound : ∀ q, (log q).length ≤ 20) :
    ∃ es, Itinerary log b (view m b.packet) s .start (.publish (reference (b.body m))) es ∧
      es.length ≤ blockBudget * 20 := by
  have order := geo.order
  have sl : Slice (view m b.packet) b.first (b.body m) := by
    constructor
    intro j h
    simp [Buffers.body,view]
  exact (walk_body agree geo.cap sl (by simp [Buffers.body]; omega)).itinerary log bound

def Safe (p : Profile) (b : Buffers) (es : List Event) := ∀ e ∈ es, Registered.permitted p b e

theorem Safe.append {p : Profile} {fs} (a : Safe p b es) (d : Safe p b fs) :
    Safe p b (es ++ fs) := fun e h => (List.mem_append.mp h).elim (a e) (d e)

theorem Safe.cons {p : Profile} {e : Event} (a : Registered.permitted p b e) (d : Safe p b es) :
    Safe p b (e :: es) := by
  intro u h
  rcases List.mem_cons.mp h with rfl | h
  · exact a
  · exact d u h

theorem Safe.nil {p : Profile} : Safe p b [] := by simp [Safe]

namespace Registered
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

end Registered
end Quic.OnCR
