import Proofs.QuicStreamFreeCell
import Proofs.QuicStreamFreeLookup

namespace Quic.StreamFree.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc (Bytes readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_in)

variable {prof : Profile} {p : Buffers} {caller : Load prof} {calls : Calls prof}
    {read : Address → BitVec 8} {exec : Address → Nat → Prop} {stack output slot : Address}

structure LookupCode (prof : Profile) (p : Buffers) (caller : Load prof)
    (calls : Calls prof) (read : Address → BitVec 8) (exec : Address → Nat → Prop)
    (stack slot output : Address) : Prop where
  geo : Geometry prof p
  resolve : Resolved caller calls
  base : caller.linkedEntry = (linkMap prof).entry
  entry : p.entry = caller.actualEntry
  loaded : readsImage read p.entry (fetchImage prof)
  executable : ∀ v n, inside (p.code prof) v n → exec v n
  arg : slot = stack + BitVec.ofNat 64 (localInput prof)
  result : output = stack + BitVec.ofNat 64 (localOutput prof)
  region : inside (p.stackRead prof) output 8

theorem LookupCode.window (h : LookupCode prof p caller calls read exec stack slot output)
    {v : Address} {text : List UInt8} {d : Nat}
    (addr : v = p.entry + BitVec.ofNat 64 d)
    (fit : d + text.length ≤ (fetchImage prof).length) (pos : 0 < text.length)
    (slice : ((fetchImage prof).drop d).take text.length = text) :
    (Region.mk v text.length).Valid ∧ exec v text.length ∧
    (Region.mk output 8).Disjoint ⟨v,text.length⟩ ∧ readsImage read v text := by
  subst v
  have valid := h.geo.codeValid _ (Part.member .wrapper _ _)
  have area : inside (p.code prof) (p.entry + BitVec.ofNat 64 d) text.length :=
    inside_offset valid fit pos
  exact ⟨subvalid valid area,h.executable _ _ area,
    fun x wx code => h.geo.stackApart _ (Part.member .wrapper _ _) x
      (submem h.region wx) (submem area code),h.loaded.part fit slice⟩

def connOff : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 43
  | .linuxRV => 44
  | _ => 52

theorem conn_window (prof : Profile) :
    let e := (linkMap prof).conn
    let d := connOff prof - 0
    let text := e.call ++ e.resume
    e.site = (linkMap prof).entry + BitVec.ofNat 64 (connOff prof) ∧
      0 ≤ connOff prof ∧ d + text.length ≤ (fetchImage prof).length ∧
      0 < text.length ∧ ((fetchImage prof).drop d).take text.length = text := by
  cases prof <;> decide +kernel

theorem Resolved.connPC (r : Resolved caller calls)
    (base : caller.linkedEntry = (linkMap prof).entry) :
    calls.conn.actualCall = caller.actualEntry + BitVec.ofNat 64 (connOff prof) :=
  r.conn.atOffset base (conn_window prof).1

theorem LookupCode.conn_link (h : LookupCode prof p caller calls read exec stack slot output) :
    ConnAt.Registered.LinkedCall prof calls.conn read exec output stack := by
  obtain ⟨site,mem,pc,call,resume,ret⟩ := conn_edge prof
  refine ⟨h.resolve.conn.1,site,mem,h.resolve.conn.2.1.trans pc,
    by rw [ret]; exact h.result,?_⟩
  dsimp only
  rw [call,resume,h.resolve.connPC h.base,← h.entry]
  obtain ⟨_,pre,fit,pos,piece⟩ := conn_window prof
  exact h.window rfl fit pos piece

def indexOff : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 168
  | .linuxRV => 128
  | _ => 168

theorem index_window (prof : Profile) :
    let e := (linkMap prof).index
    let d := indexOff prof - e.setup.length
    let text := e.setup ++ e.call ++ e.resume
    e.site = (linkMap prof).entry + BitVec.ofNat 64 (indexOff prof) ∧
      e.setup.length ≤ indexOff prof ∧ d + text.length ≤ (fetchImage prof).length ∧
      0 < text.length ∧ ((fetchImage prof).drop d).take text.length = text := by
  cases prof <;> decide +kernel

theorem Resolved.indexPC (r : Resolved caller calls)
    (base : caller.linkedEntry = (linkMap prof).entry) :
    calls.index.actualCall = caller.actualEntry + BitVec.ofNat 64 (indexOff prof) :=
  r.index.atOffset base (index_window prof).1

theorem LookupCode.index_link (h : LookupCode prof p caller calls read exec stack slot output) :
    StreamIndex.Registered.LinkedCall prof calls.index read exec slot output stack := by
  obtain ⟨site,mem,pc,setup,arg,call,resume,ret⟩ := index_edge prof
  refine ⟨h.resolve.index.1,site,mem,h.resolve.index.2.1.trans pc,by rw [arg]; exact h.arg,
    by rw [ret]; exact h.result,?_⟩
  dsimp only
  rw [setup,call,resume,h.resolve.indexPC h.base,← h.entry]
  obtain ⟨_,pre,fit,pos,piece⟩ := index_window prof
  apply h.window _ fit pos piece
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  cases prof <;> rfl

def slotOff : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 236
  | .linuxRV => 178
  | _ => 228

theorem slot_window (prof : Profile) :
    let e := (linkMap prof).slot
    let d := slotOff prof - 0
    let text := e.call ++ e.resume
    e.site = (linkMap prof).entry + BitVec.ofNat 64 (slotOff prof) ∧
      0 ≤ slotOff prof ∧ d + text.length ≤ (fetchImage prof).length ∧
      0 < text.length ∧ ((fetchImage prof).drop d).take text.length = text := by
  cases prof <;> decide +kernel

theorem Resolved.slotPC (r : Resolved caller calls)
    (base : caller.linkedEntry = (linkMap prof).entry) :
    calls.slot.actualCall = caller.actualEntry + BitVec.ofNat 64 (slotOff prof) :=
  r.slot.atOffset base (slot_window prof).1

theorem LookupCode.slot_link (h : LookupCode prof p caller calls read exec stack slot output) :
    StreamAt.Registered.LinkedCall prof calls.slot read exec output stack := by
  obtain ⟨site,mem,pc,call,resume,ret⟩ := slot_edge prof
  refine ⟨h.resolve.slot.1,site,mem,h.resolve.slot.2.1.trans pc,
    by rw [ret]; exact h.result,?_⟩
  dsimp only
  rw [call,resume,h.resolve.slotPC h.base,← h.entry]
  obtain ⟨_,pre,fit,pos,piece⟩ := slot_window prof
  exact h.window rfl fit pos piece

theorem Resources.arena {mem : Bytes} (r : Resources mem p) (g : Geometry prof p) :
    Arena r.layout p.state p.extent r.heap.start :=
  ⟨r.input.directory.bounds,g.aligned.1,
    by have := r.heap.containsHeap; omega,g.stateValid⟩

theorem Geometry.output_state (g : Geometry prof p) (ok : inside (p.stackRead prof) output 8) :
    (Region.mk output 8).Disjoint p.stateRegion :=
  fun x hx state => g.stateApart _ List.mem_cons_self _ state (submem ok hx)

theorem Geometry.output_image (g : Geometry prof p) (ok : inside (p.stackRead prof) output 8)
    (k : Part) {i j : Nat} (a : i < (k.region prof p).size) (b : j < 8) :
    (k.region prof p).base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j := by
  intro eq
  have hit := g.site k a
  rw [eq] at hit
  exact g.stackApart _ (k.member prof p) _ (offset_in g.stackValid ok b) hit

end Quic.StreamFree.Registered
