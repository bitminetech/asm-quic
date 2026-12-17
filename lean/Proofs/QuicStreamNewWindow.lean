import Proofs.QuicStreamNewReserve
import Proofs.QuicStreamFreeRelease
import Proofs.QuicStreamFreeLookup
import Proofs.QuicConnIndexArithmetic

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree (Arena word)

variable {prof : Profile} {p : Buffers} {caller : Load prof} {calls : Calls prof}
    {read : Address → BitVec 8} {exec : Address → Nat → Prop} {stack output slot : Address}

theorem childAt {callee : Load prof} {target : Address} {edge : Edge} (h : StreamFree.Registered.Child caller callee target edge)
    (base : caller.linkedEntry = (linkMap prof).entry) {d : Nat}
    (site : edge.site = (linkMap prof).entry + BitVec.ofNat 64 d) :
    callee.actualCall = caller.actualEntry + BitVec.ofNat 64 d := by
  rw [callee.callIdentity,h.2.1,site,h.2.2,caller.entryIdentity,base]
  ac_rfl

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
      (submem h.region wx) (submem area code),StreamFree.Registered.readsImage.part h.loaded fit slice⟩

theorem alloc_window (prof : Profile) :
    let e := (linkMap prof).alloc
    let d := allocOff prof
    let text := e.call ++ e.resume
    e.site = (linkMap prof).entry + BitVec.ofNat 64 (allocOff prof) ∧
      0 ≤ allocOff prof ∧ d + text.length ≤ (fetchImage prof).length ∧
      0 < text.length ∧ ((fetchImage prof).drop d).take text.length = text := by
  cases prof <;> decide +kernel

theorem Resolved.allocPC (r : Resolved caller calls)
    (base : caller.linkedEntry = (linkMap prof).entry) :
    calls.alloc.actualCall = caller.actualEntry + BitVec.ofNat 64 (allocOff prof) :=
  childAt r.alloc base (alloc_window prof).1

def connOff : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 108
  | .linuxRV => 84
  | _ => 112

theorem conn_window (prof : Profile) :
    let e := (linkMap prof).conn
    let d := connOff prof - e.setup.length
    let text := e.setup ++ e.call ++ e.resume
    e.site = (linkMap prof).entry + BitVec.ofNat 64 (connOff prof) ∧
      e.setup.length ≤ connOff prof ∧ d + text.length ≤ (fetchImage prof).length ∧
      0 < text.length ∧ ((fetchImage prof).drop d).take text.length = text := by
  cases prof <;> decide +kernel

theorem Resolved.connPC (r : Resolved caller calls)
    (base : caller.linkedEntry = (linkMap prof).entry) :
    calls.conn.actualCall = caller.actualEntry + BitVec.ofNat 64 (connOff prof) :=
  childAt r.conn base (conn_window prof).1

theorem LookupCode.conn_link (h : LookupCode prof p caller calls read exec stack slot output) :
    ConnIndex.Registered.LinkedCall prof calls.conn read exec slot output stack := by
  obtain ⟨site,mem,entry,pc,setup,call,ret,args⟩ := conn_edge prof
  refine ⟨h.resolve.conn.1.trans entry,site,mem,h.resolve.conn.2.1.trans pc,
    by rw [args]; exact h.arg,by rw [args]; exact h.result,?_⟩
  dsimp only
  rw [setup,call,ret,h.resolve.connPC h.base,← h.entry]
  obtain ⟨_,_,fit,pos,piece⟩ := conn_window prof
  apply h.window _ fit pos piece
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  cases prof <;> rfl

def indexOff : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 236
  | .linuxRV => 184
  | _ => 216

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
  childAt r.index base (index_window prof).1

theorem LookupCode.index_link (h : LookupCode prof p caller calls read exec stack slot output) :
    StreamIndex.Registered.LinkedCall prof calls.index read exec slot output stack := by
  obtain ⟨site,mem,entry,pc,setup,arg,call,resume,ret⟩ := index_edge prof
  refine ⟨h.resolve.index.1.trans entry,site,mem,h.resolve.index.2.1.trans pc,by rw [arg]; exact h.arg,
    by rw [ret]; exact h.result,?_⟩
  dsimp only
  rw [setup,call,resume,h.resolve.indexPC h.base,← h.entry]
  obtain ⟨_,pre,fit,pos,piece⟩ := index_window prof
  apply h.window _ fit pos piece
  rw [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  cases prof <;> rfl

theorem Resources.arena {mem : Bytes} (r : Resources mem p) (g : Geometry prof p) :
    Arena r.layout.base p.state p.extent p.extent :=
  ⟨r.input.bounds, g.aligned.1, Nat.le_refl _, g.stateValid⟩

theorem LookupCode.alloc_link (h : LookupCode prof p caller calls read exec stack slot output)
    {l : Layout} (room : Room p l) (out : output = outCell prof p) (pick : Option Nat) :
    AllocSlot.Registered.Linked calls.alloc (key prof p l pick) read := by
  obtain ⟨site,mem,entry,pc,call,ret⟩ := alloc_edge prof
  refine ⟨site,mem,h.resolve.alloc.1.trans entry.symm,h.resolve.alloc.2.1.trans pc.symm,?_⟩
  rw [AllocSlot.Registered.returnPC,h.resolve.allocPC h.base,← h.entry,call,ret]
  obtain ⟨_,_,fit,pos,piece⟩ := alloc_window prof
  have area : inside (p.code prof) (p.entry + BitVec.ofNat 64 (allocOff prof))
      ((linkMap prof).alloc.call ++ (linkMap prof).alloc.resume).length :=
    inside_offset (h.geo.codeValid _ (Part.member .wrapper _ _)) fit pos
  obtain ⟨valid,_,apart,bytes⟩ := h.window rfl fit pos piece
  subst output
  refine ⟨?_,valid,?_,apart,bytes⟩
  · change resume prof p _ = _
    rw [resume, BitVec.ofNat_add, BitVec.add_assoc]
  · exact fun x tab code => h.geo.stateApart _ (List.mem_cons_of_mem _ (Part.member .wrapper _ _))
      x (submem (h.geo.tableInside room) tab) (submem area code)

theorem Geometry.output_state (g : Geometry prof p) (ok : inside (p.stackRead prof) output 8) :
    (Region.mk output 8).Disjoint p.stateRegion :=
  fun _ hx state => g.stateApart _ List.mem_cons_self _ state (submem ok hx)

theorem Geometry.output_image (g : Geometry prof p) (ok : inside (p.stackRead prof) output 8)
    (k : Part) {i j : Nat} (a : i < (k.region prof p).size) (b : j < 8) :
    (k.region prof p).base + BitVec.ofNat 64 i ≠ output + BitVec.ofNat 64 j := by
  intro eq
  have hit := g.site k a
  rw [eq] at hit
  exact g.stackApart _ (k.member prof p) _ (offset_in g.stackValid ok b) hit

end Quic.StreamNew.Registered
