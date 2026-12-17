import Proofs.QuicConnFreeBridge
import Proofs.QuicConnFreeRelease

namespace Quic.ConnFree.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)

variable {prof : Profile} {p : Buffers} {q : StreamFree.Registered.Buffers}
  {caller : Load prof} {calls : Calls prof}

theorem Includes.childGeometry (f : Includes prof p q) (g : Geometry prof p)
    (images : p.images prof = p.code prof :: q.images prof)
    (align : q.offset.toNat % 8 = 0)
    (limit : StreamFree.Registered.stackWritable prof ≤ q.sp.toNat)
    (apart : (q.stackRead prof).base.toNat + (q.stackRead prof).size ≤ q.offset.toNat)
    (back : (p.code prof).Contains q.ret) : StreamFree.Registered.Geometry prof q := by
  have mem : ∀ r ∈ q.images prof, r ∈ p.images prof := by
    rw [images]
    exact fun _ h => List.mem_cons_of_mem _ h
  have pair := g.codeApart
  rw [images,List.pairwise_cons] at pair
  have stk := g.stateApart _ List.mem_cons_self
  have src : q.state = p.state := congrArg Region.base f.state
  refine ⟨⟨src ▸ g.aligned.1,align⟩,limit,f.state.symm ▸ g.stateValid,
    subvalid g.stackValid f.arg,subvalid g.stackValid f.stackRead,
    fun r hr => g.codeValid _ (mem r hr),?_,?_,?_,?_,pair.2,?_⟩
  · rw [f.state]
    exact fun x hs hit => stk x hs (submem f.arg hit)
  · rw [f.state]
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun x hs hit => stk x hs (submem f.stackRead hit)
    · exact g.stateApart _ (List.mem_cons_of_mem _ (mem _ hr))
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact fun _ ha hb => Nat.not_lt_of_ge (Nat.le_trans apart ha.1) hb.2
    · exact fun x hit => g.stackApart _ (mem _ hr) x (submem f.arg hit)
  · exact fun r hr x hit => g.stackApart _ (mem _ hr) x (submem f.stackRead hit)
  · intro r hr hit
    have wrapper := Part.member .wrapper prof p
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [f.state] at hit
      exact g.stateApart _ (List.mem_cons_of_mem _ wrapper) _ hit back
    rcases List.mem_cons.mp hr with rfl | hr
    · exact g.stackApart _ wrapper _ (submem f.stackRead hit) back
    · exact pair.1 _ hr _ back hit

theorem Resolved.sameSlot (r : Resolved caller calls) :
    calls.nested.slot.actualEntry = calls.slot.actualEntry := by
  rw [calls.nested.slot.entryIdentity,calls.slot.entryIdentity,r.nested.slot.1,
    r.nested.slot.2.2,r.stream.2.2,r.slot.1,r.slot.2.2]

def childOff : Profile → Nat
  | .linuxX86 | .macosX86 | .windowsX86 => 305
  | .linuxRV => 210
  | _ => 264

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

theorem child_window (prof : Profile) :
    let e := (linkMap prof).stream
    let d := childOff prof - e.setup.length
    let text := e.setup ++ e.call ++ e.resume
    e.site = (linkMap prof).entry + BitVec.ofNat 64 (childOff prof) ∧
      e.setup.length ≤ childOff prof ∧ childOff prof + 1 ≤ (fetchImage prof).length ∧
      d + text.length ≤ (fetchImage prof).length ∧ 0 < text.length ∧
      ((fetchImage prof).drop d).take text.length = text := by
  cases prof <;> decide +kernel

theorem Resolved.childPC (r : Resolved caller calls)
    (base : caller.linkedEntry = (linkMap prof).entry) :
    calls.stream.actualCall = caller.actualEntry + BitVec.ofNat 64 (childOff prof) :=
  atOffset r.stream base (child_window prof).1

theorem child_binding {read : Address → BitVec 8} {exec : Address → Nat → Prop}
    (g : Geometry prof p) (r : Resolved caller calls)
    (base : caller.linkedEntry = (linkMap prof).entry) (entry : p.entry = caller.actualEntry)
    (image : readsImage read p.entry (fetchImage prof))
    (access : ∀ v n, inside (p.code prof) v n → exec v n) (f : Includes prof p q) :
    StreamFree.Registered.callerBinding calls.stream q read exec := by
  have known : (linkMap prof).stream ∈ (StreamFree.Registered.linkMap prof).incoming := by
    cases prof <;> exact List.mem_cons_self
  refine ⟨r.stream.1,_,known,r.stream.2.1,?_⟩
  let e := (linkMap prof).stream
  let d := childOff prof - e.setup.length
  let text := e.setup ++ e.call ++ e.resume
  obtain ⟨_,le,pcfit,fit,pos,piece⟩ := child_window prof
  have eq : childOff prof = d + e.setup.length := (Nat.sub_add_cancel le).symm
  have valid : (p.code prof).Valid := g.codeValid _ (Part.member .wrapper _ _)
  have area : inside (p.code prof) (p.entry + BitVec.ofNat 64 d) text.length :=
    inside_offset valid fit pos
  have addr : calls.stream.actualCall - BitVec.ofNat 64 e.setup.length =
      p.entry + BitVec.ofNat 64 d := by
    rw [r.childPC base,← entry,eq,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_sub_cancel]
  constructor
  · have atSite : (p.entry + BitVec.ofNat 64 (childOff prof)).toNat =
        p.entry.toNat + childOff prof := offset_nat valid pcfit (by decide)
    rw [r.childPC base,← entry,atSite]
    exact Nat.le_trans le (Nat.le_add_left _ _)
  · change (Region.mk (calls.stream.actualCall - BitVec.ofNat 64 e.setup.length) text.length).Valid ∧ _
    unfold e at addr
    rw [addr]
    refine ⟨subvalid valid area,?_,?_,access _ _ area,image.part fit piece⟩
    · rw [f.state]
      exact fun x hs hit => g.stateApart _ (List.mem_cons_of_mem _ (Part.member .wrapper _ _))
        x hs (submem area hit)
    · exact fun x hs hit => g.stackApart _ (Part.member .wrapper _ _) x
        (submem f.stackRead hs) (submem area hit)

end Quic.ConnFree.Registered
