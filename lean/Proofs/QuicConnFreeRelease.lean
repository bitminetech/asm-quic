import Proofs.QuicConnFreeCallees
import Proofs.QuicConnFreeSaved

namespace Quic.ConnFree.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (Linked inside returnPC)
open Quic.Put24.Contract (Load Profile)
open Quic.HeapAlloc.Registered (inside_offset)

variable {prof : Profile} {p : Buffers} {caller callee : Load prof} {calls : Calls prof}

open Quic.StreamFree.Registered (Child)

def releaseOff (prof : Profile) (rx : Site) : Nat :=
  match prof with
  | .linuxArm | .windowsArm | .macosArm => match rx with
    | .tls => 56
    | .history => 100
    | .ring => 120
    | .token => 140
    | .tx => 168
    | .rx => 188
  | .linuxX86 | .windowsX86 | .macosX86 => match rx with
    | .tls => 43
    | .history => 96
    | .ring => 117
    | .token => 142
    | .tx => 180
    | .rx => 205
  | .linuxRV => match rx with
    | .tls => 44
    | .history => 88
    | .ring => 100
    | .token => 114
    | .tx => 134
    | .rx => 148

theorem release_window (prof : Profile) (rx : Site) :
    let e := (linkMap prof).heap rx
    let d := releaseOff prof rx
    let text := e.call ++ e.resume
    e.site = (linkMap prof).entry + BitVec.ofNat 64 d ∧
      d + text.length ≤ (fetchImage prof).length ∧ 0 < text.length ∧
      ((fetchImage prof).drop d).take text.length = text := by
  cases prof <;> cases rx <;> decide +kernel

theorem Resolved.heap_target (r : Resolved caller calls) (rx : Site) :
    (calls.heap rx).actualEntry = calls.nested.send.actualEntry := by
  have same : (linkMap prof).heapEntry = (StreamFree.Registered.linkMap prof).heapEntry := by
    cases prof <;> decide +kernel
  have eq := r.nested.send
  rw [(calls.heap rx).entryIdentity, calls.nested.send.entryIdentity, (r.heap rx).1,
    (r.heap rx).2.2, eq.1, eq.2.2, r.stream.2.2, same]

theorem atOffset {target : Address} {edge : Edge} (h : Child caller callee target edge)
    (base : caller.linkedEntry = (linkMap prof).entry) {d : Nat}
    (site : edge.site = (linkMap prof).entry + BitVec.ofNat 64 d) :
    callee.actualCall = caller.actualEntry + BitVec.ofNat 64 d := by
  rw [callee.callIdentity,h.2.1,site,h.2.2,caller.entryIdentity,base]
  ac_rfl

theorem Resolved.releasePC (r : Resolved caller calls)
    (base : caller.linkedEntry = (linkMap prof).entry) (rx : Site) :
    (calls.heap rx).actualCall = caller.actualEntry + BitVec.ofNat 64 (releaseOff prof rx) :=
  atOffset (r.heap rx) base (release_window prof rx).1

theorem readsImage.part {read : Address → BitVec 8} {addr : Address} {src text : List UInt8}
    (h : readsImage read addr src) {d : Nat} (fit : d + text.length ≤ src.length)
    (piece : (src.drop d).take text.length = text) :
    readsImage read (addr + BitVec.ofNat 64 d) text := by
  intro i hi
  have fetched := h (d+i) (by omega)
  have hit : i < ((src.drop d).take text.length).length := by rw [piece]; exact hi
  have eq := congrArg (fun xs : List UInt8 => xs[i]?) piece
  dsimp only at eq
  rw [List.getElem?_eq_getElem hit,List.getElem?_eq_getElem hi,List.getElem_take,
    List.getElem_drop] at eq
  rw [BitVec.add_assoc,← BitVec.ofNat_add,fetched,Option.some.inj eq]

theorem release_linked {child : HeapFree.Registered.Buffers} {read : Address → BitVec 8}
    (g : Geometry prof p) (r : Resolved caller calls)
    (base : caller.linkedEntry = (linkMap prof).entry) (entry : p.entry = caller.actualEntry)
    (image : readsImage read p.entry (fetchImage prof))
    (rx : Site) {n w : Nat} (lease : Nested prof p child n w)
    (ret : child.continuation = returnPC (calls.heap rx)) :
    Linked (calls.heap rx) child read := by
  let e := (linkMap prof).heap rx
  have known : ∃ site ∈ HeapFree.Registered.edges prof,
      site.linkedEntry = (linkMap prof).heapEntry ∧ site.linkedCall = e.site ∧
      site.bytes = e.call ∧ site.continuation = e.resume := by
    cases rx
    · exact tls_edge prof
    · exact history_edge prof
    · exact ring_edge prof
    · exact token_edge prof
    · exact tx_edge prof
    · exact rx_edge prof
  obtain ⟨edge,mem,dest,site,call,resume⟩ := known
  have childCall := r.heap rx
  refine ⟨edge,mem,childCall.1.trans dest.symm,childCall.2.1.trans site.symm,ret,?_⟩
  dsimp only
  rw [call,resume,r.releasePC base,← entry]
  obtain ⟨_,fit,pos,piece⟩ := release_window prof rx
  have valid : (p.code prof).Valid := g.codeValid _ (Part.member .wrapper _ _)
  have area : inside (p.code prof) (p.entry + BitVec.ofNat 64 (releaseOff prof rx))
      (e.call ++ e.resume).length := inside_offset valid fit pos
  refine ⟨subvalid valid area,?_,?_,image.part fit piece⟩
  · have state : child.stateRegion = p.stateRegion := by
      unfold HeapFree.Registered.Buffers.stateRegion Buffers.stateRegion
      rw [lease.state,lease.extent]
    rw [state]
    exact fun v hv hit => g.stateApart _ (List.mem_cons_of_mem _ (Part.member .wrapper _ _)) v hv
      (submem area hit)
  · exact fun v hv hit => g.stackApart _ (Part.member .wrapper _ _) v
      (submem lease.arg hv) (submem area hit)

end Quic.ConnFree.Registered
