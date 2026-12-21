import Proofs.QuicFramesOutAppKeep

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

variable {r : Address} {targets : ApplicationTargets}


open Quic.StreamFrame.Registered (address_add)
set_option maxHeartbeats 3000000

structure AppReply (p : Profile) (b : Buffers) (q : State) (r : Address)
    (targets : ApplicationTargets) (orig t u : Bytes) : Prop where
  delivered : AppFrames.Registered.Delivery (appBuf p b q r targets) (byteView t)
    (AppFrames.Registered.answer (appBuf p b q r targets) t) 0 (wordAt u) (byteView u)
  retained : AppFrames.Registered.Retained (appBuf p b q r targets) u
    (AppFrames.Registered.answer (appBuf p b q r targets) t)
  keep : AppKeep p b q r targets t u
  result : AppExact (AppFrames.Registered.answer (appBuf p b q r targets) t) (appResult b orig q)

variable {i : Nat}

theorem AppReply.prior (h : AppReply p b q r targets orig t u) (g : Geometry p b)
    (room : b.start+q.app.wire.length ≤ 1184) (hi : i < b.start+q.app.wire.length) :
    u (address b.output i).toNat = t (address b.output i).toNat := by
  let w := appBuf p b q r targets
  let v := address b.output i
  let n := b.start + q.app.wire.length
  let d := n/8*8
  have hi' : i < n := hi
  have fit : i < b.wire.size := Nat.lt_of_lt_of_le hi room
  have hit : b.wire.Contains v := regionByte g.wire fit
  by_cases live : w.wire.Contains v
  · have base : w.wire.base.toNat = b.output.toNat+d := g.appOutputNat room
    have addr : v.toNat = b.output.toNat+i := offset_nat g.wire (w := 1) fit (by decide)
    have low : d ≤ i := by have := live.1;omega
    have small : i-d < n%8 := by unfold d;omega
    have before := h.delivered.leading (i-d) small
    have eq : address w.output (i-d) = v := by
      change address (address b.output d) _ = _
      rw [address_add,Nat.add_sub_of_le low]
    change byteView u (address w.output (i-d)) =
      byteView t (address w.output (i-d)) at before
    rw [eq] at before
    exact congrArg UInt8.ofBitVec before
  · have stack (x : (b.scratch p).Contains v) :=
      g.wireStack _ hit (submem (Geometry.scratchStack p b) x)
    exact h.keep v ⟨fun _ hr x =>
      g.stateWire v (submem (g.changedInside (applicationChanges b q ⟨p,r,targets⟩ hr)) x) hit,
      fun x => g.recordWire _ x hit,live,fun x => stack (submem g.appOut x),
      fun x => stack (submem (g.appScratch (r := r) (targets := targets) (q := q)) x)⟩

theorem AppReply.wire (h : AppReply p b q r targets orig t u)
    (g : Geometry p b) (bank : Installed p b m t slots) (dv : DataView p b orig m q) :
    WireView b u (q.app.wire ++ (appResult b orig q).wire) := by
  intro i hi
  by_cases before : i < q.app.wire.length
  · rw [List.getElem_append_left before,← dv.wire _ before]
    refine Eq.trans ?_ (bank.wire g (g.atByteHit (by have := dv.room;omega)))
    rw [byteAddr]
    exact h.prior g dv.room (by omega)
  · rw [List.getElem_append_right (by omega)]
    rw [List.length_append] at hi
    have pos : i-q.app.wire.length < (appResult b orig q).wire.length := by omega
    have appended := h.delivered.output
    rw [h.result.wire] at appended
    change snapshot (byteView u)
      (appOutput b q.app.wire.length + BitVec.ofNat 64 ((b.start+q.app.wire.length)%8)) _ = _ at appended
    rw [appCursor] at appended
    have atIndex := congrArg (fun xs : List UInt8 => xs[i-q.app.wire.length]?) appended
    simp [snapshot,byteView,AppFrames.Registered.byteView,List.getElem?_eq_getElem,pos,
      atByte_add,Nat.add_sub_of_le (by omega : q.app.wire.length ≤ i)] at atIndex
    exact atIndex

theorem AppReply.leading (h : AppReply p b q r targets orig t u)
    (g : Geometry p b) (bank : Installed p b m t slots) (dv : DataView p b orig m q) :
    Leading b orig u := by
  intro i hi
  have hit : b.wire.Contains (address b.output i) :=
    regionByte g.wire (Nat.lt_of_lt_of_le hi g.start)
  exact (h.prior g dv.room (by omega : i < b.start+q.app.wire.length)).trans
    ((bank.wire g hit).trans (dv.leading i hi))

theorem AppReply.report (h : AppReply p b q r targets orig t u) :
    (wordAt u (scratchAt p b 32)).toNat = (appResult b orig q).wire.length :=
  h.delivered.report.trans (congrArg List.length h.result.wire)

end Quic.FramesOut.Registered
