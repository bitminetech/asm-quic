import Expected.QuicConfirmModel
import Proofs.QuicConfirmReference
import Proofs.QuicDiscardSpacePrepare

namespace Quic.Confirm.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DropSpaceRecords (readWord decode readBound)
open Quic.DiscardSpace (Same)
open Quic.DiscardSpace.Registered (topology decode_handshake Handoff)
variable {m n : Bytes} {p r : Buffers}

def ChildView (p : Buffers) (m : Bytes) (b : DiscardSpace.Registered.Buffers) (v : Bytes) :=
  let c := readWord (requestBytes m p) 0
  Same p.extent (DiscardSpace.Registered.stateBytes v b) (confirm (stateBytes m p) c) ∧
  Same 16 (DiscardSpace.Registered.requestBytes v b) (Confirm.handshake c)

structure Fields (x y : Bytes) (c : Nat) : Prop where
  selection : DiscardSpace.discarded y ⟨c,1⟩ = DiscardSpace.discarded x ⟨c,1⟩
  tx : DiscardSpace.send y ⟨c,1⟩ = DiscardSpace.send x ⟨c,1⟩
  rx : DiscardSpace.receive y ⟨c,1⟩ = DiscardSpace.receive x ⟨c,1⟩

theorem handed {x y : Bytes} {extent c : Nat} (a : Client x extent c)
    (view : Same extent y (confirm x c)) : Fields x y c := by
  have h := (confirm_handoff a).atCall a.toLoan view
  exact ⟨h.selection,h.tx,h.rx⟩

set_option maxHeartbeats 360000 in
theorem child_agrees {a : Input m p} {b : Input n r}
    (same : Agrees a b)
    {x y : Bytes} {q w : DiscardSpace.Registered.Buffers}
    (u : DiscardSpace.Registered.Input x q) (v : DiscardSpace.Registered.Input y w)
    (layout : q = w) (hx : topology u.heap = topology a.heap) (hy : topology v.heap = topology b.heap)
    (left : ChildView p m q x) (right : ChildView r n w y) : DiscardSpace.Registered.Agrees u v := by
  obtain ⟨buf,conn,tls,heapEq,discard⟩ := same
  subst r
  let c := readWord (requestBytes m p) 0
  let a1 := stateBytes m p
  let a2 := stateBytes n p
  have bb : Client a2 p.extent c := by unfold c;rw [conn];exact b
  have aa : Client a1 p.extent c := a
  have right' : Same p.extent (DiscardSpace.Registered.stateBytes y w) (confirm a2 c) ∧
      Same 16 (DiscardSpace.Registered.requestBytes y w) (Confirm.handshake c) := by
    unfold c;rw [conn];exact right
  have lng := handed aa left.1
  have rng := handed bb right'.1
  have lq := decode_handshake (c := c) (readBound _ _) left.2
  have rq := decode_handshake (c := c) (readBound _ _) right'.2
  obtain ⟨flag,more⟩ := discard
  refine ⟨layout,lq.trans rq.symm,?_,?_⟩
  · rw [lq,rq,lng.selection,rng.selection];exact flag
  · intro live
    rw [lq,lng.selection] at live
    have data := more live
    obtain ⟨records,timer⟩ := data.inputs _ _ _ _ left.1 right'.1 left.2 right'.2
    refine ⟨hx.trans (heapEq.trans hy.symm),?_,?_,records,?_⟩
    · rw [lq,rq,lng.tx,rng.tx];exact data.send
    · rw [lq,rq,lng.rx,rng.rx];exact data.receive
    · rw [lq];exact timer

end Quic.Confirm.Registered
