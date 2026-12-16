import Expected.QuicHandshakeCompleteModel
import Proofs.QuicHandshakeCompleteReference
import Proofs.QuicDiscardSpacePrepare

namespace Quic.HandshakeComplete.Registered
open Quic.HeapAlloc (Bytes)
open Quic.DropSpaceRecords (readWord decode readBound)
open Quic.DiscardSpace (Same)
open Quic.DiscardSpace.Registered (topology decode_handshake Handoff)
variable {m n : Bytes} {p r : Buffers}

def ChildView (p : Buffers) (m : Bytes) (b : DiscardSpace.Registered.Buffers) (v : Bytes) :=
  let c := readWord (requestBytes m p) 0
  Same p.extent (DiscardSpace.Registered.stateBytes v b) (activate (stateBytes m p) c) ∧
  Same 16 (DiscardSpace.Registered.requestBytes v b) (Confirm.handshake c)

theorem server_stage {x : Bytes} {extent c : Nat} (a : Handshake x extent c) (srv : server x c) :
    Handoff (serverLoan a srv).toNode (activate x c) :=
  activate_handoff a srv

theorem stage_heap {x : Bytes} {extent c : Nat} (a : Handshake x extent c) (srv : server x c) :
    topology (serverLoan a srv).heap = topology a.heap := rfl

theorem handed {x y : Bytes} {extent c : Nat} (a : Handshake x extent c) (srv : server x c)
    (view : Same extent y (activate x c)) : Handoff a.toNode y :=
  (server_stage a srv).atCall (serverLoan a srv) view

set_option maxHeartbeats 360000 in
theorem child_agrees {a : Input m p} {b : Input n r}
    (same : Agrees a b) (srv : server (stateBytes m p) (readWord (requestBytes m p) 0))
    {x y : Bytes} {q w : DiscardSpace.Registered.Buffers}
    (u : DiscardSpace.Registered.Input x q) (v : DiscardSpace.Registered.Input y w)
    (layout : q = w) (hx : topology u.heap = topology a.heap) (hy : topology v.heap = topology b.heap)
    (left : ChildView p m q x) (right : ChildView r n w y) : DiscardSpace.Registered.Agrees u v := by
  obtain ⟨buf,conn,tls,role,discard⟩ := same
  subst r
  let c := readWord (requestBytes m p) 0
  let a1 := stateBytes m p
  let a2 := stateBytes n p
  have bb : Handshake a2 p.extent c := by unfold c;rw [conn];exact b
  have aa : Handshake a1 p.extent c := a
  have active : server a2 c := by unfold c;rw [conn];exact role.mp srv
  have right' : Same p.extent (DiscardSpace.Registered.stateBytes y w) (activate a2 c) ∧
      Same 16 (DiscardSpace.Registered.requestBytes y w) (Confirm.handshake c) := by
    unfold c;rw [conn];exact right
  have lng := handed aa srv left.1
  have rng := handed bb active right'.1
  have lq := decode_handshake (c := c) (readBound _ _) left.2
  have rq := decode_handshake (c := c) (readBound _ _) right'.2
  obtain ⟨flag,more⟩ := discard srv
  refine ⟨layout,lq.trans rq.symm,?_,?_⟩
  · rw [lq,rq,lng.selection,rng.selection];exact flag
  · intro live
    rw [lq,lng.selection] at live
    obtain ⟨heapEq,data⟩ := more live
    obtain ⟨records,timer⟩ := data.inputs _ _ _ _ left.1 right'.1 left.2 right'.2
    refine ⟨hx.trans (heapEq.trans hy.symm),?_,?_,records,?_⟩
    · rw [lq,rq,lng.tx,rng.tx];exact data.send
    · rw [lq,rq,lng.rx,rng.rx];exact data.receive
    · rw [lq];exact timer

end Quic.HandshakeComplete.Registered
