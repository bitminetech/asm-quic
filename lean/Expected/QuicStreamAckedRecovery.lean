import Expected.QuicStreamAckedMotion

namespace Quic.StreamAcked.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.StreamLost.Linked (Incoming sites childPC text)
open Quic.RangesAdd (Interval)

variable {pr : Profile} {l : Load pr}

def lossSite (pr : Profile) : Incoming := (sites pr)[1]?.getD ⟨0,[],[],[]⟩

def lossLayout (p : Buffers) (pr : Profile) (s : Nat) : StreamLoss.Registered.Buffers :=
  ⟨p.entry + BitVec.ofNat 64 (Site.retry.target pr),
    p.entry + BitVec.ofNat 64 (Site.insert.target pr),
    p.state + BitVec.ofNat 64 s,p.arg pr,p.childSP pr,
    p.entry + BitVec.ofNat 64 (Site.retry.resume pr)⟩

def lossLoan (p : Buffers) (pr : Profile) (s : Nat) : StreamLoss.Registered.Loan :=
  let c := lossLayout p pr s
  let read := fun a => p.ram.Contains a ∨ (p.stackRead pr).Contains a
  ⟨read,fun a => p.ram.Contains a ∨ (p.stackWrite pr).Contains a,read,
    fun a => (p.code pr).Contains a ∨ (c.code pr).Contains a ∨ (c.callee pr).Contains a,[]⟩

structure Recovery (d : Children l) (p : Buffers) (s : Nat) where
  nested : Load pr
  shared : nested.slide = l.slide
  caller : nested.linkedCall = childPC pr
  target : nested.linkedEntry = RangesAdd.Registered.linkedEntry pr
  images : let c := lossLayout p pr s
    protectedCode p pr (c.code pr) ∧ protectedCode p pr (c.callee pr) ∧
      (c.code pr).Disjoint (c.callee pr)

def Public.loss (k : Public) (pr : Profile) (r : Interval) : StreamLoss.Registered.Public :=
  ⟨lossLayout k.buffers pr k.request.stream,k.reset,
    if k.request.fin = 0 then k.fin else true,
    (StreamAcknowledged.acknowledge k.ack k.intervals k.request.incoming).frontier,
    ⟨r.start,r.stop,0⟩,k.losses⟩

end Quic.StreamAcked.Registered
