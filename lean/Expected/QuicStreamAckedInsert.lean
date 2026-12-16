import Expected.QuicStreamAckedSites

namespace Quic.StreamAcked.Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Profile Load)
open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (Interval active)
open Quic.RangesAdd.Registered (Model Entered Runs safe Layout)

variable {pr : Profile}

def Buffers.listPtr (p : Buffers) (s : Nat) := p.state + BitVec.ofNat 64 s + 200

def addLayout (p : Buffers) (s : Nat) (l : Load pr) : RangesAdd.Registered.Layout :=
  ⟨p.listPtr s,p.arg pr,p.childSP pr,l.actualEntry,continuation l⟩

structure InsertRun (f : Model pr) (l : Load pr) (c : f.Entry)
    (es : List Obs) (t : f.State) : Prop where
  entered : Entered f l c
  run : Runs f l c es t
  done : f.complete l c t
  scope : ∀ o ∈ es, safe pr f.image (f.before c) (f.layout l c) o.fetch ∧
    ∀ e ∈ o.data, safe pr f.image (f.before c) (f.layout l c) e
  bound : es.length ≤ f.bound
  abi : f.abi l c t

def InsertTrace (f : Model pr) (layout : Layout) (r : Interval)
    (xs : List Interval) (es : List Obs) : Prop :=
  ∃ l c t, InsertRun f l c es t ∧ f.layout l c = layout ∧
    RangesAdd.requestAt (f.before c) layout.request.toNat = ⟨r,6⟩ ∧
    active (f.before c) layout.list.toNat = xs

end Quic.StreamAcked.Registered
