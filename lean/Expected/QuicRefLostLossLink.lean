import Expected.QuicRefLostSites

namespace Quic.RefLost.Registered

open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.StreamLost.Linked (entry childPC sites Incoming text)
open Quic.StreamLoss.Registered (Loan calleeSize Holds)

variable {pr : Profile} {l : Load pr}

def streamSite (pr : Profile) : Incoming :=
  (sites pr)[0]?.getD ⟨0,[],[],[]⟩

def streamBlock (pr : Profile) : Address × List UInt8 :=
  let site := streamSite pr
  (BitVec.ofNat 64 site.pc - BitVec.ofNat 64 site.prefixBytes.length,site.window)

structure LossLink (d : Children l) where
  ranges : Load pr
  slide : ranges.slide = (d.load .stream).slide
  callee : ranges.linkedEntry = RangesAdd.Registered.linkedEntry pr
  nested : ranges.linkedCall = childPC pr

def streamText (d : Children l) : Region := ⟨(d.load .stream).actualEntry,(text pr).length⟩
def rangeText {d : Children l} (z : LossLink d) : Region := ⟨z.ranges.actualEntry,calleeSize pr⟩

def streamBuffers {d : Children l} (z : LossLink d) (p : Buffers) (off : Address) :
    StreamLoss.Registered.Buffers :=
  ⟨(d.load .stream).actualEntry,z.ranges.actualEntry,p.state+off,p.arg pr,
   p.childSP pr,continuation (d.load .stream)⟩

/-- Fixed code regions and the external caller's independent grants on
    the node and reserved stack. No call result is part of the grant. -/
structure StreamCode {d : Children l} (z : LossLink d) (p : Buffers) (w : Loan) : Prop where
  code : ∀ r ∈ [streamText d,rangeText z],
    r.Valid ∧ p.ram.Disjoint r ∧ (p.stackRead pr).Disjoint r ∧ (p.code pr).Disjoint r
  distinct : (streamText d).Disjoint (rangeText z)
  exec : ∀ r ∈ [p.code pr,streamText d,rangeText z], ∀ v, r.Contains v → w.executable v
  read : ∀ v, p.ram.Contains v ∨ (p.stackWrite pr).Contains v → w.readable v ∧ w.ordinary v
  write : ∀ v, p.ram.Contains v ∨ (p.stackWrite pr).Contains v → w.exclusive v
  apart : ∀ pair ∈ w.concurrent, pair.1.Disjoint p.ram ∧ pair.1.Disjoint (p.stackWrite pr)

end Quic.RefLost.Registered
