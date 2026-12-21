import Proofs.QuicFrameAckDecoderResult

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written subvalid submem subinside)
open Quic.Put24.Contract (Load)
open Quic.StreamLost.Linked (Incoming)
open Quic.Lookup (atByte Holds Loan)
open Quic.TPRead.Registered (readsImage)

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

/-- Parser and decoder use different OS enumerations. Transport the platform
    proofs along equality of their load profiles, keeping addresses literal. -/
def decoderProfile {p q : Profile} (eq : p = q) (d : V3.Data p) : V3.Data q where
  a := d.a
  l := eq ▸ d.l
  e := d.e
  loan := d.loan
  site := by subst q; exact d.site
  origin := by subst q; exact d.origin
  call := by subst q; exact d.call
  pc := by subst q; exact d.pc
  resume := by subst q; exact d.resume
  ordered := d.ordered
  cap := d.cap
  aligned := by subst q; exact d.aligned
  packet := d.packet
  bounds := d.bounds
  output := d.output
  stack := by subst q; exact d.stack
  disjoint := by subst q; exact d.disjoint
  text := by subst q; exact d.text
  ret := by subst q; exact d.ret
  reads := by subst q; exact d.reads
  writes := d.writes
  concurrent := by subst q; exact d.concurrent

theorem profileLoaded {p q : Profile} (eq : p = q) {d : V3.Data p}
    {f : Address → BitVec 8} {w : Address → Address} (h : V3.Loaded d f w) :
    V3.Loaded (decoderProfile eq d) f w := by
  subst q
  exact h

end Quic.FrameAck.Registered
