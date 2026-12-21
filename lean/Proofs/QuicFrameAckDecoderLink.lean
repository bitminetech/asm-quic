import Expected.QuicFrameAckRegions
import Proofs.QuicFrameAckBranch
import Proofs.QuicFrameAckWork
import Expected.QuicV3Baseline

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

inductive TripleSite where
  | header
  | ecn
  deriving DecidableEq

def tripleCode (p : Profile) (b : Buffers) : Region :=
  ⟨b.child .triple,(V3.Linked.text p).length⟩

structure TripleCode (p : Profile) (b : Buffers) : Prop where
  valid : (tripleCode p b).Valid
  apart : (b.code p).Disjoint (tripleCode p b)
  fixed : ∀ x, (tripleCode p b).Contains x → untouched p b x

theorem loadedWindow {d : Nat} {text window : List UInt8} {v : Address} {read : Address → BitVec 8}
    (image : readsImage read v text) (eq : window = (text.drop d).take window.length) :
    readsImage read (v + BitVec.ofNat 64 d) window := by
  intro i hi
  have bound : d + i < text.length := by
    have len := congrArg List.length eq
    simp only [List.length_take,List.length_drop] at len
    omega
  rw [BitVec.add_assoc,←BitVec.ofNat_add,image _ bound]
  have h := congrArg (fun t : List UInt8 => t[i]?) eq
  simp only [List.getElem?_take,if_pos hi,List.getElem?_drop,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem bound] at h
  exact congrArg UInt8.toBitVec (Option.some.inj h.symm)

namespace TripleSite

def call : TripleSite → Call
  | .header => .header
  | .ecn => .ecn

def edge (j : TripleSite) (p : Profile) : Incoming :=
  (V3.Linked.sites p)[match j with | .header => 1 | .ecn => 2]'(by cases p <;> cases j <;> decide)

def sourceOff (j : TripleSite) (p : Profile) :=
  j.call.offset p - (j.edge p).prefixBytes.length

def args (j : TripleSite) (p : Profile) (b : Buffers) (i : Nat) : V3.Args where
  entry := b.child .triple
  ret := b.entry + BitVec.ofNat 64 (j.call.next p)
  sp := childSP p b
  packet := b.packet
  bounds := match j with
    | .header => b.request + 24
    | .ecn => scratchAt p b 0
  output := match j with
    | .header => workAt b 64
    | .ecn => scratchAt p b 16
  first := i
  stop := b.stop

variable (j : TripleSite) {p : Profile} {b : Buffers} {l : Load p} {calls : Calls p}

theorem kind : j.call.kind = .triple := by cases j <;> rfl

theorem sourceBase (b : Buffers) (p : Profile) (i : Nat) :
    ((j.args p b i).source p (j.edge p)).base = b.entry + BitVec.ofNat 64 (j.sourceOff p) := by
  change b.entry + BitVec.ofNat 64 (j.call.next p) - _ - _ = _
  rw [Call.next,BitVec.ofNat_add,← BitVec.add_assoc,BitVec.add_sub_cancel,BitVec.sub_eq_add_neg,
    BitVec.add_assoc]
  cases j <;> cases p <;> rfl

theorem sourceInside (g : Geometry p b) (i : Nat) :
    inside (b.code p) ((j.args p b i).source p (j.edge p)).base (j.edge p).window.length := by
  rw [sourceBase]
  exact inside_offset g.code (d := j.sourceOff p)
    (by change j.sourceOff p + _ ≤ (fetchImage p).length; cases j <;> cases p <;> decide +kernel)
    (by cases j <;> cases p <;> decide +kernel)

theorem sourceHolds (i : Nat) {read : Address → BitVec 8}
    (image : readsImage read b.entry (fetchImage p)) :
    Holds read ((j.args p b i).source p (j.edge p)).base (j.edge p).window := by
  rw [sourceBase]
  exact loadedWindow image (by cases j <;> cases p <;> decide +kernel)

theorem entry (loc : Located l calls b) : (calls (j.call.index p)).actualEntry = b.child .triple := by
  rw [← j.call.target loc,j.kind]

theorem returnInside (g : Geometry p b) (i : Nat) :
    (b.code p).Contains (j.args p b i).ret := by
  have hit := inside_offset g.code (d := j.call.next p) (w := 1)
    (j.call.coordinate p).2.2.2 (by decide)
  exact submem hit (by change (Region.mk (j.args p b i).ret 1).Contains _;simp [Region.Contains])

end TripleSite
end Quic.FrameAck.Registered
