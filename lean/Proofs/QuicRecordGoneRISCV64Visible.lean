import Proofs.QuicRecordGoneRISCV64Fold
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 490000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {b : Invocation} {i : Nat}

def matching (a b : Invocation) :=
  Agrees .linuxRV (bytes a a.initial) (buffers a) (bytes b b.initial) (buffers b)

theorem matching.layout (eq : matching a b) : buffers a = buffers b :=
  congrArg Header.buffers eq.head

theorem matching.lead (eq : matching a b) : leadTrace a = leadTrace b := by
  have recEq := congrArg Header.record eq.head
  change recordPtr a = recordPtr b at recEq
  have connEq := congrArg Header.conn eq.head
  change connection a = connection b at connEq
  have flight := congrArg Header.flight eq.head
  change inFlight (arena a a.initial) (req a) = inFlight (arena b b.initial) (req b) at flight
  have enough := congrArg Header.enough eq.head
  change decide (sent a ≤ due a) = decide (sent b ≤ due b) at enough
  unfold leadTrace flightTrace
  rw [eq.layout,recEq,connEq,flight,enough]

theorem matching.start (eq : matching a b) : startLog a = startLog b := by
  have elicit := congrArg Header.elicit eq.head
  change eliciting (arena a a.initial) (req a) = eliciting (arena b b.initial) (req b) at elicit
  have pnEq := congrArg Header.space eq.head
  change pn a = pn b at pnEq
  have connEq := congrArg Header.conn eq.head
  change connection a = connection b at connEq
  have recEq := congrArg Header.record eq.head
  change recordPtr a = recordPtr b at recEq
  have empty := congrArg Header.empty eq.head
  dsimp only [header] at empty
  change decide (pending a = 0) = decide (pending b = 0) at empty
  have nonempty : decide (pending a ≠ 0) = decide (pending b ≠ 0) := by
    simp only [ne_eq,decide_not,empty]
  unfold startLog countPtr spacePtr spaceWord pnTrace pnKey
  rw [eq.lead,eq.layout,elicit,connEq,pnEq,recEq,nonempty]

theorem matching.handler (eq : matching a b) : handlerTrace a = handlerTrace b := by
  have ack := congrArg Header.ack eq.head
  change (req a).acknowledged = (req b).acknowledged at ack
  have recEq := congrArg Header.record eq.head
  change recordPtr a = recordPtr b at recEq
  unfold handlerTrace
  rw [eq.layout,ack,recEq]

theorem Appearance.unique {lead : List Event} {k : FrameKey} {h j : FrameLog}
    (x : Appearance p lead k h) (y : Appearance p lead k j) : h = j := by
  cases x with
  | ack fst =>
    cases y with
    | ack snd => rw [fst.visible.unique snd.visible]
  | loss fst =>
    cases y with
    | loss snd => rw [fst.visible.unique snd.visible]

theorem Shown.equal (eq : matching a b) {h j : FrameLog} (x : Shown a i h) (y : Shown b i j) :
    h = j := by
  obtain ⟨k,left,one⟩ := x
  obtain ⟨l,right,two⟩ := y
  have same := eq.frames i k l left right
  rw [same,eq.layout,eq.handler] at one
  exact one.unique two

theorem Displayed.equal (eq : matching a b) {hs js : List FrameLog}
    (x : Displayed a i hs) (y : Displayed b i js) (size : hs.length = js.length) :
    hs = js := by
  induction x generalizing js with
  | stop => exact (List.eq_nil_of_length_eq_zero size.symm).symm
  | step head _ ih =>
    cases y with
    | stop => simp at size
    | step next tail =>
      rw [head.equal eq next,ih tail (Nat.succ.inj size)]

end Quic.RecordGone.RISCV64