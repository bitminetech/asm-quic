import Proofs.QuicStreamDropRISCV64Tail

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}




variable {d : Links .linuxRV}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

open Quic.HeapAlloc (Heap)

theorem finalTopology {m m' mid mid' : Bytes} {n stream : Nat} {tx : List Nat}
    {h : Heap m n} {h' : Heap m' n} {k : Heap mid n} {k' : Heap mid' n}
    (a : Traversal n stream h tx k) (b : Traversal n stream h' tx k') (same : Topology h h') :
    Topology k k' := by
  induction a generalizing m' mid' with
  | nil => cases b; exact same
  | @cons m mid h slot off rest block k pick tail ih =>
    cases b with
    | @cons _ _ _ slot' _ _ block' _ pick' tail' =>
      have det := same.detach slot slot' rest
      have hit := det.anchor pick pick'
      subst block'
      exact ih tail' (det.release pick pick')

inductive ExitTrace (p : Buffers) (stream : Nat) {m : Bytes} (h : Heap m p.extent)
    (tx rx : List Nat) : Bool → List Event → Prop where
  | keep : ExitTrace p stream h tx rx false (returnTrace p)
  | drop {mid child : Bytes} {k : Heap mid p.extent} {q : StreamDropRx.Registered.Buffers}
      {c : Heap child q.extent} {off : Nat} {tail : List Event}
      (path : Traversal p.extent stream h tx k)
      (coords : q = receiveBuffers .linuxRV p)
      (word : off = stream)
      (start : c.start = k.start) (top : c.top = k.top)
      (blocks : ∀ b, b ∈ c.blocks ↔ b ∈ k.blocks) (lists : c.freeList = k.freeList)
      (trace : StreamDropRx.RISCV64.Canonical q off c rx tail) :
      ExitTrace p stream h tx rx true
        (receiveTrace p ++ (StreamDropRx.RISCV64.startTrace q ++ tail) ++ returnTrace p)

theorem exit_unique {p : Buffers} {stream : Nat} {m m' : Bytes} {h : Heap m p.extent}
    {h' : Heap m' p.extent} {tx rx : List Nat} {left right : List Event} {done : Bool}
    (a : ExitTrace p stream h tx rx done left)
    (b : ExitTrace p stream h' tx rx done right) (same : Topology h h') : left = right := by
  cases a with
  | keep => cases b; rfl
  | drop path coords word start top blocks lists trace =>
    cases b with
    | drop path' coords' word' start' top' blocks' lists' trace' =>
      have eq := finalTopology path path' same
      have ptr := coords.trans coords'.symm
      have sub := StreamDropRx.RISCV64.publicCanonical trace trace' ptr (word.trans word'.symm) rfl
        (start.trans (eq.start.trans start'.symm)) (top.trans (eq.top.trans top'.symm))
        (fun b => (blocks b).trans ((eq.blocks b).trans (blocks' b).symm))
        (lists.trans (eq.lists.trans lists'.symm))
      rw [ptr,sub]

def FullTrace (p : Buffers) (stream : Nat) {m : Bytes} (h : Heap m p.extent)
    (tx rx : List Nat) (done : Bool) (es : List Event) :=
  ∃ first last, es = (startTrace p ++ first) ++ clearTrace p stream ++ last ∧
    Canonical p stream h tx first ∧ ExitTrace p stream h tx rx done last

theorem FullTrace.unique {p p' : Buffers} {stream stream' : Nat}
    {m m' : Bytes} {h : Heap m p.extent} {h' : Heap m' p'.extent}
    {tx tx' rx rx' : List Nat} {done done' : Bool} {es es' : List Event}
    (a : FullTrace p stream h tx rx done es) (b : FullTrace p' stream' h' tx' rx' done' es')
    (ptr : p = p') (streams : stream = stream') (offsets : tx = tx') (pending : rx = rx')
    (bit : done = done') (start : h.start = h'.start) (top : h.top = h'.top)
    (members : ∀ q, q ∈ h.blocks ↔ q ∈ h'.blocks) (lists : h.freeList = h'.freeList) :
    es = es' := by
  subst p' stream' tx' rx' done'
  obtain ⟨_,_,rfl,left,ending⟩ := a
  obtain ⟨_,_,rfl,right,ending'⟩ := b
  have same : Topology h h' := ⟨start,top,members,lists⟩
  rw [left.unique right same,exit_unique ending ending' same]

end Quic.StreamDrop.RISCV64
