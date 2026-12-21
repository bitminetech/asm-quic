import Proofs.QuicConnTellCarry

namespace Quic.ConnTell.Registered
open Quic.HeapAlloc
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt subvalid submem)
open Quic.StreamTell.Registered (read64At Matches byteRun)
open Quic.StreamDropRx (view_read readLE_bound)

set_option maxHeartbeats 3000000
set_option maxRecDepth 40000

variable {b : Buffers} {p : Profile} {m t : Bytes} {slots : List (Nat × Address)}
    {q : Request} {c : Cursor} {prior : List Nat} {x : Stream} {xs : List Stream}
    {tx : Nat → List Nat} {out : StreamTell.State} {l : Layout}


structure Walking (b : Buffers) (m : Bytes) (q : Request) (c : Cursor)
    (prior : List Nat) (xs : List Stream) (tx : Nat → List Nat) where
  heap : Heap (localBytes b m) b.extent
  pending : Pending b.layout heap tx prior xs
  request : readRequest b m = q
  cursor : readCursor b m = c
  key : q.key.length ≤ 128
  valid : Valid q c xs
  capacity : readLE m b.actions.toNat 8 = b.capacity
  offset : readLE m (b.actions.toNat+8) 8 = 24

def Inputs.initial (src : Inputs b m xs tx) : Walking b m (readRequest b m) (readCursor b m) [] xs tx :=
  ⟨src.heap,src.pending,rfl,rfl,src.key,src.valid,src.capacity,src.offset⟩

theorem localView (g : Geometry p b) (same : ∀ v, b.state.Contains v → t v.toNat = m v.toNat) :
    Matches b.extent (localBytes b t) (localBytes b m) := by
  intro i hi
  have eq := same _ (offset_in g.state (a := b.arena) (w := b.extent)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ hi)
  rw [offset_nat (r := ⟨b.arena,b.extent⟩) g.state (d := i) (w := 1) hi (by decide)] at eq
  exact eq

theorem Geometry.listNat (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 24) :
    (b.actions+BitVec.ofNat 64 d).toNat = b.actions.toNat+d :=
  offset_nat (subvalid g.list g.headerInside) fit (by decide)

theorem headerEq (g : Geometry p b) {d : Nat} (fit : d+8 ≤ 24)
    (eq : wordAt t (b.actions+BitVec.ofNat 64 d) = wordAt m (b.actions+BitVec.ofNat 64 d)) :
    readLE t (b.actions.toNat+d) 8 = readLE m (b.actions.toNat+d) 8 := by
  have h := congrArg BitVec.toNat eq
  rw [wordAt,wordAt,g.listNat fit,value64,value64] at h
  exact h

theorem reserveEq (g : Geometry p b) (same : ∀ v, b.reserveWord.Contains v → t v.toNat = m v.toNat) :
    readLE t b.reserve.toNat 8 = readLE m b.reserve.toNat 8 := by
  have h := congrArg BitVec.toNat (sameWord g.reserveWord (v := b.reserve)
    ⟨Nat.le_refl _,Nat.le_refl _⟩ same)
  rw [wordAt,wordAt,value64,value64] at h
  exact h

theorem Installed.headerEq (bank : Installed p b m t slots) (g : Geometry p b)
    {d : Nat} (fit : d+8 ≤ 24) :
    readLE t (b.actions.toNat+d) 8 = readLE m (b.actions.toNat+d) 8 :=
  Registered.headerEq g fit (sameWord g.list (g.headerRead fit) (fun _ => bank.list g))

def Walking.installed (src : Walking b m q c prior xs tx) (g : Geometry p b)
    (bank : Installed p b m t slots) : Walking b t q c prior xs tx := by
  have eq := localView g (bank.state g)
  refine ⟨_,src.pending.view eq,
    requestEq src.request src.key (.view g eq) (reserveEq g (fun _ => bank.input g (by simp))),
    ?_,src.key,src.valid,(bank.headerEq g (d := 0) (by decide)).trans src.capacity,
    (bank.headerEq g (d := 8) (by decide)).trans src.offset⟩
  have high := g.conn
  have bound := g.tableEnd
  have read (d : Nat) (fit : d+8 ≤ 2520) :
      readLE (localBytes b t) (b.layout.conn+d) 8 = readLE (localBytes b m) (b.layout.conn+d) 8 :=
    view_read eq (by omega)
  rw [← src.cursor]
  simp only [readCursor,read64At,bank.headerEq g (d := 16) (by decide),
    read 2144 (by decide),read 2128 (by decide),read 72 (by decide),
    read 2176 (by decide),read 2168 (by decide)]

theorem Walking.shape (src : Walking b m q c prior xs tx) (g : Geometry p b)
    (bank : Installed p b m t slots) :
    StreamFree.shape (src.installed g bank).heap = StreamFree.shape src.heap := rfl

end Quic.ConnTell.Registered
