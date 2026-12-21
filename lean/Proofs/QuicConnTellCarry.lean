import Proofs.QuicConnTellTail
import Proofs.QuicConnTellExact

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

structure Frozen (l : Layout) (m t : Bytes) : Prop where
  header : ∀ d w, d+w ≤ 960 → readLE t d w = readLE m d w
  conn : ∀ d w, (d+w ≤ 72 ∨ (80 ≤ d ∧ d+w ≤ 96) ∨ (2384 ≤ d ∧ d+w ≤ 2520)) →
    readLE t (l.conn+d) w = readLE m (l.conn+d) w

theorem Frozen.view (g : Geometry p b) (eq : Matches b.extent t m) :
    Frozen b.layout m t := by
  have := g.fixed
  have := g.conn
  have := g.tableEnd
  exact ⟨fun _ _ _ => view_read eq (by omega),fun _ _ _ => view_read eq (by omega)⟩

theorem Transit.frozen {n : Nat} {h : Heap m n} {k : Heap t n} {keep rs}
    (e : Transit h k (VisitEdit (l.focus prior x.index (xs.map Stream.index))) keep rs)
    (bounds : StreamFree.Bounds l.base h.start) : Frozen l m t := by
  have low : fixedBytes ≤ l.conn := (connBounds bounds).1
  have middle : l.conn + 2520 ≤ l.table := (connBounds bounds).2
  have high : l.table + l.streams * StreamAt.stride ≤ h.start := bounds.extent
  have safe (i : Nat) (outside : i < l.conn+72 ∨ l.conn+80 ≤ i ∧ i < l.conn+96 ∨
      l.conn+2384 ≤ i ∧ i < l.conn+2520) :
      ¬ VisitEdit (l.focus prior x.index (xs.map Stream.index)) i := by
    intro hit
    simp only [VisitEdit,RetireEdit,StreamFree.Field,FlowEdit,SlotEdit,Layout.focus,
      StreamFree.Layout.root,StreamFree.Layout.next,StreamFree.Layout.stream,StreamFree.Layout.slot,
      StreamFree.Layout.table,StreamFree.Layout.conn] at hit
    unfold Layout.table Layout.conn at *
    simp only [StreamAt.slotOffset,StreamAt.stride] at *
    rcases hit with (field|flag|credit)|(slot|⟨a,rfl|⟨idx,_,rfl⟩,left,right⟩) <;> omega
  unfold fixedBytes at low
  exact ⟨fun d w fit => e.field _ _ (.inl fit) fun i _ _ => safe i (by omega),
    fun d w fit => e.field _ _ (.inr ⟨by unfold fixedBytes;omega,by omega⟩)
      fun i _ _ => safe i (by omega)⟩

theorem Frozen.sliceEq (f : Frozen l m t) {d n : Nat}
    (fit : d+n ≤ 72 ∨ 2384 ≤ d ∧ d+n ≤ 2520) :
    slice t (l.conn+d) n = slice m (l.conn+d) n := by
  unfold slice
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have same := f.conn (d+i) 1 (by omega)
  have one (a : Bytes) (j : Nat) : readLE a j 1 = (a j).toNat := by
    rw [StreamDropRx.readLE_succ]
    simp [readLE,EthLib.Base.ByteOrder.ofLE]
  rw [one,one] at same
  rw [Nat.add_assoc]
  exact UInt8.toNat_inj.mp same

theorem requestEq (rq : readRequest b m = q) (key : q.key.length ≤ 128)
    (f : Frozen b.layout (localBytes b m) (localBytes b t))
    (reserve : readLE t b.reserve.toNat 8 = readLE m b.reserve.toNat 8) :
    readRequest b t = q := by
  subst q
  simp only [readRequest,slice,List.length_map,List.length_range] at key
  have id : readLE (localBytes b t) b.layout.conn 4 = readLE (localBytes b m) b.layout.conn 4 :=
    f.conn 0 4 (by decide)
  simp only [readRequest,read64At,id,reserve,
    f.header 128 8 (by decide),f.header 120 8 (by decide),f.header 136 8 (by decide),
    f.conn 8 8 (by decide),
    f.conn 16 8 (by decide),
    f.conn 24 8 (by decide),
    f.conn 32 8 (by decide),
    f.conn 88 8 (by decide),
    f.conn 80 8 (by decide),
    f.conn 2384 8 (by decide),
    f.sliceEq (d := 40) (n := 32) (by decide),
    f.sliceEq (d := 2392) (n := readLE (localBytes b m) (b.layout.conn+2384) 8) (by omega)]

theorem read64Nat (m : Bytes) (d : Nat) : (read64At m d).toNat = readLE m d 8 := by
  rw [read64At,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (readLE_bound _ _ _)]

theorem creditAt (cur : readCursor b m = c) (x : Stream) :
    CreditView (b.layout.focus prior x.index (xs.map Stream.index)) (localBytes b m) (prepare c x) := by
  subst c
  constructor <;> simp only [read64At,readCursor,prepare,Layout.focus,StreamFree.Layout.conn,Layout.conn]

theorem cursorEq (view : CreditView (b.layout.focus prior x.index (xs.map Stream.index)) (localBytes b t) out)
    (count : readLE t (b.actions.toNat+16) 8 = out.count)
    (valid : Valid q (advance out) xs) : readCursor b t = advance out := by
  have low : out.peerDone + (xs.map peer).sum ≤ 2^60 := valid.peerDone
  have high : out.peerMax ≤ 2^60 := valid.peerLimit
  have done := congrArg BitVec.toNat view.done
  have limit := congrArg BitVec.toNat view.limit
  rw [read64Nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show out.peerDone < 2^64 by omega)] at done
  rw [read64Nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show out.peerMax < 2^64 by omega)] at limit
  have a := view.consumed
  have b1 := view.max
  have c1 := view.flags
  simp only [Layout.focus,StreamFree.Layout.conn] at done limit a b1 c1

  simp only [readCursor,Layout.conn,count,done,limit,a,b1,c1,advance]

end Quic.ConnTell.Registered
