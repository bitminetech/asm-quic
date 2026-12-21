import Proofs.QuicConnTellFlagState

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


open Quic.StreamTell.Registered (put)
open Quic.StreamFree.Registered (written)
variable {n : Nat} {f : Address}

theorem Emission.flagsView (em : Emission b m t c.count n) (g : Geometry p b) (f : Address) :
    Matches b.extent (localBytes b (written t (b.connection+72) f))
      (put (localBytes b m) (b.layout.conn+72) f) :=
  Registered.flagsView g (localView g (em.state g)) f

theorem Emission.flagsOutside (em : Emission b m t c.count n) (g : Geometry p b) (f : Address)
    {v : Address} (safe : untouched p b v) :
    written t (b.connection+72) f v.toNat = m v.toNat := by
  have free : ¬ ((b.connection+72).toNat ≤ v.toNat ∧ v.toNat < (b.connection+72).toNat+8) :=
    fun hit => safe.1 (submem (g.connRead (d := 72) (n := 8) (by decide) (by decide)) hit)
  have miss : ¬ (b.actions.toNat ≤ v.toNat ∧ v.toNat < b.actions.toNat+b.capacity) := safe.2.1
  have := em.enough
  exact (if_neg free : written t (b.connection+72) f v.toNat = t v.toNat).trans
    (em.outside _ (by omega) (by omega))

theorem Emission.flagsHeader (em : Emission b m t c.count n) (g : Geometry p b) (f : Address)
    {d : Nat} (fit : d+8 ≤ 16) :
    readLE (written t (b.connection+72) f) (b.actions.toNat+d) 8 = readLE m (b.actions.toNat+d) 8 := by
  apply headerEq g (by omega)
  exact (sameWord g.list (g.headerRead (by omega))
    (writeStateList g (g.connRead (d := 72) (by decide) (by decide)) f)).trans (em.header g fit)

theorem Emission.flagsCount (em : Emission b m t c.count n) (g : Geometry p b) (f : Address) :
    readLE (written t (b.connection+72) f) (b.actions.toNat+16) 8 = c.count+n := by
  have eq : wordAt (written t (b.connection+72) f) (b.actions+16) = BitVec.ofNat 64 (c.count+n) :=
    (sameWord g.list (g.headerRead (d := 16) (by decide))
      (writeStateList g (g.connRead (d := 72) (by decide) (by decide)) f)).trans em.used
  have addr : (b.actions+16).toNat = b.actions.toNat+16 := g.listNat (d := 16) (by decide)
  have fit := em.enough
  have sz := g.size
  have result := congrArg BitVec.toNat eq
  rw [wordAt,addr,value64,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at result
  exact result

def recorded (c : Cursor) (n : Nat) (f : Address) : Cursor :=
  {c.setFlags f with count := c.count + n}

theorem cursorFlags (g : Geometry p b)
    (eq : Matches b.extent (localBytes b t) (put (localBytes b m) (b.layout.conn+72) f))
    (cur : readCursor b m = c) (count : readLE t (b.actions.toNat+16) 8 = c.count+n) :
    readCursor b t = recorded c n f := by
  have mid := g.conn
  have high := g.tableBound
  have word (d : Nat) (fit : d+8 ≤ 2520) :
      read64At (localBytes b t) (b.layout.conn+d) =
      read64At (put (localBytes b m) (b.layout.conn+72) f) (b.layout.conn+d) :=
    congrArg (BitVec.ofNat 64) (view_read eq (by omega))
  have keep (d : Nat) (fit : d+8 ≤ 2520) (lo : 80 ≤ d) :
      read64At (localBytes b t) (b.layout.conn+d) = read64At (localBytes b m) (b.layout.conn+d) :=
    (word d fit).trans (readPast _ _ _ _ (by omega))
  have nat (d : Nat) (fit : d+8 ≤ 2520) (lo : 80 ≤ d) :
      readLE (localBytes b t) (b.layout.conn+d) 8 = readLE (localBytes b m) (b.layout.conn+d) 8 := by
    simpa only [read64Nat] using congrArg BitVec.toNat (keep d fit lo)
  subst c
  simp only [readCursor] at count
  simp only [readCursor,recorded,Cursor.setFlags,count,keep 2144 (by decide) (by decide),
    keep 2128 (by decide) (by decide),word 72 (by decide),readPut,
    nat 2176 (by decide) (by decide),nat 2168 (by decide) (by decide)]

def Walking.record (src : Walking b m q c prior xs tx) (g : Geometry p b)
    (em : Emission b m t c.count n) (f : Address) (ok : Valid q (recorded c n f) xs) :
    Walking b (written t (b.connection+72) f) q (recorded c n f) prior xs tx := by
  have eq := em.flagsView g f
  have step := src.pending.flags eq
  exact ⟨step.heap,src.pending.changed step,
    requestEq src.request src.key (src.pending.frozen step)
      (reserveEq g (fun _ hit => em.flagsOutside g f (g.protectedRead (by simp) hit))),
    cursorFlags g eq src.cursor (em.flagsCount g f),src.key,ok,
    (em.flagsHeader g f (d := 0) (by decide)).trans src.capacity,
    (em.flagsHeader g f (d := 8) (by decide)).trans src.offset⟩

def Walking.opened (src : Walking b m q c prior xs tx) (g : Geometry p b)
    (data : ListReady b m c.count 216) (fit : 216 ≤ room q c) :
    Walking b (openedMemory b m q c) q (announce c) prior xs tx :=
  src.record g (data.exactOpening g src.request src.key).frame (announce c).flags
    (src.valid.announced fit)

theorem Walking.openedShape (src : Walking b m q c prior xs tx) (g : Geometry p b)
    (data : ListReady b m c.count 216) (fit : 216 ≤ room q c) :
    StreamFree.shape (src.opened g data fit).heap = StreamFree.shape src.heap := rfl

end Quic.ConnTell.Registered
