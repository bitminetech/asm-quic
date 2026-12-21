import Expected.QuicConnTellMachine
import Proofs.QuicConnTellReport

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


variable {calls : Calls p} {z : VisitLinks p} {dst : Bytes}

theorem account (addr : q.address.length = 32) (key : q.key.length ≤ 128)
    (valid : Valid q c xs) (cap : q.extent = b.capacity)
    (distinct : (xs.map Stream.index).Nodup) (separate : (xs.flatMap (blocks tx)).Nodup) :
    Accounting b q c xs tx (reference q c xs) := by
  have ok := conservation q c xs addr key valid.aligned valid.peerLimit
  have unique := once q c distinct
  refine ⟨ok.count,ok.aligned,?_,ok.fits,ok.limit,?_,unique,separate,disjoint _ unique⟩
  · rw [← cap]
    rcases ok.fits with same|fit
    · rw [same];exact valid.count
    · exact Nat.le_trans (Nat.le_add_right _ _) fit
  · rw [order]
    cases plan q c <;> rfl

theorem Inputs.accounted (input : Inputs b m xs tx) (g : Geometry p b) :
    Accounting b (readRequest b m) (readCursor b m) xs tx
      (reference (readRequest b m) (readCursor b m) xs) :=
  account (loadedSlices g (q := readRequest b m) rfl b.actions).1 input.key input.valid
    rfl input.pending.unique input.pending.separate

theorem Installed.cursor (bank : Installed p b m t slots) (g : Geometry p b) :
    readCursor b t = readCursor b m := by
  have eq := localView g (bank.state g)
  have high := g.conn
  have bound := g.tableEnd
  have read (d : Nat) (fit : d+8 ≤ 2520) :
      readLE (localBytes b t) (b.layout.conn+d) 8 = readLE (localBytes b m) (b.layout.conn+d) 8 :=
    view_read eq (by omega)
  simp only [readCursor,read64At,bank.headerEq g (d := 16) (by decide),
    read 2144 (by decide),read 2128 (by decide),read 72 (by decide),
    read 2176 (by decide),read 2168 (by decide)]

theorem delivery (g : Geometry p b) (input : Inputs b m xs tx)
    (bank : Installed p b dst t slots)
    (report : Reported p b calls z m dst (readRequest b m) (readCursor b m) xs tx
      (plan (readRequest b m) (readCursor b m))) :
    Delivery p b calls z m t xs tx := by
  have acc := input.accounted g
  constructor
  all_goals generalize readRequest b m = q, readCursor b m = c at acc report ⊢
  case arena =>
    refine ⟨dst,?_,localView g (bank.state g)⟩
    exact report.arena
  case cursor =>
    rw [bank.cursor g,reference]
    exact report.cursor
  case frame =>
    intro v a h u w
    exact (bank.outside v h).trans (report.keep v a h u w)
  rw [reference]
  apply report.bytes.keep
  intro i lo hi
  let r := reference q c xs
  have len : r.cursor.count = c.count + r.bytes.length := acc.count
  have fits : 24 + r.cursor.count ≤ b.capacity := acc.capacity
  change i < b.actions.toNat+ (24+c.count)+r.bytes.length at hi
  have bound : b.actions.toNat+b.capacity ≤ 2^64 := g.list
  have eq : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have hit : b.list.Contains (BitVec.ofNat 64 i) := by
    simp only [Region.Contains,Buffers.list,eq];omega
  have pass := bank.list g hit
  rwa [eq] at pass

theorem Delivery.keep (out : Delivery p b calls z m t xs tx)
    (acc : Accounting b (readRequest b m) (readCursor b m) xs tx
      (reference (readRequest b m) (readCursor b m) xs))
    (v : Address) (safe : untouched p b v) : t v.toNat = m v.toNat := by
  have miss : ¬ (b.actions.toNat ≤ v.toNat ∧ v.toNat < b.actions.toNat+b.capacity) := safe.2.1
  have := acc.capacity
  exact out.frame v safe.1 safe.2.2 (by omega) (by omega)

end Quic.ConnTell.Registered
