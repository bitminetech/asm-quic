import Proofs.QuicPacketBuildFrameMemory
import Proofs.QuicStreamOutBorrow

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written submem subvalid)
open Quic.StreamRead (address)
open Quic.AppFrames.Registered (Slot SlotWords Views)

variable {p : Profile} {b : Buffers} {m t : Bytes} {prior now : Word}
    {slots : List (Nat × Address)} {xs : List UInt8} {gap n : Nat}
    {r : Address} {targets : FrameTargets} {header payload : Nat → Prop}

set_option maxHeartbeats 2000000

theorem frameChain {xs : List Slot} (chain : Chain b prior xs)
    (same : ∀ y ∈ xs, SlotWords (b.stream y.index) prior now) : FramesOut.Registered.Chain (frameBuf p b n r targets) now xs := by
  induction xs with
  | nil => trivial
  | cons y ys ih =>
    have eq := same y List.mem_cons_self
    obtain ⟨link,field,rest⟩ := chain
    refine ⟨(eq 24 (by decide)).trans link,?_,ih rest (fun z hz => same _ (List.mem_cons_of_mem _ hz))⟩
    cases y with
    | unassigned i => exact (eq 32 (by decide)).trans field
    | assigned src flags ls => exact eq.assigned field

theorem HeaderWritten.frameArgs
    (h : HeaderWritten p b m t (frameSlots p b n slots) xs gap) (g : Geometry p b)
    (cur : Views now t) (fit : n ≤ 1184) :
    (now (scratchAt p b 0)).toNat = b.connOffset ∧
    (now (scratchAt p b 0+8)).toNat = b.spaceOffset ∧
    (now (scratchAt p b 0+16)).toNat = n := by
  obtain ⟨a,c,_,_,bank⟩ := h.data
  have read (i v : Nat) (hit : (i,BitVec.ofNat 64 v) ∈ frameSlots p b n slots)
      (bound : v < 2^64) : (now (cell p b i)).toNat = v := by
    rw [cur _ (bank.cellValid g hit),bank.value _ _ hit,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound]
  have valid := g.state
  simp only [Region.Valid,Buffers.state] at valid
  have := g.conn
  have := g.tableEnd
  have := g.space
  erw [frameCell p b 8,frameCell p b 16]
  exact ⟨read (sharedOffset p) _ (by simp [frameSlots]) (by omega),
    read (sharedOffset p+8) _ (by simp [frameSlots]) (by unfold Buffers.spaceOffset;omega),
    read (sharedOffset p+16) _ (by simp [frameSlots]) (by omega)⟩

theorem HeaderWritten.frameInputs
    (h : HeaderWritten p b m t (frameSlots p b (frameStart b xs gap) slots) xs gap)
    (g : Geometry p b) (old : Views prior m) (cur : Views now t) (fields : Inputs b prior) :
    FramesOut.Registered.Inputs (frameBuf p b (frameStart b xs gap) r targets) now := by
  have same := h.same g old cur
  have conn (i : Nat) (fit : i+8 ≤ 2520) := same _ (g.connectionRead fit)
  have sp (i : Nat) (fit : i+8 ≤ 496) := same _ (g.spaceRead fit)
  have arena (i : Nat) (fit : i+8 ≤ 936) := same _ (inside_offset g.state (d := i) (w := 8)
    (by have := g.tableEnd;have := g.conn;change _ ≤ b.q.arena;omega) (by decide))
  have base : now b.sprec = prior b.sprec := by simpa using sp 0 (by decide)
  have root : now b.arena = prior b.arena := by simpa [Buffers.state] using arena 0 (by decide)
  have gate := h.gateWords g cur
  have space := g.space
  have code : (now (b.packet+32)).toNat = b.space := by
    rw [gate.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have args := h.frameArgs g cur h.fit
  have rangeEq : ∀ i w, b.ranges[i]? = some w →
      (now (address b.sprec (80+16*i))).toNat = w.low.val ∧
      (now (address b.sprec (88+16*i))).toNat = w.high.val := by
    intro i w mem
    have bound : i < 12 := by
      have hi := (List.getElem?_eq_some_iff.mp mem).choose
      cases eq : b.ranges with
      | nil => simp [eq] at hi
      | cons y ys =>
        have lim : ys.length ≤ 11 := (g.ranges y ys eq).count
        rw [eq,List.length_cons] at hi
        omega
    rw [address,address,sp _ (by omega),sp _ (by omega)]
    exact fields.ranges i w mem
  exact ⟨(congrArg BitVec.toNat root).trans fields.size,
    (congrArg BitVec.toNat (arena 928 (by decide))).trans fields.table,
    args.1,args.2.1,args.2.2,code,
    (conn 8 (by decide)).trans fields.phase,
    (conn 80 (by decide)).trans fields.error,
    (congrArg BitVec.toNat (arena 208 (by decide))).trans fields.clock,
    (conn 840 (by decide)).trans fields.hs,
    (conn 1336 (by decide)).trans fields.app,
    base.trans fields.keys,
    (congrArg BitVec.toNat (sp 32 (by decide))).trans fields.received,
    (sp 40 (by decide)).trans fields.ackCount,
    (sp 48 (by decide)).trans fields.ackAt,
    (congrArg BitVec.toNat (sp 72 (by decide))).trans fields.nranges,
    rangeEq,
    (congrArg BitVec.toNat (sp 368 (by decide))).trans fields.crypto,
    (congrArg BitVec.toNat (sp 376 (by decide))).trans fields.cryptoSize,
    (sp 384 (by decide)).trans fields.cryptoSent,
    gate.2.1,
    gate.2.2,
    (conn 72 (by decide)).trans fields.controls,
    (conn 224 (by decide)).trans fields.retire,
    (congrArg BitVec.toNat (conn 2112 (by decide))).trans fields.limit,
    (congrArg BitVec.toNat (conn 2120 (by decide))).trans fields.charged,
    (conn 2128 (by decide)).trans fields.rx,
    (conn 2168 (by decide)).trans fields.peer,
    (conn 2184 (by decide)).trans fields.first,
    (conn 2216 (by decide)).trans fields.count,
    (conn 2200 (by decide)).trans fields.capacity,
    (conn 2224 (by decide)).trans fields.flight,
    (conn 2232 (by decide)).trans fields.window,
    frameChain fields.chain (fun y hy i fit => same _ (g.streamRead hy fit))⟩

theorem HeaderWritten.frameLoans (h : HeaderWritten p b m t slots xs gap)
    (g : Geometry p b) (old : Views prior m) (cur : Views now t) (loans : Loans b prior header payload) :
    FramesOut.Registered.Loans (frameBuf p b n r targets) now header payload := by
  have pass {i} (keep : stable b i) : FramesOut.Registered.stable (frameBuf p b n r targets) i :=
    fun z hz => keep z (List.mem_cons_of_mem _ hz)
  refine ⟨?_,fun i hi j hj => pass (loans.headers i hi j hj),
    fun i hi => pass (loans.payload i hi),fun i hi => pass (loans.crypto i hi),loans.privateCrypto⟩
  intro q f ls hx k queue base extent
  apply StreamOut.Registered.Borrow.provenance (old := prior)
  refine ⟨loans.reader q f ls hx k queue base extent,?_⟩
  intro link live fit
  change k.values.arenaExtent = b.q.arena at extent
  change k.arena = b.arena at base
  have bound : link+16 ≤ b.q.arena := extent ▸ fit.2.2
  have atWord (i : Nat) (hi : i+8 ≤ b.q.arena) : now (address b.arena i) = prior (address b.arena i) :=
    h.same g old cur _ (inside_offset g.state (d := i) hi (by decide))
  unfold StreamRead.metadata
  rw [base,atWord link (by omega),atWord (link+8) (by omega)]

end Quic.PacketBuild.Registered
