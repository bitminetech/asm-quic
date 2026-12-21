import Proofs.QuicFramesOutAppStable

namespace Quic.FramesOut.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.StreamOut.Registered (regionByte)
open Quic.StreamRead (snapshot address)
open Quic.AppFrames.Registered (Slot SlotWords Updated)

variable {p : Profile} {b : Buffers} {orig m t u : Bytes} {q : State}
    {slots : List (Nat × Address)} {n : Nat}

variable {r : Address} {targets : ApplicationTargets}


set_option maxHeartbeats 3000000

variable {word now : Word}

def beforeApp (b : Buffers) (orig : Bytes) :=
  crypto (readRequest b orig) (afterAck b orig)

theorem beforeAppUnvisited (b : Buffers) (orig : Bytes) :
    ∀ i, (beforeApp b orig).app.changed i = none := by
  intro i
  unfold beforeApp crypto
  split <;> change (afterAck b orig).app.changed i = none <;>
    unfold afterAck ack <;> dsimp only <;> split <;> rfl

theorem Geometry.changedLower (g : Geometry p b) {r : Region} (mem : r ∈ b.changed) :
    b.arena.toNat + 1480 ≤ r.base.toNat := by
  have := g.connStart
  have := g.connection_nat
  have := g.conn
  have := g.tableEnd
  have valid := g.state
  simp only [Region.Valid,Buffers.state] at valid
  simp only [Buffers.changed,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_flatMap] at mem
  have off : (b.sprec).toNat = b.connection.toNat + (344 + 496*b.space) := by
    have := g.space
    rw [Buffers.sprec,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show 344 + 496*b.space < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  have := g.space
  rcases mem with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|⟨x,hx,field⟩
  · simp [BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · change _ ≤ b.sprec.toNat; omega
  · simp [BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp [BitVec.toNat_add]; rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have endSlot := g.streamEnd hx
    have base := g.streamNat hx
    cases x with
    | unassigned => contradiction
    | assigned q f ls =>
      simp only [Slot.index,Buffers.fields,List.mem_cons,List.not_mem_nil,or_false] at field base endSlot
      unfold Buffers.streamOffset at base endSlot
      rcases field with rfl|rfl|rfl|rfl <;>
        simp [BitVec.toNat_add] <;>
        rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem Geometry.fixedPrefix (g : Geometry p b) {i : Nat} (hi : i < 1480) : stable b i := by
  have fit : i+1 ≤ b.q.arena := by have := g.conn;have := g.tableEnd;have := g.connStart;omega
  have pos : (address b.arena i).toNat = b.arena.toNat+i := offset_nat g.state fit (by decide)
  intro r hr hit
  have := g.changedLower hr
  have := hit.1
  omega

theorem convertChain {xs : List Slot} (chain : Chain b word xs) :
    AppFrames.Registered.Chain (appBuf p b q r targets) word xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨link,slot,tail⟩ := chain
    refine ⟨link,?_,ih tail⟩
    cases x <;> exact slot

theorem DataView.appChain (h : DataView p b orig m q) (g : Geometry p b)
    (bank : Installed p b m t slots) (view : Views word orig) (actual : Views now t)
    (chain : Chain b word b.slots) (unseen : ∀ i, q.app.changed i = none) :
    AppFrames.Registered.Chain (appBuf p b q r targets) now b.slots := by
  apply AppFrames.Registered.chainWords (convertChain chain)
  intro x hx d fit
  have hit := g.streamRead hx fit
  have valid := subvalid g.state hit
  exact (actual _ valid).trans ((bank.arenaWord g hit).trans
    ((h.unvisited unseen x hx d fit).trans (view _ valid).symm))

theorem DataView.appField (h : DataView p b orig m q) (g : Geometry p b)
    (bank : Installed p b m t slots) {i : Nat} (fit : i+8 ≤ 2520)
    (sep : ∀ x : Field, x.index b + 8 ≤ i ∨ i+8 ≤ x.index b)
    (view : Views word orig) (actual : Views now t) :
    now (b.connection + BitVec.ofNat 64 i) = word (b.connection + BitVec.ofNat 64 i) := by
  have hit := g.connectionRead fit
  exact (actual _ (subvalid g.state hit)).trans
    ((bank.arenaWord g hit).trans (h.fixed g view fit sep))

end Quic.FramesOut.Registered
