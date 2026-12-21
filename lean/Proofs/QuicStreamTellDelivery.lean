import Expected.QuicStreamTellMachine
import Proofs.QuicStreamTellArena
import Proofs.QuicStreamTellFlagged

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)

variable {p : Profile} {b : Buffers} {initial dst t : Bytes} {xs : List Segment} {tx : List Nat}
  {q : Request} {s : State} {start : Nat}

theorem Inputs.accounted (input : Inputs b initial xs tx)
    (lst : PublishedList b initial dst (readState b initial xs).count (readRequest b initial)
      (reference (readRequest b initial) (readState b initial xs))) :
    Accounting b (readRequest b initial) (readState b initial xs)
      (reference (readRequest b initial) (readState b initial xs)) tx := by
  have h := conservation (readRequest b initial) (readState b initial xs)
    input.valid.aligned input.valid.peerLimit rfl rfl
  refine ⟨h.count,h.aligned,lst.source.packed,h.fits,h.limit,?_,h.owns,?_⟩
  · have eq : delivered = payload := by funext n;cases n <;> rfl
    rw [eq];exact h.order
  · have eq := h.owns
    unfold blocks at eq
    rw [eq]
    exact input.owner.separate

theorem Flagged.view {flag : Bool} (h : Flagged p b dst t flag) (g : Geometry p b) :
    Matches b.extent (localBytes b t) (localBytes b dst) := by
  intro i hi
  have addr : (b.arena+BitVec.ofNat 64 i).toNat = b.arena.toNat+i :=
    HeapAlloc.Registered.offset_nat g.state (w := 1) hi (by decide)
  have eq := h.preserved g (b.arena+BitVec.ofNat 64 i)
    (.inl (by simp only [Region.Contains,Buffers.state,addr];omega))
  rwa [addr] at eq

theorem PublishedList.keep (lst : PublishedList b initial dst start q s)
    (h : Flagged p b dst t s.freed) (v : Address) (off : untouched p b v) :
    t v.toNat = initial v.toNat := by
  have miss : ¬ (b.actions.toNat ≤ v.toNat ∧ v.toNat < b.actions.toNat+b.capacity) := off.2.1
  have := lst.source.packed
  exact (h.rest _ off.2.2.2 off.2.2.1).trans (lst.frame _ off.1 (by omega) (by omega))

theorem PublishedList.sent (lst : PublishedList b initial dst start q s)
    (h : Flagged p b dst t s.freed) (g : Geometry p b) :
    (read64At t (b.actions+16).toNat).toNat = s.count ∧
      byteRun t (b.actions.toNat + (24+start)) (encoded q s) := by
  constructor
  · have eq : wordAt t (b.actions+16) = wordAt dst (b.actions+16) :=
      sameWord g.list (g.headerRead (d := 16) (by decide)) (fun x hx => h.preserved g x (.inr hx))
    exact (congrArg BitVec.toNat eq).trans lst.source.count
  · intro i hi
    let n := b.actions.toNat + (24+start) + i
    have valid : b.actions.toNat + b.capacity ≤ 2^64 := g.list
    have := lst.source.packed
    have := lst.count
    have addr : (BitVec.ofNat 64 n).toNat = n := by
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold n;omega)]
    have hit : b.list.Contains (BitVec.ofNat 64 n) := by
      simp only [Region.Contains,Buffers.list,addr,n];omega
    have eq := h.preserved g _ (.inr hit)
    rw [addr] at eq
    exact eq.trans (lst.records i hi)

theorem delivery (g : Geometry p b)
    (lst : PublishedList b initial dst (readState b initial xs).count (readRequest b initial)
      (reference (readRequest b initial) (readState b initial xs)))
    (h : Flagged p b dst t (reference (readRequest b initial) (readState b initial xs)).freed)
    (effect : ArenaEffect b tx (readRequest b initial) (readState b initial xs)
      (localBytes b initial) (localBytes b dst)) : Delivery p b initial t xs tx := by
  obtain ⟨count,records⟩ := lst.sent h g
  exact ⟨⟨_,effect,h.view g⟩,count,records,h.value,fun v state scratch out x y =>
    (h.rest _ scratch out).trans (lst.frame _ state x y)⟩

end Quic.StreamTell.Registered
