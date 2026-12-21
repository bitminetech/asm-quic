import Proofs.QuicFrameAckDecoderResult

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

variable {p : Profile} {b : Buffers} {i d n : Nat} {v w : Address} {xs ys : Slots}
    {m t u : Bytes} {r : Region}

def UnchangedExcept (r : Region) (m t : Bytes) :=
  ∀ v : Address, ¬ r.Contains v → t v.toNat = m v.toNat

theorem Words.except (h : Words r t xs) (ok : r.Valid) (fit : d+n ≤ r.size)
    (pos : 0 < n) (diff : UnchangedExcept ⟨r.base+BitVec.ofNat 64 d,n⟩ t u)
    (away : ∀ j ∈ xs.map Prod.fst, d+n ≤ j ∨ j+8 ≤ d) : Words r u xs := by
  refine ⟨h.bounds,fun i v mem => ?_⟩
  have valid := subvalid ok (inside_offset ok (h.bounds i v mem) (by decide))
  have hit : inside ⟨r.base+BitVec.ofNat 64 i,8⟩ (r.base+BitVec.ofNat 64 i) 8 :=
    ⟨Nat.le_refl _,Nat.le_refl _⟩
  rw [← h.value i v mem]
  refine sameWord valid hit (fun x hx => diff x ?_)
  have sep := away i (List.mem_map.mpr ⟨(i,v),mem,rfl⟩)
  have je := offset_nat ok (h.bounds i v mem) (by decide)
  have de := offset_nat ok fit pos
  simp only [Region.Contains,je,de] at hx ⊢
  omega

theorem Words.cons (h : Words r m xs) (fit : i+8 ≤ r.size)
    (val : wordAt m (r.base + BitVec.ofNat 64 i) = w) : Words r m ((i,w)::xs) := by
  constructor
  · intro j v mem
    rcases List.mem_cons.mp mem with eq|old
    · cases eq; exact fit
    · exact h.bounds _ _ old
  · intro j v mem
    rcases List.mem_cons.mp mem with eq|old
    · cases eq; exact val
    · exact h.value _ _ old

namespace Working
variable (h : Working p b m t xs ys)
include h

theorem link (g : Geometry p b) (sz : p.stack = 8)
    (writtenLink : u = written t (childSP p b) w) : Working p b m u xs ys := by
  have hit := g.linkSlot
  rw [sz] at hit
  have stack := subinside (Geometry.scratchStack p b) hit
  have arena : b.state.Disjoint ⟨childSP p b,8⟩ :=
    fun x hx hq => (List.pairwise_cons.mp g.apart).1 _ (by simp) x hx (submem stack hq)
  have work : b.workspace.Disjoint ⟨childSP p b,8⟩ :=
    fun x hx hq => (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1
      _ (by simp) _ (submem stack hq) hx
  have localData : (b.locals p).Disjoint ⟨childSP p b,8⟩ := by
    intro x hx hq
    have endPos := g.childEnd
    simp only [Buffers.locals,Region.Contains,sz] at hx hq endPos
    omega
  have own : inside ⟨childSP p b,8⟩ (childSP p b) 8 := ⟨Nat.le_refl _,Nat.le_refl _⟩
  exact ⟨writeFixed hit (by simp) writtenLink h.fixed,
    fun x hx => (writeElsewhere own arena writtenLink x hx).trans (h.arena x hx),
    h.bank.keep g.frameValid (writeElsewhere own localData writtenLink),
    h.work.keep g.workspace (writeElsewhere own work writtenLink)⟩

theorem workChange (g : Geometry p b) (fit : d+n ≤ 12336) (pos : 0 < n)
    (diff : UnchangedExcept ⟨workAt b d,n⟩ t u)
    (away : ∀ j ∈ ys.map Prod.fst, d+n ≤ j ∨ j+8 ≤ d) : Working p b m u xs ys := by
  have hit := g.workHit fit pos
  have sep : b.state.Disjoint b.workspace := (List.pairwise_cons.mp g.apart).1 _ (by simp)
  exact ⟨fun x hx => (diff x fun hq => hx _ (by simp) (submem hit hq)).trans (h.fixed x hx),
    fun x hx => (diff x fun hq => sep x hx (submem hit hq)).trans (h.arena x hx),
    h.bank.keep g.frameValid (fun x hx => diff x fun hq => g.localWork x hx (submem hit hq)),
    h.work.except g.workspace (d := d) fit pos diff away⟩

theorem stackChange (g : Geometry p b) (fit : d+n ≤ frame p) (pos : 0 < n)
    (diff : UnchangedExcept ⟨cell p b d,n⟩ t u)
    (away : ∀ j ∈ xs.map Prod.fst, d+n ≤ j ∨ j+8 ≤ d) : Working p b m u xs ys := by
  have hit : inside (b.locals p) (cell p b d) n := inside_offset g.frameValid fit pos
  exact ⟨fun x hx => (diff x fun hq => hx _ (by simp)
      (submem (g.frameWord fit pos) hq)).trans (h.fixed x hx),
    fun x hx => (diff x fun hq => g.stateLocals x hx (submem hit hq)).trans (h.arena x hx),
    h.bank.except g.frameValid (d := d) fit pos diff away,
    h.work.keep g.workspace (fun x hx => diff x fun hq => g.localWork x (submem hit hq) hx)⟩

end Working

theorem headerWords {x y z next : Address} (h : Working p b m t xs ys)
    (pub : V3.Published (TripleSite.header.args p b i) (wordAt t) [x,y,z,next]) :
    Working p b m t xs ((88,next)::(80,z)::(72,y)::(64,x)::ys) := by
  have atSlot (n : Nat) : (TripleSite.header.args p b i).slot n = workAt b (64+8*n) := by
    change workAt b 64 + BitVec.ofNat 64 (8*n) = _
    rw [workAt,workAt,BitVec.ofNat_add,BitVec.add_assoc]
  have first := pub 0 (by simp)
  have second := pub 1 (by simp)
  have third := pub 2 (by simp)
  have last := pub 3 (by simp)
  rw [atSlot] at first second third last
  have w1 := h.work.cons (i := 64) (w := x) (by change 64+8 ≤ 12336;decide) first
  have w2 := w1.cons (i := 72) (w := y) (by change 72+8 ≤ 12336;decide) second
  have w3 := w2.cons (i := 80) (w := z) (by change 80+8 ≤ 12336;decide) third
  exact ⟨h.fixed,h.arena,h.bank,w3.cons (i := 88) (by change 88+8 ≤ 12336;decide) last⟩

end Quic.FrameAck.Registered
