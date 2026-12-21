import Proofs.QuicFrameAckPacket
import Proofs.QuicFrameAckRestore

namespace Quic.FrameAck.Registered

open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc (Bytes)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt wordWritten wordPreserved written subvalid submem subinside)

abbrev Slots := List (Nat × Address)

structure Words (r : Region) (m : Bytes) (xs : Slots) : Prop where
  bounds : ∀ i v, (i,v) ∈ xs → i+8 ≤ r.size
  value : ∀ i v, (i,v) ∈ xs → wordAt m (r.base + BitVec.ofNat 64 i) = v

variable {p : Profile} {b : Buffers} {r s : Region} {m t u : Bytes} {xs ys zs : Slots}
    {i d : Nat} {v w : Address}

theorem Words.keep (h : Words r m xs) (ok : r.Valid)
    (same : ∀ a : Address, r.Contains a → t a.toNat = m a.toNat) : Words r t xs := by
  refine ⟨h.bounds,fun i v mem => ?_⟩
  rw [sameWord ok (inside_offset ok (h.bounds _ _ mem) (by decide)) same,h.value _ _ mem]

theorem Words.push (h : Words r m xs) (ok : r.Valid) (fit : i+8 ≤ r.size)
    (fresh : ∀ j ∈ xs.map Prod.fst, i+8 ≤ j ∨ j+8 ≤ i)
    (store : t = written m (r.base + BitVec.ofNat 64 i) w) : Words r t ((i,w)::xs) := by
  subst t
  constructor
  · intro j v mem
    rcases List.mem_cons.mp mem with eq|old
    · cases eq; exact fit
    · exact h.bounds _ _ old
  · intro j v mem
    rcases List.mem_cons.mp mem with eq|old
    · cases eq; exact wordWritten _ _ _
    · have apart := fresh j (List.mem_map.mpr ⟨(j,v),old,rfl⟩)
      have a := offset_nat ok fit (by decide)
      have c := offset_nat ok (h.bounds _ _ old) (by decide)
      rw [wordPreserved _ _ _ _ (by omega),h.value _ _ old]

theorem writeElsewhere (hit : inside s v 8) (away : r.Disjoint s)
    (store : t = written m v w) (x : Address) (live : r.Contains x) :
    t x.toNat = m x.toNat := by
  have miss : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat + 8) :=
    fun h => away x live (submem hit h)
  simp only [store,written,Quic.HeapAlloc.Write.apply,miss,if_false]

def workAt (b : Buffers) (d : Nat) := b.work + BitVec.ofNat 64 d

theorem Geometry.workHit (g : Geometry p b) {n : Nat} (fit : d+n ≤ 12336) (pos : 0 < n) :
    inside b.workspace (workAt b d) n := inside_offset g.workspace fit pos

theorem Geometry.workFit (g : Geometry p b) (fit : d+8 ≤ 12336) :
    (workAt b d).toNat + 8 ≤ 2^64 := subvalid g.workspace (g.workHit fit (by decide))

theorem Geometry.workAligned (g : Geometry p b) (fit : d+8 ≤ 12336) (al : d%8 = 0) :
    (workAt b d).toNat%8 = 0 := by
  change (b.workspace.base + BitVec.ofNat 64 d).toNat%8 = 0
  rw [offset_nat g.workspace fit (by decide)]
  change (b.work.toNat + d)%8 = 0
  have := g.workAlign
  omega

theorem Geometry.localStack (g : Geometry p b) : inside (b.stack p) (b.fp p) (frame p) := by
  have pos : 0 < frame p := by cases p <;> decide
  simpa [cell] using g.frameRead (d := 0) (by simp) pos

theorem Geometry.stateLocals (g : Geometry p b) : b.state.Disjoint (b.locals p) :=
  fun x hit h => (List.pairwise_cons.mp g.apart).1 _ (by simp) x hit (submem g.localStack h)

theorem Geometry.localWork (g : Geometry p b) : (b.locals p).Disjoint b.workspace :=
  fun x hit => (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)
    x (submem g.localStack hit)

/-- Between decoding calls, only the workspace and the private stack may change.
    The packet number and delay exponent still come from the entry arena. -/
structure Working (p : Profile) (b : Buffers) (m t : Bytes) (xs ys : Slots) : Prop where
  fixed : ∀ v : Address, untouched p b v → t v.toNat = m v.toNat
  arena : ∀ v : Address, b.state.Contains v → t v.toNat = m v.toNat
  bank : Words (b.locals p) t xs
  work : Words b.workspace t ys

theorem writeFixed (hit : inside r v 8)
    (region : r ∈ [b.state,b.workspace,b.output,b.scratch p])
    (store : u = written t v w)
    (old : ∀ x : Address, untouched p b x → t x.toNat = m x.toNat)
    (x : Address) (hx : untouched p b x) : u x.toNat = m x.toNat := by
  have miss : ¬ (v.toNat ≤ x.toNat ∧ x.toNat < v.toNat+8) :=
    fun live => hx _ region (submem hit live)
  simp only [store,written,Quic.HeapAlloc.Write.apply,miss,if_false,old x hx]

theorem Installed.working (h : Installed p b m t xs) (g : Geometry p b)
    (bounds : ∀ i x, (i,x) ∈ xs → i + 8 ≤ frame p) :
    Working p b m t xs [] :=
  ⟨fun x hx => h.outside x (hx _ (by simp)),fun _ hit => h.arena g hit,⟨bounds,h.value⟩,⟨by simp,by simp⟩⟩

namespace Working
variable (h : Working p b m t xs ys)
include h

theorem saved : Saved p b t xs := ⟨h.bank.value⟩

theorem restrict (keep : ∀ e ∈ zs, e ∈ xs) : Working p b m t zs ys :=
  ⟨h.fixed,h.arena,⟨fun _ _ mem => h.bank.bounds _ _ (keep _ mem),
    fun _ _ mem => h.bank.value _ _ (keep _ mem)⟩,h.work⟩

theorem restrictWork (keep : ∀ e ∈ zs, e ∈ ys) : Working p b m t xs zs :=
  ⟨h.fixed,h.arena,h.bank,⟨fun _ _ mem => h.work.bounds _ _ (keep _ mem),
    fun _ _ mem => h.work.value _ _ (keep _ mem)⟩⟩

theorem stackWrite (g : Geometry p b) (fit : i+8 ≤ frame p)
    (fresh : ∀ j ∈ xs.map Prod.fst, i+8 ≤ j ∨ j+8 ≤ i)
    (store : u = written t (cell p b i) w) : Working p b m u ((i,w)::xs) ys := by
  have hit : inside (b.locals p) (cell p b i) 8 := inside_offset g.frameValid fit (by decide)
  exact ⟨writeFixed (g.frameWord fit (by decide)) (by simp) store h.fixed,
    fun x hx => (writeElsewhere hit g.stateLocals store x hx).trans (h.arena x hx),
    h.bank.push g.frameValid fit fresh store,
    h.work.keep g.workspace (writeElsewhere hit (fun x a b => g.localWork x b a) store)⟩

theorem workWrite (g : Geometry p b) (fit : i+8 ≤ 12336)
    (fresh : ∀ j ∈ ys.map Prod.fst, i+8 ≤ j ∨ j+8 ≤ i)
    (store : u = written t (workAt b i) w) : Working p b m u xs ((i,w)::ys) := by
  have hit := g.workHit fit (by decide)
  have sep : b.state.Disjoint b.workspace := (List.pairwise_cons.mp g.apart).1 _ (by simp)
  exact ⟨writeFixed hit (by simp) store h.fixed,
    fun x hx => (writeElsewhere hit sep store x hx).trans (h.arena x hx),
    h.bank.keep g.frameValid (writeElsewhere hit g.localWork store),
    h.work.push g.workspace fit fresh store⟩

theorem field (g : Geometry p b) (fit : d+8 ≤ 2520) :
    wordAt t (b.connection + BitVec.ofNat 64 d) = wordAt m (b.connection + BitVec.ofNat 64 d) :=
  sameWord g.state (g.connHit fit (by decide)) h.arena

end Working
end Quic.FrameAck.Registered
