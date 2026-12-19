import Proofs.QuicTPWriteStack
import Proofs.QuicStreamFreeView
import Expected.QuicTPWriteData

namespace Quic.TPWrite.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat inside_offset)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamDropRx (readLE_agree)

variable {p : Profile} {b : Buffers} {m mem : Bytes} {x : Input}

def Stable (p : Profile) (b : Buffers) (mem m : Bytes) :=
  ∀ v : Address, untouched p b v → mem v.toNat = m v.toNat

theorem Geometry.borrowedSafe (g : Geometry p b) {r : Region}
    (which : r ∈ [b.input,b.record]) {v} (hit : r.Contains v) : untouched p b v :=
  ⟨g.borrowed _ which _ (by simp) _ hit, g.borrowed _ which _ (by simp) _ hit,
    fun w => g.borrowed _ which (b.stack p) (by simp) _ hit
      (submem (Geometry.scratchStack p b) w)⟩

structure Word (p : Profile) (b : Buffers) (mem : Bytes) (v w : Address) : Prop where
  scope : reads p b v 8
  fit : v.toNat + 8 ≤ 2^64
  align : v.toNat % 8 = 0
  value : wordAt mem v = w

theorem borrowWord {r : Region} {d w : Nat}
    (g : Geometry p b) (f : Stable p b mem m)
    (which : r ∈ [b.input,b.record]) (al : r.base.toNat % 8 = 0)
    (fit : d + 8 ≤ r.size) (align : d % 8 = 0)
    (value : readLE m (r.base.toNat+d) 8 = w) :
    Word p b mem (r.base + BitVec.ofNat 64 d) (BitVec.ofNat 64 w) := by
  have ok : r.Valid := g.valid _ (by simp only [List.mem_cons,List.not_mem_nil,or_false] at which; rcases which with rfl|rfl <;> simp [Buffers.regions])
  have within := inside_offset ok fit (by decide)
  have nat := offset_nat ok fit (by decide)
  refine ⟨?_,subvalid ok within,by omega,?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at which
    rcases which with rfl|rfl
    · exact .inr (.inl within)
    · exact .inl within
  · rw [wordAt,nat,← value]
    apply congrArg (BitVec.ofNat 64)
    apply readLE_agree
    intro i hi
    have pos := offset_nat ok (d := d+i) (w := 1) (by omega) (by decide)
    have sm := f (r.base + BitVec.ofNat 64 (d+i)) (g.borrowedSafe which (by
      unfold Region.Contains
      rw [pos]
      omega))
    rw [pos,← Nat.add_assoc] at sm
    exact sm

namespace Inputs
variable (h : Inputs b m x) (g : Geometry p b) (f : Stable p b mem m)
include h g f

theorem idleWord :
    Word p b mem (b.config + 80) (BitVec.ofNat 64 x.idle.val) := by
  exact borrowWord (r := b.input) (d := 80) g f (by simp) g.configAlign
    (by simp [Buffers.input]) (by decide) h.idle

theorem maxDataWord :
    Word p b mem (b.config + 104) (BitVec.ofNat 64 x.maxData.val) := by
  exact borrowWord (r := b.input) (d := 104) g f (by simp) g.configAlign
    (by simp [Buffers.input]) (by decide) h.maxData

theorem streamDataWord :
    Word p b mem (b.config + 112) (BitVec.ofNat 64 x.streamData.val) := by
  exact borrowWord (r := b.input) (d := 112) g f (by simp) g.configAlign
    (by simp [Buffers.input]) (by decide) h.streamData

theorem maxStreamsWord :
    Word p b mem (b.config + 120) (BitVec.ofNat 64 x.maxStreams.val) := by
  exact borrowWord (r := b.input) (d := 120) g f (by simp) g.configAlign
    (by simp [Buffers.input]) (by decide) h.maxStreams

theorem roleWord :
    Word p b mem (b.connection + 16) (BitVec.ofNat 64 x.server.toNat) := by
  exact borrowWord (r := b.record) (d := 16) g f (by simp) g.connectionAlign
    (by simp [Buffers.record]) (by decide) h.role

theorem lengthWord (server : x.server = true) :
    Word p b mem (b.connection + 232) (BitVec.ofNat 64 x.original.length) := by
  exact borrowWord (r := b.record) (d := 232) g f (by simp) g.connectionAlign
    (by simp [Buffers.record]) (by decide) (h.length server)

end Inputs
end Quic.TPWrite.Registered
