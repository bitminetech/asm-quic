import Proofs.QuicPacketBuildInstalled
import Proofs.QuicPacketBuildAccess

namespace Quic.PacketBuild.Registered

open Quic.AppFrames.Registered (Slot)
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subinside subvalid wordAt)

variable {p : Profile} {b : Buffers} {m t : Bytes} {xs ys : List (Nat × Address)}
    {i : Nat} {w : Address}

theorem Installed.drop (bank : Installed p b m t ((i,w)::xs)) : Installed p b m t xs :=
  ⟨bank.outside,fun _ _ h => bank.value _ _ (List.mem_cons_of_mem _ h),
    fun _ _ h => bank.aligned _ _ (List.mem_cons_of_mem _ h)⟩

theorem Installed.cellRead (bank : Installed p b m t xs) (g : Geometry p b)
    (hit : (i,w) ∈ xs) : reads p b (cell p b i) 8 :=
  .inr (.inr (.inr (subinside (Geometry.scratchStack p b) (bank.aligned _ _ hit).1)))

theorem Installed.cellValid (bank : Installed p b m t xs) (g : Geometry p b)
    (hit : (i,w) ∈ xs) : (cell p b i).toNat+8 ≤ 2^64 :=
  subvalid g.scratch (bank.aligned _ _ hit).1

theorem Geometry.cellWrite (g : Geometry p b) (fit : i+8 ≤ frame p) :
    writes p b (cell p b i) 8 :=
  .inr (.inr (.inr (g.frameWord fit (by decide))))

theorem Geometry.streamRange (g : Geometry p b) {x : Slot} (hx : x ∈ b.slots) :
    inside b.state (b.stream x.index) 352 :=
  Quic.HeapAlloc.Registered.inside_offset g.state (g.streamEnd hx) (by decide)

theorem Geometry.streamRead (g : Geometry p b) {x : Slot} (hx : x ∈ b.slots) (fit : i+8 ≤ 352) :
    inside b.state (b.stream x.index + BitVec.ofNat 64 i) 8 :=
  subinside (g.streamRange hx) (Quic.HeapAlloc.Registered.inside_offset (g.slot hx) fit (by decide))

theorem Geometry.connRange (g : Geometry p b) :
    inside b.state b.connection 2520 := by
  have := g.tableEnd
  have := g.conn
  exact Quic.HeapAlloc.Registered.inside_offset g.state (d := b.connOffset)
    (by change b.connOffset+2520 ≤ b.q.arena;omega) (by decide)

theorem Geometry.connectionRead (g : Geometry p b) (fit : i+8 ≤ 2520) :
    inside b.state (b.connection + BitVec.ofNat 64 i) 8 :=
  subinside g.connRange (Quic.HeapAlloc.Registered.inside_offset (subvalid g.state g.connRange) fit (by decide))

theorem Installed.state (bank : Installed p b m t xs) (g : Geometry p b)
    {v : Address} (hit : b.state.Contains v) : t v.toNat = m v.toNat :=
  bank.outside v (fun w => (List.pairwise_cons.mp g.apart).1 (b.stack p) (by simp) _ hit
    (Quic.StreamFree.Registered.submem (Geometry.scratchStack p b) w))

end Quic.PacketBuild.Registered
