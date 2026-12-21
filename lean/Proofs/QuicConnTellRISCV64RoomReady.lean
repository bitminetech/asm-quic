import Proofs.QuicConnTellRoomData
import Expected.QuicConnTellRISCV64RoomImage
import Proofs.QuicConnTellRISCV64RoomNested
import Proofs.QuicConnTellRISCV64Step
import Proofs.QuicConnTellCalls

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {i : Fin 3}
    {q : Request} {state : Quic.ConnTell.Cursor}

structure AtRoom (a : Invocation) (s : RAMMachine) (i : Fin 3) : Prop where
  frame : PlatformFrame a s
  pc : s.regs.get? .PC = some (a.b.child .room)
  actions : s.regs.get? .x10 = some a.b.actions
  reserve : s.regs.get? .x11 = some (a.b.reserve)
  out : s.regs.get? .x12 = some (cell .linuxRV a.b 112)
  sp : s.regs.get? .x2 = some (childSP .linuxRV a.b)
  link : s.regs.get? .x1 = some (continuation (a.calls (roomSite .linuxRV i)))

def roomState (a : Invocation) (s : RAMMachine) (i : Fin 3) : Room.RISCV64.CallState :=
  ⟨s,a.b.child .room,a.b.actions,a.b.reserve,cell .linuxRV a.b 112,
    mappedBytes (mapping a s) a.b.actions 8,mappedBytes (mapping a s) (a.b.actions+16) 8,
    mappedBytes (mapping a s) (a.b.reserve) 8,
    a.physical (cell .linuxRV a.b 112),continuation (a.calls (roomSite .linuxRV i))⟩

theorem roomWrite (g : Geometry .linuxRV a.b) : canWrite a.b (cell .linuxRV a.b 112) 8 :=
  ⟨by decide,g.cellAligned (d := 112) (by decide) (by decide),g.cellWrite (i := 112) (by decide)⟩

theorem roomRead (g : Geometry .linuxRV a.b) {v : Address}
    (hit : v = a.b.actions ∨ v = a.b.actions + 16#64 ∨ v = a.b.reserve) :
    canRead a.b v 8 := by
  rcases hit with rfl|rfl|rfl
  · exact ⟨by decide,g.aligned _ (by simp),.inr (.inr (.inr (.inl (by simpa using g.headerRead (d := 0) (by decide)))))⟩
  · have addr : (a.b.actions + 16#64).toNat = a.b.actions.toNat + 16 :=
      offset_nat (subvalid g.list g.headerInside) (d := 16) (w := 8) (by change 16+8 ≤ 24;decide) (by decide)
    exact ⟨by decide,by rw [addr,Nat.add_mod,g.aligned _ (by simp)],
      .inr (.inr (.inr (.inl (g.headerRead (d := 16) (by decide)))))⟩
  · exact ⟨by decide,g.aligned _ (by simp),
      g.reserveRead⟩

theorem roomWords (g : Geometry .linuxRV a.b)
    (data : RoomData .linuxRV a.b (bytes a s) q state) :
    (mappedBytes (mapping a s) a.b.actions 8).toNat = a.b.capacity ∧
    (mappedBytes (mapping a s) (a.b.actions+16) 8).toNat = state.count ∧
    (mappedBytes (mapping a s) (a.b.reserve) 8).toNat = q.reserve ∧
    mappedBytes (mapping a s) (a.b.actions+8) 8 = 24 := by
  have h0 : a.b.actions.toNat+8 ≤ 2^64 :=
    subvalid g.list (by simpa using g.headerRead (d := 0) (by decide))
  have h8 : (a.b.actions+8).toNat+8 ≤ 2^64 := subvalid g.list (g.headerRead (d := 8) (by decide))
  have h16 : (a.b.actions+16).toNat+8 ≤ 2^64 := subvalid g.list (g.headerRead (d := 16) (by decide))
  rw [mappedWord h0 rfl,mappedWord h16 rfl,mappedWord h8 rfl,
    mappedWord (show a.b.reserve.toNat+8 ≤ 2^64 from g.reserveWord) rfl]
  exact ⟨data.size,data.count,data.reserved,data.offset⟩

theorem separated {x y : Address} {n m : Nat} (sx : (Region.mk x n).Valid) (sy : (Region.mk y m).Valid)
    (apart : (Region.mk x n).Disjoint ⟨y,m⟩) {u v : Nat} (j : u < n) (k : v < m) :
    x + BitVec.ofNat 64 u ≠ y + BitVec.ofNat 64 v := by
  intro same
  apply apart (x + BitVec.ofNat 64 u)
  · exact offset_in sx (a := x) (w := n) (by simp [HeapAlloc.Registered.inside]) j
  · rw [same]
    exact offset_in sy (a := y) (w := m) (by simp [HeapAlloc.Registered.inside]) k

theorem roomFetch (z : RoomImage a) (j : Nat) (h : j ∈ Room.RISCV64.offsets) :
    Sail.BitVec.access (a.b.child .room + BitVec.ofNat 64 j) 0 = 0#1 ∧
    inside (roomText a.b) (a.b.child .room + BitVec.ofNat 64 j) 4 ∧
    inside (roomText a.b) (a.b.child .room + BitVec.ofNat 64 j) 2 ∧
    inside (roomText a.b) (a.b.child .room + BitVec.ofNat 64 j + 2) 2 := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
  have bound := List.mem_range.mp hk
  have ok : 4*k+4 ≤ (roomText a.b).size := by change 4*k+4 ≤ 48;omega
  refine ⟨?_,inside_offset z.valid ok (by decide),
    inside_offset z.valid (d := 4*k) (by omega) (by decide),?_⟩
  · apply halfword_aligned_of_toNat
    have := z.aligned
    simp only [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [BitVec.add_assoc,show BitVec.ofNat 64 (4*k)+2 = BitVec.ofNat 64 (4*k+2) from
      (BitVec.ofNat_add _ _).symm]
    exact inside_offset z.valid (d := 4*k+2) (by omega) (by decide)

end Quic.ConnTell.RISCV64
